"""Small read-only AFFiNE SN120 dashboard. Run with: python app.py"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import threading
import time
import uuid
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from collections.abc import Callable, Iterable, Mapping
from contextlib import nullcontext
from concurrent.futures import ThreadPoolExecutor, as_completed
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

HOST = "0.0.0.0"
PORT = 8765
NETUID = 120
NETWORK = "finney"
CACHE_SECONDS = 30
MINING_CACHE_SECONDS = 5
OWNER_ANALYSIS_CACHE_SECONDS = 900
ROUND_EVAL_CACHE_SECONDS = 300
ROUND_EVAL_HISTORY_LIMIT = 20
ROUND_EVAL_NO_DRAW = "No public eval draw is available for this round."
ROUND_BATCH_CACHE_SECONDS = 300
ROUND_BATCH_URL = "https://affine.io/public/rounds/{round_id}/batch.json"
ROUND_BATCH_SYSTEM_PROMPT = (
    "Solve the math problem. Reason step by step in plain text, then end your response with the final answer in `\\boxed{}`. "
    "Emit exactly one `\\boxed{}` block and nothing after it."
)
TMC_REQUEST_INTERVAL = 0.3
USER_AGENT = "AffineDashboard/0.1 (read-only)"
MINING_URL = "https://affine.io/mining.json"
SITE_DATA_URL = "https://affine.io/site-data.json"
SLOTS_STATE_URL = "https://affine.io/slots-api/state.json"
TMC_TRANSFERS_URL = "https://api.taomarketcap.com/internal/v1/transactions/transfers/"

_cache_lock = threading.Lock()
_cache: dict[str, object] = {"at": 0.0, "data": None}
_mining_lock = threading.Lock()
_mining_state: dict[str, object] = {
    "at": 0.0,
    "data": None,
    "previous_accepting": None,
    "accepting_since": None,
}
_tmc_rate_lock = threading.Lock()
_tmc_next_request_at = 0.0
_tmc_blocked_until = 0.0
_transfer_history_lock = threading.Lock()
_transfer_history_cache: dict[str, dict[str, object]] = {}
_owner_analysis_lock = threading.Lock()
_owner_analysis_state: dict[str, object] = {
    "job_id": None,
    "status": "idle",
    "progress": 0,
    "total": 0,
    "message": "",
    "data": None,
    "error": None,
    "updated_at": None,
}
_owner_analysis_cache: dict[str, object] = {"at": 0.0, "data": None}
_round_eval_lock = threading.Lock()
_round_eval_state: dict[str, object] = {"at": 0.0, "data": None}
_round_batch_lock = threading.Lock()
_round_batch_cache: dict[str, tuple[float, dict[str, object]]] = {}


def fetch_json(url: str, headers: dict[str, str] | None = None) -> object:
    request_headers = {"Accept": "application/json", "User-Agent": USER_AGENT}
    if headers:
        request_headers.update(headers)
    request = urllib.request.Request(url, headers=request_headers)
    with urllib.request.urlopen(request, timeout=15) as response:
        return json.load(response)


def parse_waiting_queue(site_data: object) -> tuple[list[dict[str, object]], int]:
    if not isinstance(site_data, dict):
        raise ValueError("AFFiNE site-data.json is unavailable.")
    queue = site_data.get("queue")
    waiting = queue.get("waiting") if isinstance(queue, dict) else None
    if not isinstance(waiting, list):
        raise ValueError("AFFiNE site-data.json has no full waiting queue.")

    seats: list[dict[str, object]] = []
    for seat in waiting:
        if (
            not isinstance(seat, dict)
            or type(seat.get("uid")) is not int
            or not isinstance(seat.get("hotkey"), str)
        ):
            raise ValueError(
                "AFFiNE site-data.json contains an invalid waiting-queue seat."
            )
        flags = seat.get("flags")
        flags = flags if isinstance(flags, list) else []
        zone = seat.get("zone")
        if zone not in ("front", "back", "normal"):
            zone = (
                "front"
                if "front" in flags
                else "back" if "demoted" in flags else "normal"
            )
        seats.append(
            {**seat, "zone": zone, "held": seat.get("held") is True or "held" in flags}
        )

    raw_total = queue.get("total")
    total_number = finite_number(raw_total)
    if raw_total is not None and (
        total_number is None or total_number < 0 or not total_number.is_integer()
    ):
        raise ValueError("AFFiNE site-data.json has an invalid waiting-queue total.")
    total = int(total_number) if total_number is not None else len(seats)
    if total != len(seats):
        raise ValueError(
            f"AFFiNE site-data.json queue is incomplete ({len(seats)} of {total} seats)."
        )
    return seats, total


def project_slots_state(
    payload: object,
    identities: Mapping[str, Mapping[str, object]],
    identities_available: bool,
) -> dict[str, object]:
    if not isinstance(payload, dict):
        raise ValueError("AFFiNE Slots state is unavailable.")
    raw_slots = payload.get("slots")
    raw_queue = payload.get("queue")
    if not isinstance(raw_slots, list) or not isinstance(raw_queue, list):
        raise ValueError("AFFiNE Slots state has no slots or registration queue.")

    def entry(source: object, position: int | None = None) -> dict[str, object]:
        if not isinstance(source, dict) or not isinstance(source.get("hotkey"), str):
            raise ValueError("AFFiNE Slots state contains an invalid hotkey entry.")
        hotkey = source["hotkey"]
        identity = identities.get(hotkey)
        projected: dict[str, object] = {
            "uid": identity.get("uid") if identity else None,
            "hotkey": hotkey,
            "coldkey": identity.get("coldkey") if identity else None,
            "identity_status": (
                "current"
                if identity
                else "not_registered" if identities_available else "unverified"
            ),
        }
        if position is not None:
            projected.update(
                position=position,
                requested_at=source.get("requested_at"),
            )
        else:
            for name in (
                "slot",
                "cycles_done",
                "tenure_start",
                "challenge_at",
                "window_score",
                "score",
                "tasks_scored",
                "batches",
                "status",
                "joined_at",
            ):
                if name in source:
                    projected[name] = source[name]
        return projected

    raw_king = payload.get("king")
    return {
        "ok": True,
        "updated_at": payload.get("updated_at"),
        "cycle": payload.get("cycle"),
        "mechanism": payload.get("mechanism"),
        "identity_source_ok": identities_available,
        "king": entry(raw_king) if isinstance(raw_king, dict) else None,
        "active": [entry(row) for row in raw_slots],
        "queue": [
            entry(row, position) for position, row in enumerate(raw_queue, start=1)
        ],
    }


def finite_number(value: object) -> float | None:
    if not isinstance(value, (int, float)):
        item = getattr(value, "item", None)
        if not callable(item):
            return None
        value = item()
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        return None
    result = float(value)
    return result if math.isfinite(result) else None


def project_reconfirmations(mining: object) -> list[dict[str, object]]:
    if not isinstance(mining, dict):
        return []
    history = mining.get("history")
    if not isinstance(history, list):
        return []

    paid_kings: set[tuple[str, int]] = set()
    raw_paid_kings = mining.get("paid_kings")
    for king in raw_paid_kings if isinstance(raw_paid_kings, list) else []:
        if (
            isinstance(king, dict)
            and isinstance(king.get("round_id"), str)
            and type(king.get("uid")) is int
        ):
            paid_kings.add((king["round_id"], king["uid"]))
    king_times: dict[str, float | None] = {}
    raw_kings = mining.get("kings")
    for king in raw_kings if isinstance(raw_kings, list) else []:
        if isinstance(king, dict) and isinstance(king.get("round_id"), str):
            king_times[king["round_id"]] = finite_number(king.get("applied_at"))

    by_winner: dict[str, dict[str, object]] = {}
    winners: dict[str, tuple[int, float | None]] = {}
    for round_data in history:
        if not isinstance(round_data, dict):
            continue
        round_id = round_data.get("round_id")
        if not isinstance(round_id, str) or not round_id:
            continue
        closed_at = finite_number(round_data.get("closed_at"))
        entries = round_data.get("entries")
        winner = next(
            (
                entry
                for entry in entries
                if isinstance(entry, dict) and entry.get("status") == "winner"
            ),
            None,
        ) if isinstance(entries, list) else None
        winner_uid = winner.get("uid") if winner else round_data.get("winner_uid")
        if type(winner_uid) is int:
            winners[round_id] = (winner_uid, closed_at)

        confirmation = round_data.get("confirmation")
        if not isinstance(confirmation, dict):
            continue
        winner_round = confirmation.get("pending_round_id")
        pending_uid = confirmation.get("pending_uid")
        if not isinstance(winner_round, str) or type(pending_uid) is not int:
            continue

        raw_tasks = confirmation.get("n_tasks")
        tasks = raw_tasks if type(raw_tasks) is int and raw_tasks >= 0 else None
        is_paid_king = (winner_round, pending_uid) in paid_kings
        paid = (
            confirmation.get("paid") is True
            or confirmation.get("payout_status") == "paid"
            or is_paid_king
        )
        confirmed = confirmation.get("confirmed") is True
        no_decision = tasks == 0
        status = (
            "paid"
            if paid
            else "no_decision"
            if no_decision
            else "confirmed_unpaid"
            if confirmed
            else "unpaid"
        )
        has_score = tasks is not None and tasks > 0
        by_winner[winner_round] = {
            "scored_round": round_id,
            "winner_round": winner_round,
            "winner_uid": pending_uid,
            "timestamp": closed_at,
            "status": status,
            "paid_king": is_paid_king,
            "n_tasks": tasks,
            "delta": finite_number(confirmation.get("delta")) if has_score else None,
            "se": finite_number(confirmation.get("se")) if has_score else None,
            "z": finite_number(confirmation.get("z")) if has_score else None,
            "new_pass_rate": (
                finite_number(confirmation.get("new_pass_rate")) if has_score else None
            ),
            "old_pass_rate": (
                finite_number(confirmation.get("old_pass_rate")) if has_score else None
            ),
            "reason": confirmation.get("reason"),
        }

    for round_id, (winner_uid, closed_at) in winners.items():
        if round_id in by_winner:
            continue
        is_paid_king = (round_id, winner_uid) in paid_kings
        by_winner[round_id] = {
            "scored_round": None,
            "winner_round": round_id,
            "winner_uid": winner_uid,
            "timestamp": closed_at,
            "status": "paid" if is_paid_king else "awaiting",
            "paid_king": is_paid_king,
            "n_tasks": None,
            "delta": None,
            "se": None,
            "z": None,
            "new_pass_rate": None,
            "old_pass_rate": None,
            "reason": "No reconfirmation is published in the current history window.",
        }

    for round_id, winner_uid in paid_kings:
        if round_id in by_winner:
            continue
        by_winner[round_id] = {
            "scored_round": None,
            "winner_round": round_id,
            "winner_uid": winner_uid,
            "timestamp": king_times.get(round_id),
            "status": "paid",
            "paid_king": True,
            "n_tasks": None,
            "delta": None,
            "se": None,
            "z": None,
            "new_pass_rate": None,
            "old_pass_rate": None,
            "reason": "Paid king; reconfirmation score is outside the current history window.",
        }

    return sorted(
        by_winner.values(),
        key=lambda item: finite_number(item.get("timestamp")) or 0,
        reverse=True,
    )


def _field(source: object, name: str) -> object:
    if isinstance(source, Mapping):
        return source.get(name)
    return getattr(source, name, None)


def read_metagraph() -> dict[str, object]:
    import bittensor as bt

    subtensor = bt.Subtensor(network=NETWORK)
    supports_context = callable(getattr(subtensor, "__enter__", None)) and callable(
        getattr(subtensor, "__exit__", None)
    )
    context = subtensor if supports_context else nullcontext(subtensor)
    with context as client:
        legacy_reader = getattr(client, "metagraph", None)
        if callable(legacy_reader):
            graph = legacy_reader(netuid=NETUID, lite=True)
        else:
            reader = getattr(client, "read", None)
            if not callable(reader):
                raise AttributeError(
                    "Installed Bittensor Subtensor has no supported metagraph reader"
                )
            graph = reader("metagraph", netuid=NETUID)

    names = (
        "uids",
        "hotkeys",
        "coldkeys",
        "emission",
        "incentive",
        "dividends",
        "validator_permit",
        "alpha_stake",
        "tao_stake",
    )
    values = {name: _field(graph, name) for name in names}
    if values["incentive"] is None:
        values["incentive"] = _field(graph, "incentives")
    rows: list[dict[str, object]] = []
    required = ("hotkeys", "coldkeys", "emission")
    if any(values[name] is not None for name in required):
        if any(values[name] is None for name in required):
            raise ValueError(
                "The metagraph response is missing identity or emission fields"
            )
        count = len(values["hotkeys"])
        if any(value is not None and len(value) != count for value in values.values()):
            raise ValueError("The metagraph vectors have different lengths")
        raw_response = values["uids"] is None
        balance_divisor = 1_000_000_000 if raw_response else 1
        score_divisor = 65_535 if raw_response else 1

        def vector_number(name: str, index: int, divisor: int = 1) -> float | None:
            if values[name] is None:
                return None
            number = finite_number(values[name][index])
            return number / divisor if number is not None else None

        for index in range(count):
            rows.append(
                {
                    "uid": (
                        int(values["uids"][index])
                        if values["uids"] is not None
                        else index
                    ),
                    "hotkey": str(values["hotkeys"][index]),
                    "coldkey": str(values["coldkeys"][index]),
                    "emission": vector_number("emission", index, balance_divisor),
                    "incentive": vector_number("incentive", index, score_divisor),
                    "dividends": vector_number("dividends", index, score_divisor),
                    "validator": (
                        bool(values["validator_permit"][index])
                        if values["validator_permit"] is not None
                        else False
                    ),
                    "alpha_stake": vector_number("alpha_stake", index, balance_divisor),
                    "tao_stake": vector_number("tao_stake", index, balance_divisor),
                }
            )
    else:
        neurons = _field(graph, "neurons")
        if (
            neurons is None
            and isinstance(graph, Iterable)
            and not isinstance(graph, (str, bytes, Mapping))
        ):
            neurons = graph
        if not isinstance(neurons, Iterable) or isinstance(
            neurons, (str, bytes, Mapping)
        ):
            raise ValueError("The metagraph response has no neuron records")
        for neuron in neurons:
            uid = finite_number(_field(neuron, "uid"))
            hotkey = _field(neuron, "hotkey")
            coldkey = _field(neuron, "coldkey")
            emission = finite_number(_field(neuron, "emission"))
            if uid is None or hotkey is None or coldkey is None or emission is None:
                raise ValueError(
                    "A metagraph neuron is missing identity or emission fields"
                )
            rows.append(
                {
                    "uid": int(uid),
                    "hotkey": str(hotkey),
                    "coldkey": str(coldkey),
                    "emission": emission,
                    "incentive": finite_number(_field(neuron, "incentive")),
                    "dividends": finite_number(_field(neuron, "dividends")),
                    "validator": bool(_field(neuron, "validator_permit")),
                    "alpha_stake": finite_number(_field(neuron, "alpha_stake")),
                    "tao_stake": finite_number(_field(neuron, "tao_stake")),
                }
            )
    block_number = finite_number(_field(graph, "block"))
    block = int(block_number) if block_number is not None else None
    return {"block": block, "rows": rows, "observed_at": time.time()}


def _source_result(
    name: str, future: object, data: dict[str, object], errors: dict[str, str]
) -> None:
    try:
        data[name] = future.result()
    except Exception as error:
        errors[name] = f"{type(error).__name__}: {error}"


def create_snapshot() -> dict[str, object]:
    data: dict[str, object] = {}
    errors: dict[str, str] = {}
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = {
            "mining": pool.submit(fetch_json, MINING_URL),
            "metagraph": pool.submit(read_metagraph),
            "site_data": pool.submit(fetch_json, SITE_DATA_URL),
            "slots_state": pool.submit(fetch_json, SLOTS_STATE_URL),
        }
        for name, future in futures.items():
            _source_result(name, future, data, errors)

    mining = data.get("mining") if isinstance(data.get("mining"), dict) else {}
    queue = mining.get("queue") if isinstance(mining.get("queue"), dict) else {}
    site_data = data.get("site_data")
    full_queue: list[dict[str, object]] = []
    full_queue_total: int | None = None
    queue_error = errors.get("site_data")
    if "site_data" in data:
        try:
            full_queue, full_queue_total = parse_waiting_queue(site_data)
            queue_error = None
        except ValueError as error:
            queue_error = str(error)
    queue_is_full = "site_data" in data and queue_error is None
    if not queue_is_full and queue_error is None:
        queue_error = "AFFiNE site-data.json is unavailable."
    preview = queue.get("next") if isinstance(queue.get("next"), list) else []
    queue_rows = (
        full_queue
        if queue_is_full
        else [row for row in preview if isinstance(row, dict)]
    )
    queue_total = full_queue_total if queue_is_full else queue.get("length")
    metagraph = data.get("metagraph") if isinstance(data.get("metagraph"), dict) else {}
    neurons = metagraph.get("rows") if isinstance(metagraph.get("rows"), list) else []
    identities_available = "metagraph" in data
    identities_by_hotkey = {
        row["hotkey"]: {"uid": row.get("uid"), "coldkey": row.get("coldkey")}
        for row in neurons
        if isinstance(row, dict)
        and isinstance(row.get("hotkey"), str)
        and type(row.get("uid")) is int
        and isinstance(row.get("coldkey"), str)
    }
    enriched_queue_rows = []
    for row in queue_rows:
        hotkey = row.get("hotkey")
        identity = identities_by_hotkey.get(hotkey) if isinstance(hotkey, str) else None
        enriched_queue_rows.append(
            {
                **row,
                "uid": identity.get("uid") if identity else None,
                "coldkey": identity.get("coldkey") if identity else None,
                "identity_status": (
                    "current"
                    if identity
                    else "not_registered" if identities_available else "unverified"
                ),
            }
        )
    queue_rows = enriched_queue_rows
    slots_state: dict[str, object] = {
        "ok": False,
        "error": errors.get("slots_state", "AFFiNE Slots state is unavailable."),
        "active": [],
        "queue": [],
    }
    if "slots_state" in data:
        try:
            slots_state = project_slots_state(
                data["slots_state"], identities_by_hotkey, identities_available
            )
        except ValueError as error:
            slots_state["error"] = str(error)
    history = mining.get("history") if isinstance(mining.get("history"), list) else []
    recent_rounds = [row for row in history if isinstance(row, dict)]
    current_round = (
        mining.get("round") if isinstance(mining.get("round"), dict) else None
    )

    latest_by_hotkey: dict[str, dict[str, object]] = {}
    for round_data in recent_rounds:
        entries = (
            round_data.get("entries")
            if isinstance(round_data.get("entries"), list)
            else []
        )
        for entry in entries:
            if isinstance(entry, dict) and isinstance(entry.get("hotkey"), str):
                round_id = round_data.get("round_id")
                previous = latest_by_hotkey.get(entry["hotkey"])
                if not isinstance(previous, dict) or str(round_id or "") > str(
                    previous.get("round_id") or ""
                ):
                    latest_by_hotkey[entry["hotkey"]] = {
                        "round_id": round_id,
                        "status": entry.get("status", "entered"),
                    }

    groups: dict[str, dict[str, object]] = {}
    enriched_neurons = []
    for neuron in neurons:
        if not isinstance(neuron, dict):
            continue
        hotkey = neuron.get("hotkey")
        enriched = dict(neuron)
        enriched["last_v2"] = (
            latest_by_hotkey.get(hotkey) if isinstance(hotkey, str) else None
        )
        enriched_neurons.append(enriched)
        coldkey = neuron.get("coldkey")
        if not isinstance(coldkey, str):
            continue
        group = groups.setdefault(
            coldkey,
            {
                "coldkey": coldkey,
                "hotkeys": [],
                "uids": [],
                "emission": 0.0,
                "alpha_stake": 0.0,
                "tao_stake": 0.0,
            },
        )
        group["hotkeys"].append({"uid": neuron.get("uid"), "hotkey": hotkey})
        group["uids"].append(neuron.get("uid"))
        for field in ("emission", "alpha_stake", "tao_stake"):
            value = neuron.get(field)
            if (
                isinstance(value, (int, float))
                and not isinstance(value, bool)
                and math.isfinite(value)
            ):
                group[field] += value

    def round_summary(
        round_data: dict[str, object], active: bool = False
    ) -> dict[str, object]:
        entries = (
            round_data.get("entries")
            if isinstance(round_data.get("entries"), list)
            else []
        )
        winner = next(
            (
                entry
                for entry in entries
                if isinstance(entry, dict) and entry.get("status") == "winner"
            ),
            None,
        )
        return {
            "round_id": round_data.get("round_id"),
            "outcome": round_data.get("outcome"),
            "phase": mining.get("phase") if active else None,
            "opened_at": round_data.get("opened_at"),
            "closed_at": round_data.get("closed_at"),
            "seats": round_data.get("seats", len(entries)),
            "entry_count": len(entries),
            "winner_uid": winner.get("uid") if winner else round_data.get("winner_uid"),
            "winner_hotkey": winner.get("hotkey") if winner else None,
            "active": active,
        }

    rounds = [round_summary(round_data) for round_data in recent_rounds]
    if current_round:
        rounds.append(round_summary(current_round, active=True))
    rounds.sort(key=lambda row: str(row.get("round_id") or ""), reverse=True)
    active_entries = current_round.get("entries", []) if current_round else []
    recent_wins = sum(
        entry.get("status") == "winner" and round_data.get("outcome") == "applied"
        for round_data in recent_rounds
        for entry in (
            round_data.get("entries")
            if isinstance(round_data.get("entries"), list)
            else []
        )
        if isinstance(entry, dict)
    )
    enriched_neurons.sort(key=lambda row: row.get("emission") or 0, reverse=True)

    return {
        "updated_at": time.time(),
        "netuid": NETUID,
        "network": NETWORK,
        "block": metagraph.get("block"),
        "mining_schema": mining.get("schema"),
        "phase": mining.get("phase"),
        "current_round": current_round,
        "sources": {
            "mining": {
                "ok": "mining" in data,
                "error": errors.get("mining"),
                "updated_at": mining.get("generated_at"),
            },
            "site_queue": {
                "ok": queue_is_full,
                "error": queue_error,
                "updated_at": (
                    site_data.get("generated_at")
                    if isinstance(site_data, dict)
                    else None
                ),
            },
            "metagraph": {
                "ok": "metagraph" in data,
                "error": errors.get("metagraph"),
                "updated_at": metagraph.get("observed_at"),
            },
            "slots_state": {
                "ok": slots_state.get("ok") is True,
                "error": slots_state.get("error"),
                "updated_at": slots_state.get("updated_at"),
            },
        },
        "stats": {
            "registered": len(neurons),
            "coldkeys": len(groups),
            "v2_rounds": len(recent_rounds),
            "v2_winners": recent_wins,
            "active_round_entries": len(active_entries),
        },
        "queue": {
            "ready": queue_rows,
            "waiting": queue_rows,
            "length": queue_total,
            "shown": len(queue_rows),
            "full_list": queue_is_full,
        },
        "slots": {
            **slots_state,
            "v2_queue": queue_rows,
            "v2_queue_length": queue_total,
            "v2_queue_full": queue_is_full,
        },
        "kings": (
            mining.get("kings", []) if isinstance(mining.get("kings"), list) else []
        ),
        "reconfirmations": project_reconfirmations(mining),
        "neurons": enriched_neurons,
        "rounds": rounds,
        "round_history_count": len(recent_rounds),
        "errors": errors,
    }


def get_snapshot(force: bool = False) -> dict[str, object]:
    with _cache_lock:
        cached_data = _cache["data"]
        if (
            not force
            and isinstance(cached_data, dict)
            and time.time() - float(_cache["at"]) < CACHE_SECONDS
        ):
            return cached_data
        snapshot = create_snapshot()
        _cache["at"] = time.time()
        _cache["data"] = snapshot
        return snapshot


def get_mining_status(force: bool = False) -> dict[str, object]:
    with _mining_lock:
        cached_data = _mining_state["data"]
        if (
            not force
            and isinstance(cached_data, dict)
            and time.time() - float(_mining_state["at"]) < MINING_CACHE_SECONDS
        ):
            return cached_data

        payload = fetch_json(MINING_URL)
        if not isinstance(payload, dict):
            raise ValueError("AFFiNE mining status returned an unexpected response.")
        accepting = payload.get(
            "accepting_submissions", payload.get("accept_submissions")
        )
        if accepting is not None and type(accepting) is not bool:
            raise ValueError(
                "AFFiNE mining status has no boolean accepting_submissions value."
            )
        status_value = payload.get("status")
        status = status_value if isinstance(status_value, str) else None
        observed_at = time.time()
        if accepting is True and _mining_state["previous_accepting"] is not True:
            _mining_state["accepting_since"] = observed_at
        if accepting is False:
            _mining_state["accepting_since"] = None
        if accepting is not None:
            _mining_state["previous_accepting"] = accepting
        current_round = (
            payload.get("round") if isinstance(payload.get("round"), dict) else None
        )
        result = {
            "accepting_submissions": accepting,
            "status": status,
            "blocked": status == "discovery_binding_error"
            or payload.get("status") == "discovery_binding_error",
            "accepting_since": _mining_state["accepting_since"],
            "schema": payload.get("schema"),
            "phase": payload.get("phase"),
            "round": (
                {
                    "round_id": current_round.get("round_id"),
                    "seats": current_round.get("seats"),
                    "entries": (
                        len(current_round.get("entries", []))
                        if isinstance(current_round.get("entries"), list)
                        else 0
                    ),
                }
                if current_round
                else None
            ),
            "observed_at": observed_at,
        }
        _mining_state["at"] = observed_at
        _mining_state["data"] = result
        return result


def _tmc_fetch_json(url: str) -> object:
    global _tmc_next_request_at, _tmc_blocked_until
    for attempt in range(4):
        with _tmc_rate_lock:
            now = time.monotonic()
            wait = max(_tmc_next_request_at, _tmc_blocked_until) - now
            if wait > 0:
                time.sleep(wait)
            _tmc_next_request_at = time.monotonic() + TMC_REQUEST_INTERVAL
        try:
            return fetch_json(url)
        except urllib.error.HTTPError as error:
            if error.code != 429 or attempt == 3:
                raise
            retry_after = error.headers.get("Retry-After") if error.headers else None
            try:
                delay = (
                    max(1.0, float(retry_after)) if retry_after else 2.0 * (attempt + 1)
                )
            except ValueError:
                delay = 2.0 * (attempt + 1)
            with _tmc_rate_lock:
                _tmc_blocked_until = max(_tmc_blocked_until, time.monotonic() + delay)
    raise RuntimeError("Taomarketcap rate limit retry loop ended unexpectedly.")


def _coldkey_transfer_edges(
    coldkey: str,
    progress_callback: Callable[[int, int, int], None] | None = None,
) -> dict[str, dict[str, object]]:
    with _transfer_history_lock:
        cached = _transfer_history_cache.get(coldkey)
        known_ids = set(cached["watermark_ids"]) if cached else set()
        edges = {
            recipient: dict(summary)
            for recipient, summary in (cached["edges"].items() if cached else [])
        }

    new_transfers: list[dict[str, object]] = []
    watermark_ids: set[str] = set()
    offset = 0
    total: int | None = None
    page_size = 100
    page_number = 0
    records_scanned = 0
    found_anchor = False
    while True:
        query = urllib.parse.urlencode(
            {
                "coldkey": coldkey,
                "limit": page_size,
                "offset": offset,
                "success": "true",
                "ordering": "-block_number",
            }
        )
        response = _tmc_fetch_json(f"{TMC_TRANSFERS_URL}?{query}")
        if not isinstance(response, dict) or not isinstance(
            response.get("results"), list
        ):
            raise ValueError(
                f"Taomarketcap returned an invalid transfer page for {coldkey}."
            )
        count = response.get("count")
        if type(count) is not int or count < 0:
            raise ValueError(
                f"Taomarketcap returned an invalid transfer count for {coldkey}."
            )
        if total is None:
            total = count
        page = response["results"]
        page_number += 1
        if page_number == 1:
            watermark_ids = {
                str(transfer["id"])
                for transfer in page
                if isinstance(transfer, dict) and transfer.get("id") is not None
            }
        for transfer in page:
            if not isinstance(transfer, dict):
                raise ValueError(
                    f"Taomarketcap returned an invalid transfer record for {coldkey}."
                )
            sender = transfer.get("from_coldkey")
            recipient = transfer.get("to_coldkey")
            if sender != coldkey and recipient != coldkey:
                raise ValueError(
                    f"Taomarketcap ignored the coldkey filter for {coldkey}."
                )
            transfer_id = transfer.get("id")
            normalized_id = str(transfer_id) if transfer_id is not None else None
            if cached and normalized_id is not None and normalized_id in known_ids:
                found_anchor = True
                break
            new_transfers.append(transfer)
            records_scanned += 1
        if progress_callback:
            progress_callback(
                page_number,
                page_number if found_anchor else max(1, math.ceil(total / page_size)),
                records_scanned,
            )
        if found_anchor:
            break
        if "next" not in response:
            raise ValueError(f"Taomarketcap omitted the next-page field for {coldkey}.")
        next_page = response["next"]
        if next_page is None:
            break
        if not isinstance(next_page, str):
            raise ValueError(
                f"Taomarketcap returned an invalid next-page link for {coldkey}."
            )
        next_parts = urllib.parse.urlsplit(next_page)
        endpoint_parts = urllib.parse.urlsplit(TMC_TRANSFERS_URL)
        next_query = urllib.parse.parse_qs(next_parts.query)
        if (
            next_parts.scheme not in ("http", "https")
            or next_parts.netloc.lower() != endpoint_parts.netloc.lower()
            or next_parts.path != endpoint_parts.path
            or next_query.get("coldkey") != [coldkey]
        ):
            raise ValueError(
                f"Taomarketcap returned an unexpected next-page link for {coldkey}."
            )
        next_offsets = next_query.get("offset")
        try:
            next_offset = int(next_offsets[0]) if next_offsets else -1
        except ValueError:
            next_offset = -1
        if next_offset <= offset:
            raise ValueError(
                f"Taomarketcap returned a non-advancing next page for {coldkey}."
            )
        if not page:
            raise ValueError(
                f"Taomarketcap returned an empty page with more results for {coldkey}."
            )
        offset = next_offset

    if cached and not found_anchor:
        # If the provider no longer exposes the saved watermark, rebuild rather
        # than double-counting an entire scan into the cached summary.
        edges = {}
    for transfer in new_transfers:
        sender = transfer.get("from_coldkey")
        recipient = transfer.get("to_coldkey")
        if transfer.get("success") is not True:
            continue
        counterparty = recipient if sender == coldkey else sender
        if not isinstance(counterparty, str) or counterparty == coldkey:
            continue
        summary = edges.setdefault(counterparty, {"count": 0, "latest": None})
        summary["count"] = int(summary["count"]) + 1
        timestamp = transfer.get("timestamp")
        if isinstance(timestamp, str) and (
            not isinstance(summary["latest"], str) or timestamp > summary["latest"]
        ):
            summary["latest"] = timestamp

    with _transfer_history_lock:
        _transfer_history_cache[coldkey] = {
            "watermark_ids": watermark_ids,
            "edges": edges,
            "updated_at": time.time(),
        }
    return edges


def _set_owner_analysis(
    job_id: str,
    *,
    status: str | None = None,
    progress: int | None = None,
    total: int | None = None,
    message: str | None = None,
    data: dict[str, object] | None = None,
    error: str | None = None,
) -> None:
    with _owner_analysis_lock:
        if _owner_analysis_state["job_id"] != job_id:
            return
        if status is not None:
            _owner_analysis_state["status"] = status
        if progress is not None:
            _owner_analysis_state["progress"] = progress
        if total is not None:
            _owner_analysis_state["total"] = total
        if message is not None:
            _owner_analysis_state["message"] = message
        if data is not None:
            _owner_analysis_state["data"] = data
        if error is not None:
            _owner_analysis_state["error"] = error
        _owner_analysis_state["updated_at"] = time.time()


def _round_record(round_number: int) -> dict[str, object]:
    round_id = f"r{round_number:06d}"
    url = f"https://affine.io/public/rounds/{round_id}/round.json"
    record = fetch_json(url)
    if not isinstance(record, dict) or (
        isinstance(record.get("round_id"), str) and record["round_id"] != round_id
    ):
        raise ValueError(f"AFFiNE returned an invalid public record for {round_id}.")
    return {**record, "round_id": round_id}


def _round_eval_ids(round_record: Mapping[str, object]) -> tuple[list[str], set[str]]:
    draw = round_record.get("draw")
    if not isinstance(draw, dict):
        raise ValueError(ROUND_EVAL_NO_DRAW)
    task_ids = draw.get("task_ids")
    anchors = draw.get("anchor_ids", [])
    if (
        not isinstance(task_ids, list)
        or any(not isinstance(task_id, str) or not task_id for task_id in task_ids)
        or len(task_ids) != len(set(task_ids))
    ):
        raise ValueError("the public round draw has invalid or duplicate task IDs")
    if (
        not isinstance(anchors, list)
        or any(not isinstance(task_id, str) or not task_id for task_id in anchors)
        or len(anchors) != len(set(anchors))
    ):
        raise ValueError("the public round draw has invalid or duplicate anchor IDs")
    anchor_ids = set(anchors)
    if not anchor_ids.issubset(task_ids):
        raise ValueError("the public round anchors are not a subset of its draw")
    eval_ids = [task_id for task_id in task_ids if task_id not in anchor_ids]
    expected = round_record.get("n_tasks")
    if type(expected) is int and expected != len(eval_ids):
        raise ValueError(
            f"the public round declares {expected} eval tasks but draws {len(eval_ids)}"
        )
    return eval_ids, anchor_ids


def _round_eval_source_root() -> Path:
    configured = os.environ.get("AFFINE_SOURCE_ROOT")
    candidates = (
        [Path(configured).expanduser()]
        if configured
        else [Path(__file__).resolve().parent.parent / "carla" / "affine"]
    )
    for candidate in candidates:
        if (
            (candidate / "miner" / "data" / "gate-pool-v2.jsonl").is_file()
            and (candidate / "gen_task_list" / "gen_ids.json").is_file()
            and (candidate / "v2" / "sn120_v2" / "envs" / "reserve").is_dir()
        ):
            return candidate
    raise FileNotFoundError(
        "Round task sources are unavailable; set AFFINE_SOURCE_ROOT to the AFFiNE checkout."
    )


def _load_round_eval_task_sources(
    task_ids: set[str],
    prompt_keys: set[str] | None = None,
) -> dict[str, dict[str, object]]:
    prompt_keys = prompt_keys or set()
    if not task_ids and not prompt_keys:
        return {}
    root = _round_eval_source_root()
    sources: dict[str, dict[str, object]] = {}
    used_shards: set[str] = set()

    def add(row: object, origin: str) -> None:
        if not isinstance(row, dict):
            raise ValueError(f"{origin} contains a non-object task record.")
        task_id = row.get("id")
        env, prompt, answer = row.get("env"), row.get("problem"), row.get("answer")
        requested_id = task_id in task_ids
        requested_prompt = (
            isinstance(prompt, str)
            and _normalize_round_batch_prompt(prompt) in prompt_keys
        )
        if not requested_id and not requested_prompt:
            return
        if not all(isinstance(value, str) for value in (env, prompt, answer)):
            raise ValueError(f"{origin} has an invalid task record for {task_id}.")
        category = task_id.split(":", 1)[0]
        if category == "gen":
            source_group = "gen"
            source_detail = row.get("source") or "SN120 generated task"
        elif category == "dapo":
            source_group = "dapo"
            source_detail = row.get("source") or "Built-in DAPO pool"
        elif category == "math":
            source_group = "math"
            source_detail = row.get("source") or "Built-in math pool"
        else:
            source_group = "shards"
            source_detail = row.get("source") or f"Reserve shard · {category}"
        normalized = {
            "task_id": task_id,
            "category": category,
            "source_group": source_group,
            "source_detail": str(source_detail),
            "env": env,
            "prompt": prompt,
            "answer": answer,
            "license": row.get("license"),
        }
        previous = sources.get(task_id)
        if previous is not None and any(
            previous[key] != normalized[key] for key in ("env", "prompt", "answer")
        ):
            raise ValueError(f"conflicting prompt sources for task {task_id}.")
        sources.setdefault(task_id, normalized)

    pool_path = root / "miner" / "data" / "gate-pool-v2.jsonl"
    with pool_path.open(encoding="utf-8") as source:
        for line_number, line in enumerate(source, start=1):
            if line.strip():
                add(json.loads(line), f"{pool_path}:{line_number}")

    gen_path = root / "gen_task_list" / "gen_ids.json"
    gen_rows = json.loads(gen_path.read_text(encoding="utf-8"))
    if not isinstance(gen_rows, list):
        raise ValueError(f"{gen_path} must contain a JSON list.")
    for index, row in enumerate(gen_rows, start=1):
        add(row, f"{gen_path}:entry {index}")

    reserve = root / "v2" / "sn120_v2" / "envs" / "reserve"
    manifest_path = reserve / "MANIFEST.jsonl"
    manifest: dict[str, str] = {}
    with manifest_path.open(encoding="utf-8") as source:
        for line_number, line in enumerate(source, start=1):
            if not line.strip():
                continue
            row = json.loads(line)
            if isinstance(row, dict) and isinstance(row.get("shard"), str):
                manifest[row["shard"]] = str(row.get("sha256") or "")

    shards_dir = reserve / "shards"
    for shard_path in sorted(shards_dir.glob("*.jsonl")):
        expected_hash = manifest.get(shard_path.name)
        if expected_hash is None:
            continue
        raw = shard_path.read_bytes()
        found_ids: set[str] = set()
        for line_number, line in enumerate(raw.decode("utf-8").splitlines(), start=1):
            if not line.strip():
                continue
            row = json.loads(line)
            if isinstance(row, dict):
                task_id = row.get("id")
                prompt = row.get("problem")
                if task_id in task_ids or (
                    isinstance(prompt, str)
                    and _normalize_round_batch_prompt(prompt) in prompt_keys
                ):
                    add(row, f"{shard_path}:{line_number}")
                    if isinstance(task_id, str):
                        found_ids.add(task_id)
        if found_ids:
            if hashlib.sha256(raw).hexdigest() != expected_hash:
                raise ValueError(
                    f"Reserve shard {shard_path.name} does not match its manifest hash."
                )
            used_shards.add(shard_path.name)

    missing = task_ids - sources.keys()
    if missing:
        examples = ", ".join(sorted(missing)[:8])
        raise ValueError(
            f"No local prompt source for {len(missing)} round tasks (for example: {examples})."
        )
    return sources


def project_round_eval(
    round_record: Mapping[str, object],
    task_sources: Mapping[str, Mapping[str, object]],
) -> dict[str, object]:
    round_id = round_record.get("round_id")
    eval_ids, anchor_ids = _round_eval_ids(round_record)
    missing = [task_id for task_id in eval_ids if task_id not in task_sources]
    if missing:
        raise ValueError(
            f"No prompt source for {len(missing)} eval tasks in {round_id}."
        )
    tasks = [
        {
            key: task_sources[task_id].get(key)
            for key in (
                "task_id",
                "category",
                "source_group",
                "source_detail",
                "env",
                "prompt",
                "license",
            )
        }
        for task_id in eval_ids
    ]
    return {
        "round_id": round_id,
        "outcome": round_record.get("outcome"),
        "closed_at": round_record.get("closed_at"),
        "eval_count": len(tasks),
        "draw_task_count": len(eval_ids) + len(anchor_ids),
        "anchor_count": len(anchor_ids),
        "category_counts": dict(sorted(Counter(task["category"] for task in tasks).items())),
        "source_counts": dict(
            sorted(Counter(task["source_group"] for task in tasks).items())
        ),
        "tasks": tasks,
    }


def project_origin_winner_comparison(
    round_record: Mapping[str, object],
    task_sources: Mapping[str, Mapping[str, object]],
) -> dict[str, object]:
    round_id = round_record.get("round_id")
    draw = round_record.get("draw")
    if not isinstance(draw, dict) or not isinstance(draw.get("task_ids"), list):
        raise ValueError(f"the public round draw is unavailable for {round_id}")
    draw_ids = draw["task_ids"]

    origin_by_box = round_record.get("null_outcomes")
    if not isinstance(origin_by_box, dict) or not origin_by_box:
        return {
            "status": "no_origin_outcomes",
            "round_id": round_id,
            "eval_count": len(_round_eval_ids(round_record)[0]),
            "message": "The round has no published origin (null M) outcome vectors.",
            "tasks": [],
        }
    origin_outcomes: list[str] = []
    for vectors in origin_by_box.values():
        if not isinstance(vectors, list) or any(
            not isinstance(vector, str) or len(vector) != len(draw_ids)
            for vector in vectors
        ):
            return {
                "status": "invalid_origin_outcomes",
                "round_id": round_id,
                "message": "The origin outcome vectors do not align with the public draw.",
                "tasks": [],
            }
        origin_outcomes.extend(vectors)
    if not origin_outcomes:
        return {
            "status": "no_origin_outcomes",
            "round_id": round_id,
            "eval_count": len(_round_eval_ids(round_record)[0]),
            "message": "The round has no published origin (null M) outcome vectors.",
            "tasks": [],
        }

    winner_outcomes = round_record.get("winner_outcomes")
    if not isinstance(winner_outcomes, list) or not winner_outcomes:
        return {
            "status": "no_winner_outcomes",
            "round_id": round_id,
            "message": "The round has no published winner outcome vectors to compare.",
            "tasks": [],
        }
    if any(
        not isinstance(outcomes, str) or len(outcomes) != len(draw_ids)
        for outcomes in winner_outcomes
    ):
        return {
            "status": "invalid_winner_outcomes",
            "round_id": round_id,
            "message": "The winner outcome vectors do not align with the public draw.",
            "tasks": [],
        }

    eval_ids, _ = _round_eval_ids(round_record)
    index_by_id = {task_id: index for index, task_id in enumerate(draw_ids)}
    tasks: list[dict[str, object]] = []
    transitions: Counter[str] = Counter()
    origin_status_counts: Counter[str] = Counter()
    winner_status_counts: Counter[str] = Counter()
    source_stats: dict[str, dict[str, object]] = {}
    origin_passes = winner_passes = 0
    for task_id in eval_ids:
        position = index_by_id[task_id]
        origin_results = [sample[position] for sample in origin_outcomes]
        winner_results = [sample[position] for sample in winner_outcomes]
        task_origin_passes = sum(result == "P" for result in origin_results)
        task_winner_passes = sum(result == "P" for result in winner_results)
        if task_winner_passes * len(origin_results) > task_origin_passes * len(winner_results):
            transition = "improved"
        elif task_winner_passes * len(origin_results) < task_origin_passes * len(winner_results):
            transition = "regressed"
        else:
            transition = "unchanged"
        transitions[transition] += 1
        origin_status = (
            "P"
            if task_origin_passes == len(origin_results)
            else "mixed"
            if task_origin_passes
            else "nonpass"
        )
        winner_status = (
            "P"
            if task_winner_passes == len(winner_results)
            else "mixed"
            if task_winner_passes
            else "nonpass"
        )
        origin_status_counts[origin_status] += 1
        winner_status_counts[winner_status] += 1
        origin_passes += task_origin_passes
        winner_passes += task_winner_passes
        source = task_sources.get(task_id, {})
        source_group = str(source.get("source_group") or "unknown")
        stats = source_stats.setdefault(
            source_group,
            {
                "source_group": source_group,
                "task_count": 0,
                "improved": 0,
                "regressed": 0,
                "unchanged": 0,
                "origin_passes": 0,
                "origin_total": 0,
                "winner_passes": 0,
                "winner_total": 0,
            },
        )
        stats["task_count"] = int(stats["task_count"]) + 1
        stats[transition] = int(stats[transition]) + 1
        stats["origin_passes"] = int(stats["origin_passes"]) + task_origin_passes
        stats["origin_total"] = int(stats["origin_total"]) + len(origin_results)
        stats["winner_passes"] = int(stats["winner_passes"]) + task_winner_passes
        stats["winner_total"] = int(stats["winner_total"]) + len(winner_results)
        tasks.append(
            {
                "task_id": task_id,
                "category": source.get("category"),
                "source_group": source_group,
                "origin_outcomes": "".join(origin_results),
                "winner_outcomes": "".join(winner_results),
                "origin_passes": task_origin_passes,
                "origin_samples": len(origin_results),
                "winner_passes": task_winner_passes,
                "winner_samples": len(winner_results),
                "transition": transition,
            }
        )

    source_breakdown = []
    for stats in source_stats.values():
        origin_rate = int(stats["origin_passes"]) / int(stats["origin_total"])
        winner_rate = int(stats["winner_passes"]) / int(stats["winner_total"])
        source_breakdown.append(
            {
                **stats,
                "origin_pass_rate": origin_rate,
                "winner_pass_rate": winner_rate,
                "delta_pp": (winner_rate - origin_rate) * 100,
            }
        )
    origin_total = len(tasks) * len(origin_outcomes)
    winner_total = len(tasks) * len(winner_outcomes)
    origin_rate = origin_passes / origin_total if origin_total else 0
    winner_rate = winner_passes / winner_total if winner_total else 0
    return {
        "status": "available",
        "round_id": round_id,
        "eval_count": len(tasks),
        "anchor_count": len(draw.get("anchor_ids", [])),
        "origin_samples_per_task": len(origin_outcomes),
        "winner_samples_per_task": len(winner_outcomes),
        "origin_passes": origin_passes,
        "origin_total": origin_total,
        "winner_passes": winner_passes,
        "winner_total": winner_total,
        "origin_status_counts": dict(sorted(origin_status_counts.items())),
        "winner_status_counts": dict(sorted(winner_status_counts.items())),
        "transition_counts": dict(sorted(transitions.items())),
        "origin_pass_rate": origin_rate,
        "winner_pass_rate": winner_rate,
        "delta_pp": (winner_rate - origin_rate) * 100,
        "source_breakdown": sorted(
            source_breakdown, key=lambda row: str(row["source_group"])
        ),
        "tasks": tasks,
    }


def _round_batch_record(round_id: str) -> dict[str, object] | None:
    try:
        batch = fetch_json(ROUND_BATCH_URL.format(round_id=round_id))
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return None
        raise
    if not isinstance(batch, dict):
        raise ValueError(f"the published winner batch for {round_id} is not a JSON object")
    return batch


def _round_batch_groups(batch: Mapping[str, object]) -> list[dict[str, object]]:
    groups: list[dict[str, object]] = []
    direct_groups = batch.get("groups")
    if isinstance(direct_groups, list):
        groups.extend(group for group in direct_groups if isinstance(group, dict))
    stages = batch.get("stages")
    if isinstance(stages, list):
        for stage in stages:
            if isinstance(stage, dict) and isinstance(stage.get("groups"), list):
                groups.extend(
                    group for group in stage["groups"] if isinstance(group, dict)
                )
    if groups:
        return groups

    seen_prompts: set[str] = set()
    collections = [batch.get("sft")]
    if isinstance(stages, list):
        collections.extend(
            stage.get("sft") for stage in stages if isinstance(stage, dict)
        )
    for collection in collections:
        if not isinstance(collection, list):
            continue
        for example in collection:
            if isinstance(example, dict) and isinstance(example.get("prompt"), str):
                prompt = example["prompt"]
                if prompt not in seen_prompts:
                    seen_prompts.add(prompt)
                    groups.append({"prompt": prompt, "rollouts": []})
    return groups


def _normalize_round_batch_prompt(prompt: str) -> str:
    if prompt.startswith(ROUND_BATCH_SYSTEM_PROMPT + "\n\n"):
        prompt = prompt[len(ROUND_BATCH_SYSTEM_PROMPT) + 2 :]
    return prompt.strip()


def project_winner_batch_categories(
    batch_record: Mapping[str, object] | None,
    task_sources: Mapping[str, Mapping[str, object]],
) -> dict[str, object]:
    if batch_record is None:
        return {
            "status": "not_published",
            "message": "No public winner batch is available for this round.",
            "source_breakdown": [],
        }

    ids_by_prompt: dict[str, set[str]] = {}
    for task_id, source in task_sources.items():
        prompt = source.get("prompt")
        if isinstance(prompt, str):
            ids_by_prompt.setdefault(
                _normalize_round_batch_prompt(prompt), set()
            ).add(task_id)

    category_stats: dict[str, dict[str, object]] = {}
    matched_groups = unmatched_groups = ambiguous_groups = 0
    task_ids_by_category: dict[str, set[str]] = {}
    for group in _round_batch_groups(batch_record):
        prompt = group.get("prompt")
        if not isinstance(prompt, str):
            unmatched_groups += 1
            continue
        matching_ids = ids_by_prompt.get(_normalize_round_batch_prompt(prompt), set())
        if not matching_ids:
            unmatched_groups += 1
            continue
        if len(matching_ids) != 1:
            ambiguous_groups += 1
            continue

        task_id = next(iter(matching_ids))
        source = task_sources[task_id]
        source_group = str(source.get("source_group") or "unknown")
        stats = category_stats.setdefault(
            source_group,
            {"source_group": source_group, "batch_groups": 0, "rollouts": 0},
        )
        stats["batch_groups"] = int(stats["batch_groups"]) + 1
        rollouts = group.get("rollouts")
        stats["rollouts"] = int(stats["rollouts"]) + (
            len(rollouts) if isinstance(rollouts, list) else 0
        )
        task_ids_by_category.setdefault(source_group, set()).add(task_id)
        matched_groups += 1

    source_breakdown = []
    for source_group, stats in category_stats.items():
        source_breakdown.append(
            {
                **stats,
                "task_ids": len(task_ids_by_category[source_group]),
            }
        )
    source_breakdown.sort(key=lambda row: str(row["source_group"]))
    unique_task_count = sum(len(task_ids) for task_ids in task_ids_by_category.values())
    return {
        "status": "available",
        "batch_version": batch_record.get("version"),
        "batch_group_count": len(_round_batch_groups(batch_record)),
        "matched_group_count": matched_groups,
        "unique_task_count": unique_task_count,
        "unmatched_group_count": unmatched_groups,
        "ambiguous_group_count": ambiguous_groups,
        "source_breakdown": source_breakdown,
    }


def get_winner_batch_categories(round_id: str) -> dict[str, object]:
    if not re.fullmatch(r"r\d{6}", round_id):
        raise ValueError("Invalid round ID for winner batch lookup.")
    now = time.time()
    with _round_batch_lock:
        cached = _round_batch_cache.get(round_id)
        if cached and now - cached[0] < ROUND_BATCH_CACHE_SECONDS:
            return cached[1]

    batch = _round_batch_record(round_id)
    if batch is None:
        result = project_winner_batch_categories(None, {})
    else:
        groups = _round_batch_groups(batch)
        prompts = {
            _normalize_round_batch_prompt(group["prompt"])
            for group in groups
            if isinstance(group.get("prompt"), str)
        }
        task_sources = _load_round_eval_task_sources(set(), prompts)
        result = project_winner_batch_categories(batch, task_sources)
    with _round_batch_lock:
        _round_batch_cache[round_id] = (time.time(), result)
    return result


def _build_round_eval_bundle() -> dict[str, object]:
    mining = fetch_json(MINING_URL)
    if not isinstance(mining, dict):
        raise ValueError("AFFiNE mining.json is unavailable.")
    history = mining.get("history")
    if not isinstance(history, list):
        raise ValueError("AFFiNE mining.json has no round history.")
    recent = sorted(
        (row for row in history if isinstance(row, dict)),
        key=lambda row: finite_number(row.get("closed_at")) or 0,
        reverse=True,
    )[:ROUND_EVAL_HISTORY_LIMIT]
    records: dict[str, dict[str, object]] = {}
    errors: dict[str, str] = {}
    with ThreadPoolExecutor(max_workers=8) as pool:
        futures = {}
        for row in recent:
            round_id = row.get("round_id")
            match = re.fullmatch(r"r(\d{6})", str(round_id or ""))
            if not match:
                errors[str(round_id or "unknown")] = "Invalid round ID in mining history."
                continue
            round_id = str(round_id)
            futures[pool.submit(_round_record, int(match.group(1)))] = round_id
        for future in as_completed(futures):
            round_id = futures[future]
            try:
                records[round_id] = future.result()
            except Exception as error:
                errors[round_id] = f"{type(error).__name__}: {error}"

    source_ids: set[str] = set()
    for round_id, record in records.items():
        try:
            _round_eval_ids(record)
            draw = record["draw"]
            source_ids.update(draw["task_ids"])
        except ValueError as error:
            errors[round_id] = str(error)
    task_sources = _load_round_eval_task_sources(source_ids)

    details: dict[str, dict[str, object]] = {}
    summaries = []
    for row in recent:
        round_id = str(row.get("round_id") or "unknown")
        if round_id in errors:
            summaries.append(
                {
                    "round_id": round_id,
                    "closed_at": row.get("closed_at"),
                    "error": errors[round_id],
                }
            )
            continue
        detail = project_round_eval(records[round_id], task_sources)
        detail["origin_winner_comparison"] = project_origin_winner_comparison(
            records[round_id], task_sources
        )
        details[round_id] = detail
        summary = {key: value for key, value in detail.items() if key != "tasks"}
        comparison = summary.get("origin_winner_comparison")
        if isinstance(comparison, dict):
            summary["origin_winner_comparison"] = {
                key: value for key, value in comparison.items() if key != "tasks"
            }
        summaries.append(summary)
    return {"updated_at": time.time(), "rounds": summaries, "details": details}


def get_round_eval_bundle(force: bool = False) -> dict[str, object]:
    with _round_eval_lock:
        cached = _round_eval_state["data"]
        if (
            not force
            and isinstance(cached, dict)
            and time.time() - float(_round_eval_state["at"]) < ROUND_EVAL_CACHE_SECONDS
        ):
            return cached
        bundle = _build_round_eval_bundle()
        _round_eval_state["at"] = time.time()
        _round_eval_state["data"] = bundle
        return bundle


def _owner_analysis_worker(job_id: str) -> None:
    try:
        snapshot = get_snapshot(force=True)
        neurons = snapshot.get("neurons")
        mining = fetch_json(MINING_URL)
        sources = snapshot.get("sources")
        if (
            not isinstance(neurons, list)
            or not isinstance(mining, dict)
            or not isinstance(sources, dict)
        ):
            raise ValueError(
                "The live metagraph or AFFiNE v2 mining feed is unavailable."
            )
        metagraph_source = sources.get("metagraph")
        mining_source = sources.get("mining")
        if not isinstance(metagraph_source, dict) or not metagraph_source.get("ok"):
            error = (
                metagraph_source.get("error", "unknown error")
                if isinstance(metagraph_source, dict)
                else "unknown error"
            )
            raise ValueError(f"Metagraph unavailable: {error}")
        if not isinstance(mining_source, dict) or not mining_source.get("ok"):
            error = (
                mining_source.get("error", "unknown error")
                if isinstance(mining_source, dict)
                else "unknown error"
            )
            raise ValueError(f"AFFiNE v2 mining feed unavailable: {error}")
        coldkeys = sorted(
            {
                row["coldkey"]
                for row in neurons
                if isinstance(row, dict) and isinstance(row.get("coldkey"), str)
            }
        )
        if not coldkeys:
            raise ValueError("The live metagraph contains no coldkeys to analyze.")
        coldkey_set = set(coldkeys)
        hotkey_to_coldkey = {
            row["hotkey"]: row["coldkey"]
            for row in neurons
            if isinstance(row, dict)
            and isinstance(row.get("hotkey"), str)
            and isinstance(row.get("coldkey"), str)
        }

        history_value = mining.get("history")
        history = (
            [row for row in history_value if isinstance(row, dict)]
            if isinstance(history_value, list)
            else []
        )
        current_round = (
            mining.get("round") if isinstance(mining.get("round"), dict) else {}
        )
        current_id_match = re.fullmatch(
            r"r(\d+)", str(current_round.get("round_id") or "")
        )
        history_numbers = [
            int(match.group(1))
            for row in history
            if (match := re.fullmatch(r"r(\d+)", str(row.get("round_id") or "")))
        ]
        if current_id_match:
            latest_completed_round = max(0, int(current_id_match.group(1)) - 1)
        else:
            latest_completed_round = max(history_numbers, default=0)
        rounds_by_number = {
            int(match.group(1)): row
            for row in history
            if (match := re.fullmatch(r"r(\d+)", str(row.get("round_id") or "")))
        }
        missing_round_numbers = [
            number
            for number in range(1, latest_completed_round + 1)
            if number not in rounds_by_number
        ]

        progress = 0
        total = len(coldkeys) + len(missing_round_numbers)
        unavailable_round_records = 0
        _set_owner_analysis(
            job_id,
            total=total,
            message=f"Checking transfer history for {len(coldkeys)} current coldkeys…",
        )
        parent = {coldkey: coldkey for coldkey in coldkeys}
        direct_edges: dict[tuple[str, str], dict[str, object]] = {}

        def find(coldkey: str) -> str:
            while parent[coldkey] != coldkey:
                parent[coldkey] = parent[parent[coldkey]]
                coldkey = parent[coldkey]
            return coldkey

        def union(left: str, right: str) -> None:
            left_root, right_root = find(left), find(right)
            if left_root != right_root:
                parent[max(left_root, right_root)] = min(left_root, right_root)

        def inspect_coldkey(
            coldkey: str, ordinal: int
        ) -> list[tuple[str, str, int, str | None]]:
            def report_page(
                page_number: int, page_total: int, transfer_count: int
            ) -> None:
                _set_owner_analysis(
                    job_id,
                    message=(
                        f"Coldkey {ordinal}/{len(coldkeys)} · page {page_number}/{page_total} · "
                        f"{transfer_count:,} transfers scanned"
                    ),
                )

            summaries = _coldkey_transfer_edges(coldkey, report_page)
            # The coldkey endpoint includes inbound and outbound rows for both
            # accounts, so count each pair once from its lexicographically first coldkey.
            return [
                (
                    coldkey,
                    recipient,
                    int(summary["count"]),
                    summary["latest"] if isinstance(summary["latest"], str) else None,
                )
                for recipient, summary in summaries.items()
                if recipient in coldkey_set and coldkey < recipient
            ]

        with ThreadPoolExecutor(max_workers=4) as pool:
            futures = {
                pool.submit(inspect_coldkey, coldkey, ordinal): coldkey
                for ordinal, coldkey in enumerate(coldkeys, start=1)
            }
            for future in as_completed(futures):
                for left, right, transfer_count, timestamp in future.result():
                    pair = tuple(sorted((left, right)))
                    evidence = direct_edges.setdefault(
                        pair, {"count": 0, "latest": None}
                    )
                    evidence["count"] = int(evidence["count"]) + transfer_count
                    if timestamp and (
                        not isinstance(evidence["latest"], str)
                        or timestamp > evidence["latest"]
                    ):
                        evidence["latest"] = timestamp
                progress += 1
                _set_owner_analysis(
                    job_id,
                    progress=progress,
                    message=f"Checked transfer history for {progress}/{len(coldkeys)} current coldkeys…",
                )

        for left, right in direct_edges:
            union(left, right)

        for number in missing_round_numbers:
            try:
                record = _round_record(number)
            except urllib.error.HTTPError as error:
                if error.code != 404:
                    raise
                unavailable_round_records += 1
            else:
                rounds_by_number[number] = record
            progress += 1
            _set_owner_analysis(
                job_id,
                progress=progress,
                message=f"Loaded v2 round archive {progress - len(coldkeys)}/{len(missing_round_numbers)}…",
            )

        component_coldkeys: dict[str, list[str]] = {}
        for coldkey in coldkeys:
            component_coldkeys.setdefault(find(coldkey), []).append(coldkey)
        edge_counts_by_component: dict[str, int] = {}
        edges_by_component: dict[str, list[dict[str, object]]] = {}
        for (left, right), evidence in direct_edges.items():
            root = find(left)
            edge_counts_by_component[root] = edge_counts_by_component.get(
                root, 0
            ) + int(evidence["count"])
            edges_by_component.setdefault(root, []).append(
                {
                    "coldkey_a": left,
                    "coldkey_b": right,
                    "transfers": evidence["count"],
                    "latest": evidence["latest"],
                }
            )

        group_data: dict[str, dict[str, object]] = {}
        emission_by_coldkey: dict[str, float] = {}
        for neuron in neurons:
            if not isinstance(neuron, dict):
                continue
            coldkey = neuron.get("coldkey")
            if not isinstance(coldkey, str):
                continue
            emission = finite_number(neuron.get("emission"))
            if emission is not None:
                emission_by_coldkey[coldkey] = (
                    emission_by_coldkey.get(coldkey, 0.0) + emission
                )

        round_rows = []
        unmapped_entries = 0
        for round_number, record in sorted(rounds_by_number.items()):
            round_id = record.get("round_id")
            outcome = record.get("outcome")
            entries = (
                record.get("entries") if isinstance(record.get("entries"), list) else []
            )
            winner = next(
                (
                    entry
                    for entry in entries
                    if isinstance(entry, dict)
                    and entry.get("status") == "winner"
                    and outcome == "applied"
                ),
                None,
            )
            round_rows.append(
                {
                    "round_id": round_id or f"r{round_number:06d}",
                    "outcome": outcome,
                    "opened_at": record.get("opened_at"),
                    "closed_at": record.get("closed_at"),
                    "seats": record.get("seats", len(entries)),
                    "entry_count": len(entries),
                    "winner_uid": (
                        winner.get("uid") if winner else record.get("winner_uid")
                    ),
                    "winner_hotkey": winner.get("hotkey") if winner else None,
                    "active": False,
                }
            )
            for entry in entries:
                if not isinstance(entry, dict):
                    continue
                coldkey = hotkey_to_coldkey.get(entry.get("hotkey"))
                if coldkey is None:
                    unmapped_entries += 1
                    continue
                root = find(coldkey)
                stats = group_data.setdefault(
                    root,
                    {
                        "attempts": 0,
                        "wins": 0,
                        "round_ids": set(),
                        "latest_round": None,
                        "uid_score_history": [],
                    },
                )
                stats["attempts"] += 1
                stats["round_ids"].add(round_id)
                uid = entry.get("uid")
                z_score = finite_number(entry.get("z"))
                score_delta = finite_number(entry.get("delta"))
                if type(uid) is int and (
                    z_score is not None or score_delta is not None
                ):
                    stats["uid_score_history"].append(
                        {
                            "uid": uid,
                            "round_id": round_id,
                            "z": z_score,
                            "score_delta_pp": (
                                score_delta * 100 if score_delta is not None else None
                            ),
                            "se": finite_number(entry.get("se")),
                            "status": entry.get("status"),
                            "outcome": outcome,
                        }
                    )
                if entry.get("status") == "winner" and outcome == "applied":
                    stats["wins"] += 1
                if isinstance(round_id, str) and (
                    not isinstance(stats["latest_round"], str)
                    or round_id > stats["latest_round"]
                ):
                    stats["latest_round"] = round_id

        active_entries = (
            current_round.get("entries")
            if isinstance(current_round.get("entries"), list)
            else []
        )
        for entry in active_entries:
            if not isinstance(entry, dict):
                continue
            coldkey = hotkey_to_coldkey.get(entry.get("hotkey"))
            if coldkey is None:
                continue
            root = find(coldkey)
            stats = group_data.setdefault(
                root,
                {
                    "attempts": 0,
                    "wins": 0,
                    "round_ids": set(),
                    "latest_round": None,
                    "uid_score_history": [],
                },
            )
            stats["active_entries"] = stats.get("active_entries", 0) + 1

        queue_data = (
            snapshot.get("queue") if isinstance(snapshot.get("queue"), dict) else {}
        )
        queue_seats = (
            queue_data.get("waiting")
            if isinstance(queue_data.get("waiting"), list)
            else []
        )
        turns_by_component: dict[str, dict[str, list[dict[str, object]]]] = {}
        for seat in queue_seats:
            if not isinstance(seat, dict):
                continue
            coldkey = hotkey_to_coldkey.get(seat.get("hotkey"))
            uid = seat.get("uid")
            if coldkey is None or type(uid) is not int:
                continue
            flags = seat.get("flags")
            flags = flags if isinstance(flags, list) else []
            category = seat.get("zone")
            if category not in ("back", "front", "normal"):
                if seat.get("front") is True or "front" in flags:
                    category = "front"
                elif seat.get("demoted") is True or "demoted" in flags:
                    category = "back"
                else:
                    category = "normal"
            turns = turns_by_component.setdefault(
                find(coldkey), {"back": [], "front": [], "normal": []}
            )
            turns[category].append(
                {"uid": uid, "held": seat.get("held") is True or "held" in flags}
            )

        groups = []
        for root, members in component_coldkeys.items():
            stats = group_data.get(root, {})
            sorted_members = sorted(members)
            remaining_turns = turns_by_component.get(
                root, {"back": [], "front": [], "normal": []}
            )
            groups.append(
                {
                    "coldkeys": sorted_members,
                    "coldkey_count": len(sorted_members),
                    "emission": sum(
                        emission_by_coldkey.get(key, 0.0) for key in members
                    ),
                    "transfer_count": edge_counts_by_component.get(root, 0),
                    "edges": sorted(
                        edges_by_component.get(root, []),
                        key=lambda edge: (
                            -edge["transfers"],
                            edge["coldkey_a"],
                            edge["coldkey_b"],
                        ),
                    ),
                    "attempts": stats.get("attempts", 0),
                    "rounds_entered": len(stats.get("round_ids", set())),
                    "wins": stats.get("wins", 0),
                    "active_entries": stats.get("active_entries", 0),
                    "latest_round": stats.get("latest_round"),
                    "uid_score_history": sorted(
                        stats.get("uid_score_history", []),
                        key=lambda row: (
                            str(row.get("round_id") or ""),
                            row.get("uid", -1),
                        ),
                        reverse=True,
                    ),
                    "remaining_turn_uids": remaining_turns,
                }
            )
        groups.sort(
            key=lambda group: (
                -group["wins"],
                -group["attempts"],
                -group["transfer_count"],
                group["coldkeys"][0],
            )
        )
        round_rows.sort(key=lambda row: row["round_id"], reverse=True)
        observed_at = time.time()
        return_data = {
            "updated_at": observed_at,
            "coldkeys_checked": len(coldkeys),
            "transfer_edges": len(direct_edges),
            "linked_groups": sum(group["coldkey_count"] > 1 for group in groups),
            "single_coldkey_groups": sum(
                group["coldkey_count"] == 1 for group in groups
            ),
            "transfer_records_between_current_coldkeys": sum(
                int(edge["count"]) for edge in direct_edges.values()
            ),
            "round_count": len(round_rows),
            "rounds": round_rows,
            "current_round": current_round.get("round_id") if current_round else None,
            "active_entries": len(active_entries),
            "queue_coverage": {
                "shown": len(queue_seats),
                "total": queue_data.get("length"),
                "full_list": queue_data.get("full_list") is True,
            },
            "unmapped_historical_entries": unmapped_entries,
            "groups": groups,
            "heuristic": "Connected components of current coldkeys joined by at least one successful TAO transfer in Taomarketcap history. This is a transfer-link heuristic, not verified legal ownership.",
            "coverage": (
                "Available completed v2 round records through the latest completed round; "
                f"{unavailable_round_records} unavailable archive records (HTTP 404) were skipped. "
                "The active round is reported separately and is not counted as an attempt."
            ),
        }
        with _owner_analysis_lock:
            if _owner_analysis_state["job_id"] == job_id:
                _owner_analysis_cache["at"] = observed_at
                _owner_analysis_cache["data"] = return_data
        _set_owner_analysis(
            job_id,
            status="complete",
            progress=total,
            total=total,
            message=f"Analyzed {len(coldkeys)} coldkeys and {len(round_rows)} completed v2 rounds.",
            data=return_data,
        )
    except Exception as error:
        _set_owner_analysis(
            job_id,
            status="error",
            message="Owner analysis failed; no partial grouping was returned.",
            error=f"{type(error).__name__}: {error}",
        )


def start_owner_analysis(force: bool = False) -> dict[str, object]:
    with _owner_analysis_lock:
        if _owner_analysis_state["status"] == "running":
            return dict(_owner_analysis_state)
        cached_data = _owner_analysis_cache.get("data")
        if (
            not force
            and isinstance(cached_data, dict)
            and time.time() - float(_owner_analysis_cache["at"])
            < OWNER_ANALYSIS_CACHE_SECONDS
        ):
            _owner_analysis_state.update(
                status="complete",
                progress=1,
                total=1,
                message="Showing the cached analysis. Use Analyze transfers again to refresh it.",
                data=cached_data,
                error=None,
                updated_at=time.time(),
            )
            return dict(_owner_analysis_state)
        job_id = uuid.uuid4().hex
        _owner_analysis_state.update(
            job_id=job_id,
            status="running",
            progress=0,
            total=0,
            message="Preparing current metagraph and v2 history…",
            data=None,
            error=None,
            updated_at=time.time(),
        )
    threading.Thread(target=_owner_analysis_worker, args=(job_id,), daemon=True).start()
    with _owner_analysis_lock:
        return dict(_owner_analysis_state)


def owner_analysis_status(job_id: str | None = None) -> dict[str, object]:
    with _owner_analysis_lock:
        if job_id is not None and _owner_analysis_state.get("job_id") != job_id:
            return {
                "status": "missing",
                "error": "Analysis job was replaced or is no longer available.",
            }
        return dict(_owner_analysis_state)


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="color-scheme" content="dark"><title>Affine · SN120 dashboard</title>
<style>
:root{color-scheme:dark;--bg:#08090a;--panel:#0d0f11;--panel2:#111416;--line:#202427;--muted:#7d858a;--text:#e5e8e9;--soft:#aab1b5;--green:#94c8a4;--red:#d48b87;--amber:#cdbb83;--mono:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;font:12px/1.45 Inter,ui-sans-serif,system-ui,-apple-system,"Segoe UI",sans-serif}
*{box-sizing:border-box}body{margin:0;background:var(--bg);color:var(--text);letter-spacing:.005em}button,input{font:inherit;color:inherit}button{background:#121516;border:1px solid var(--line);border-radius:4px;padding:6px 9px;cursor:pointer}button:hover{border-color:#596166}button:disabled{opacity:.45;cursor:default}a{color:inherit;text-decoration:none}.shell{max-width:1480px;margin:auto;padding:0 24px}header{height:58px;border-bottom:1px solid var(--line);display:flex;align-items:center;justify-content:space-between}.brand{font-weight:620;letter-spacing:.11em;font-size:12px}.brand span{color:var(--muted);font-weight:400;letter-spacing:0;margin-left:10px}.header-right{display:flex;align-items:center;gap:14px;color:var(--muted);font-size:11px}.led{display:inline-block;width:6px;height:6px;border-radius:50%;background:#7cb58a;margin-right:6px}.led.off{background:#805f5b}.mono,.addr,.num,.uid{font-family:var(--mono);font-variant-numeric:tabular-nums}.intro{display:flex;justify-content:space-between;align-items:end;padding:23px 0 16px}.intro h1{font-size:16px;line-height:1.2;font-weight:550;margin:0 0 5px}.intro p{font-size:11px;color:var(--muted);margin:0}.actions{display:flex;gap:8px;align-items:center}.stats{display:grid;grid-template-columns:repeat(5,minmax(0,1fr));border:1px solid var(--line);background:var(--line);gap:1px;margin-bottom:16px}.stat{background:var(--panel);padding:11px 13px;min-height:65px}.stat label{font-size:10px;color:var(--muted);display:block;margin-bottom:5px}.stat strong{font:500 17px/1.2 var(--mono);letter-spacing:-.04em}.stat small{color:var(--muted);margin-left:7px;font:10px var(--mono)}.toolbar{display:flex;gap:8px;align-items:center;margin-bottom:9px}.search{flex:1;min-width:120px}.search input,.transfer-form input{width:100%;height:31px;background:var(--panel);border:1px solid var(--line);border-radius:4px;padding:0 10px;outline:none}.search input:focus,.transfer-form input:focus{border-color:#596166}.tabs{display:flex;gap:3px;background:var(--panel);padding:3px;border:1px solid var(--line);border-radius:5px}.tabs button{border:0;background:transparent;color:var(--muted);padding:5px 9px}.tabs button.active{background:#24292c;color:var(--text)}.table-wrap{overflow:auto;border:1px solid var(--line);background:var(--panel)}table{width:100%;border-collapse:collapse;white-space:nowrap}th{position:sticky;top:0;background:#0f1113;color:var(--muted);font-size:10px;font-weight:500;text-align:left;padding:8px 10px;border-bottom:1px solid var(--line)}td{padding:7px 10px;border-bottom:1px solid #191d20;vertical-align:middle}tbody tr:last-child td{border-bottom:0}tbody tr:hover{background:#121618}.right{text-align:right}.addr{font-size:10px;color:#c6cbcd}.muted{color:var(--muted)}.num{font-size:11px}.uid{color:#c0c6c9}.badge{display:inline-block;padding:2px 6px;border:1px solid #29302e;border-radius:3px;color:var(--green);font:10px var(--mono);text-transform:uppercase}.badge.red{border-color:#382a29;color:var(--red)}.badge.queued{border-color:#34312a;color:var(--amber)}.badge.neutral{border-color:var(--line);color:var(--muted)}.member{color:#d8dddf;font-size:10px}.section{margin-top:22px}.section-head{display:flex;align-items:baseline;justify-content:space-between;margin-bottom:8px}.section h2{font-size:12px;font-weight:550;margin:0}.section-head p{font-size:10px;color:var(--muted);margin:0}.section-content{border:1px solid var(--line);background:var(--panel)}.split{display:grid;grid-template-columns:minmax(0,1.3fr) minmax(270px,.7fr);gap:14px}.tiny{font-size:10px;color:var(--muted)}.transfer-form{display:flex;gap:7px;padding:11px;border-bottom:1px solid var(--line)}.transfer-form input{flex:1;min-width:0}.notice{font-size:10px;color:var(--muted);padding:10px 11px}.detail{padding:10px 12px;border-top:1px solid var(--line);background:#101315;color:var(--soft);font-size:11px;white-space:normal}.detail-row{cursor:pointer}.filters{display:flex;gap:10px;align-items:center}.filters select{background:var(--panel);border:1px solid var(--line);border-radius:4px;padding:5px 7px;color:var(--soft)}.source-status{display:flex;gap:12px;flex-wrap:wrap;margin:9px 0;color:var(--muted);font:10px var(--mono)}.source-status .bad{color:var(--red)}.footnote{color:var(--muted);font-size:10px;padding:9px 0 24px}.empty{padding:22px;text-align:center;color:var(--muted);font-size:11px}.hidden{display:none!important}.refreshing{opacity:.6}.mining-kit{display:flex;align-items:center;gap:12px;border:1px solid var(--line);background:var(--panel);padding:9px 11px;margin:0 0 10px;border-radius:4px}.mining-kit .mining-indicator{width:7px;height:7px;flex:none;border-radius:50%;background:var(--muted)}.mining-kit.open{border-color:#293b30}.mining-kit.open .mining-indicator{background:var(--green)}.mining-kit.paused .mining-indicator{background:var(--amber)}.mining-kit.blocked{border-color:#49302e}.mining-kit.blocked .mining-indicator{background:var(--red)}.mining-copy{min-width:0;flex:1}.mining-title{font-size:11px;font-weight:550}.mining-detail{font-size:10px;color:var(--muted)}.mining-tag{font:10px var(--mono);color:var(--muted);white-space:nowrap}.mining-kit.open .mining-tag{color:var(--green)}.mining-kit.blocked .mining-tag{color:var(--red)}
@media(max-width:850px){.shell{padding:0 14px}.stats{grid-template-columns:repeat(3,minmax(0,1fr))}.split{grid-template-columns:1fr}.intro{align-items:flex-start;gap:12px}.header-right{gap:8px}}@media(max-width:560px){.shell{padding:0 10px}header{height:50px}.intro{padding-top:17px}.stats{grid-template-columns:repeat(2,minmax(0,1fr))}.stat{padding:9px 10px}.stat strong{font-size:15px}.toolbar{flex-wrap:wrap}.search{flex-basis:100%}.tabs{order:2}.actions{font-size:10px}.header-right span:last-child{display:none}td,th{padding-left:8px;padding-right:8px}.addr{font-size:9px}}
.table-wrap{max-height:62vh;scrollbar-color:#485054 #111416;scrollbar-width:thin}.table-wrap::-webkit-scrollbar{width:9px;height:9px}.table-wrap::-webkit-scrollbar-thumb{background:#394044;border:2px solid #111416;border-radius:8px}.table-wrap::-webkit-scrollbar-track{background:#111416}.analysis-head{display:flex;align-items:center;gap:10px;padding:11px;border-bottom:1px solid var(--line)}.analysis-head button{white-space:nowrap}.analysis-status{font-size:10px;color:var(--muted);min-width:0;flex:1}.analysis-warning{padding:10px 11px;color:var(--amber);font-size:10px;border-bottom:1px solid var(--line)}.group-detail{white-space:normal;max-width:680px;line-height:1.9}.group-detail .addr{display:inline-block;margin-right:10px}.error-text{color:var(--red)}.meter{height:2px;background:#252a2d;margin-top:6px;overflow:hidden}.meter span{display:block;height:100%;background:#91b99b;width:0;transition:width .2s}.pill-list{display:flex;gap:5px;flex-wrap:wrap}
.owner-coldkeys{display:flex;flex-wrap:wrap;gap:4px 8px;max-width:420px;white-space:normal}.owner-label{display:block;margin-bottom:4px}.turn-modal{width:min(720px,calc(100vw - 24px));max-height:82vh;padding:0;border:1px solid var(--line);border-radius:6px;background:var(--panel);color:var(--text)}.turn-modal::backdrop{background:#000b;backdrop-filter:blur(2px)}.turn-modal-head{display:flex;align-items:start;justify-content:space-between;gap:16px;padding:13px;border-bottom:1px solid var(--line)}.turn-modal-head h2{margin:0;font-size:13px;font-weight:550}.turn-modal-body{max-height:65vh;overflow:auto;padding:12px;scrollbar-color:#485054 #111416;scrollbar-width:thin}.turn-uid-groups{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px}.turn-uid-group{min-width:0;padding:10px;border:1px solid var(--line);border-radius:4px}.turn-uid-group h3{margin:0 0 8px;font-size:11px;font-weight:550;text-transform:capitalize}.turn-uid-list{display:flex;gap:5px;flex-wrap:wrap}.turn-uid-chip{padding:3px 6px;border:1px solid var(--line);border-radius:3px;font:10px var(--mono);color:var(--soft)}.turn-uid-chip.held{color:var(--amber)}.score-history-table{min-width:500px}.score-history-table td.num{font-family:var(--mono);font-variant-numeric:tabular-nums;text-align:right}.score-history-table td:first-child{font-family:var(--mono)}@media(max-width:560px){.turn-uid-groups{grid-template-columns:1fr}}
.slots-heading-link{color:var(--soft);font-size:10px}.slots-heading-link:hover{text-decoration:underline}
.slots-overview{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:1px;margin:12px 0;background:var(--line);border:1px solid var(--line)}
.slots-overview>div{min-width:0;background:var(--panel);padding:10px 12px}.slots-overview label{display:block;margin-bottom:5px;color:var(--muted);font-size:10px}
.slots-overview strong{display:block;overflow-wrap:anywhere;font:12px var(--mono);font-weight:500}
.slots-note{margin:0 0 9px;color:var(--muted);font-size:10px}
.slots-table{max-height:46vh}.slots-table table{min-width:1050px}.slots-queue table{min-width:900px}
.reconfirmation-table{max-height:46vh}.reconfirmation-table table{min-width:1120px}
.badge.reconfirm-paid{border-color:#293b30;color:var(--green)}.badge.reconfirm-unpaid{border-color:#34312a;color:var(--amber)}
.round-eval-controls{display:flex;gap:8px;align-items:center;flex-wrap:wrap;margin:8px 0}
.round-eval-controls label{display:flex;align-items:center;gap:6px;color:var(--muted);font-size:10px}
.round-eval-controls select,.round-eval-controls input{height:30px;background:var(--panel);border:1px solid var(--line);border-radius:4px;padding:0 8px;color:var(--soft)}
.round-eval-controls input{min-width:220px}
.round-eval-counts{display:flex;gap:5px;flex-wrap:wrap;margin:8px 0}
.round-eval-table{max-height:52vh}.round-eval-table table{min-width:1050px}
.round-eval-prompt{white-space:normal;min-width:340px;max-width:760px;overflow-wrap:anywhere}
.round-eval-source{white-space:normal;min-width:180px;max-width:300px;overflow-wrap:anywhere}
.round-eval-pager{display:flex;align-items:center;justify-content:flex-end;gap:8px;margin:7px 0;color:var(--muted);font-size:10px}
.round-compare-table{max-height:42vh}.round-compare-table table{min-width:900px}
.round-compare-summary{margin:8px 0;color:var(--muted);font-size:11px}
.round-compare-overview{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:7px;margin:10px 0}
.round-compare-card{border:1px solid var(--line);background:var(--panel);padding:10px 12px;border-radius:4px}
.round-compare-card label{display:block;color:var(--muted);font-size:10px;margin-bottom:6px}
.round-compare-card strong{display:block;font:500 19px/1.1 var(--mono);letter-spacing:-.03em}
.round-compare-card small{display:block;color:var(--muted);font-size:10px;margin-top:5px}
.round-compare-card.improved strong,.round-compare-count.improved{color:var(--green)}
.round-compare-card.regressed strong,.round-compare-count.regressed{color:var(--red)}
.round-compare-card.unchanged strong{color:var(--soft)}
.round-compare-card.delta-positive strong{color:var(--green)}
.round-compare-card.delta-negative strong{color:var(--red)}
.round-compare-breakdown{max-height:38vh;margin:8px 0 14px}
.round-compare-breakdown table{min-width:960px}
.round-king-batch-table{max-height:35vh;margin:8px 0 14px}
.round-king-batch-table table{min-width:650px}
.round-compare-bar{display:flex;width:150px;height:8px;overflow:hidden;border-radius:5px;background:#282d30}
.round-compare-bar span{height:100%;min-width:0}
.round-compare-bar .improved{background:#75b58b}
.round-compare-bar .regressed{background:#c87670}
.round-compare-bar .unchanged{background:#697378}
.round-compare-count{font:11px var(--mono);font-variant-numeric:tabular-nums}
@media(max-width:700px){.round-compare-overview{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media(max-width:700px){.slots-overview{grid-template-columns:repeat(2,minmax(0,1fr))}.slots-table{max-height:40vh}}
</style>
</head>
<body><div class="shell">
<header><div class="brand">AFFINE <span>NETWORK / 120 · V2</span></div><div class="header-right"><a class="slots-heading-link" href="https://affine.io/slots">Slots ↗</a><span><i class="led" id="live-led"></i><span id="live-state">connecting</span></span><span id="block-label">FINNEY · —</span></div></header>
<main>
<div class="intro"><div><h1>Subnet monitor</h1><p>Current UIDs, transfer-linked coldkeys and AFFiNE v2 rounds</p></div><div class="actions"><span id="updated" class="tiny">—</span><button id="refresh">Refresh</button></div></div>
<div class="stats">
<div class="stat"><label>Registered UIDs</label><strong id="s-registered">—</strong></div>
<div class="stat"><label>Current coldkeys</label><strong id="s-coldkeys">—</strong></div>
<div class="stat"><label>Current v2 round</label><strong id="s-round">—</strong></div>
<div class="stat"><label>Recent v2 history</label><strong id="s-history">—</strong><small>feed window</small></div>
<div class="stat"><label>Network phase</label><strong id="s-phase">—</strong></div>
</div>
<div id="queue-preview" class="notice"></div>
<section id="mining-kit" class="mining-kit" aria-live="polite" aria-atomic="true">
 <i class="mining-indicator" aria-hidden="true"></i>
 <div class="mining-copy"><div id="mining-title" class="mining-title">Checking AFFiNE v2 status…</div><div id="mining-detail" class="mining-detail">AFFiNE mining.json · checking every 10 seconds</div></div>
 <span id="mining-tag" class="mining-tag">CHECKING</span>
</section>
<div class="toolbar">
 <label class="search"><input id="search" type="search" placeholder="Filter UID, hotkey, coldkey, round…" autocomplete="off"></label>
 <nav class="tabs" aria-label="Dashboard pages"><button class="active" data-tab="neurons" aria-pressed="true">UIDs</button><button data-tab="groups" aria-pressed="false">Owner groups</button><button data-tab="rounds" aria-pressed="false">V2 rounds</button><button data-tab="round-evals" aria-pressed="false">Round evals</button><button data-tab="slots" aria-pressed="false">Slots</button></nav>
 <div class="filters"><select id="role"><option value="all">All roles</option><option value="miner">Miners</option><option value="validator">Validators</option></select></div>
</div>
<section id="slots-panel" class="section hidden">
 <div class="section-head"><h2>Slots · SN120 mechanism 1</h2><p><a class="slots-heading-link" href="https://affine.io/slots">Full Slots page ↗</a></p></div>
 <p class="slots-note">Slots receives 10% of SN120 emission. Active seats and the registration queue are live; coldkeys are public on-chain addresses and UIDs are resolved against the current metagraph.</p>
 <div class="slots-overview">
  <div><label>Cycle</label><strong id="slots-cycle">—</strong></div>
  <div><label>Current king</label><strong id="slots-king">—</strong></div>
  <div><label>Slots queue</label><strong id="slots-queue-count">—</strong></div>
  <div><label>V2 queue</label><strong id="v2-queue-count">—</strong></div>
 </div>
 <div id="slots-live-status" class="notice">Loading live Slots state…</div>
 <div class="table-wrap slots-table"><table><thead><tr><th>Slot</th><th>Current UID</th><th>Hotkey</th><th>Coldkey</th><th>Tenure</th><th>Score</th><th>Tasks</th><th>Batches</th><th>Status</th></tr></thead><tbody id="slots-active-body"></tbody></table><div id="slots-active-empty" class="empty hidden">Active Slots data is unavailable.</div></div>
 <div class="section-head" style="margin-top:14px"><h2>Slots registration queue</h2><p id="slots-queue-caption"></p></div>
 <div class="table-wrap slots-queue"><table><thead><tr><th>Position</th><th>Current UID</th><th>Hotkey</th><th>Coldkey</th><th>Requested</th></tr></thead><tbody id="slots-queue-body"></tbody></table><div id="slots-queue-empty" class="empty hidden">Slots registration queue is unavailable.</div></div>
 <div class="section-head" style="margin-top:14px"><h2>V2 waiting queue</h2><p id="v2-queue-caption"></p></div>
 <div class="table-wrap slots-queue"><table><thead><tr><th>Position</th><th>Current UID</th><th>Hotkey</th><th>Coldkey</th><th>Zone</th><th>Held</th></tr></thead><tbody id="v2-queue-body"></tbody></table><div id="v2-queue-empty" class="empty hidden">V2 waiting queue is unavailable.</div></div>
</section>
<section id="neurons-panel" class="table-wrap">
<table><thead><tr><th>UID</th><th>Hotkey</th><th>Coldkey</th><th class="right">Emission α*</th><th class="right">Incentive</th><th class="right">Dividends</th><th>Latest v2 entry</th></tr></thead><tbody id="neurons-body"></tbody></table><div id="neurons-empty" class="empty hidden">No matching UIDs.</div>
</section>
<section id="groups-panel" class="section hidden">
 <div class="section-head"><h2>Coldkey owners and transfer-linked groups</h2><p>Likely shared control · heuristic only</p></div>
 <div class="section-content">
  <div class="analysis-head"><button id="analyze">Analyze transfers</button><div class="analysis-status"><div id="analysis-message">Analyze all current coldkeys using public Taomarketcap transfer history.</div><div class="meter"><span id="analysis-meter"></span></div></div></div>
  <div id="analysis-warning" class="analysis-warning hidden"></div>
  <div class="table-wrap"><table><thead><tr><th>Owner coldkeys</th><th class="right">Transfers</th><th class="right">V2 attempts</th><th class="right">Rounds</th><th class="right">Wins</th><th class="right">Active</th><th class="right">Back*</th><th class="right">Front*</th><th class="right">Normal*</th><th>Remaining UIDs*</th><th>UID scores</th><th>Latest round</th></tr></thead><tbody id="groups-body"></tbody><tfoot><tr><td colspan="12" class="tiny">UID scores are completed-round entries mapped by currently registered hotkeys; only entries with a public z-score or score delta appear. Score Δ is candidate minus head pass rate, in percentage points.</td></tr></tfoot></table><div id="groups-empty" class="empty">Run the transfer analysis to find owners.</div></div>
 </div>
</section>
<section id="rounds-panel" class="section hidden">
 <div class="section-head"><h2>V2 round ledger</h2><p id="round-summary">Recent public feed history; full archive counts appear after analysis.</p></div>
 <div class="table-wrap"><table><thead><tr><th>Round</th><th>Phase / outcome</th><th class="right">Entries</th><th class="right">Seats</th><th>Winner UID</th><th>Opened</th><th>Closed</th></tr></thead><tbody id="rounds-body"></tbody></table><div id="rounds-empty" class="empty hidden">No v2 rounds are available.</div></div>
 <div class="section-head" style="margin-top:16px"><h2>Winner reconfirmation</h2><p id="reconfirmation-summary">Live scores from the mining.json history window.</p></div>
 <div class="slots-overview reconfirmation-overview">
  <div><label>Paid results</label><strong id="reconfirmation-paid">—</strong></div>
  <div><label>Unpaid / no decision</label><strong id="reconfirmation-unpaid">—</strong></div>
  <div><label>Awaiting score</label><strong id="reconfirmation-awaiting">—</strong></div>
  <div><label>History rounds</label><strong id="reconfirmation-round-count">—</strong></div>
 </div>
 <p class="slots-note">Δ is the fresh paired pass-rate difference in percentage points; SE is its standard error. No-decision outcomes show no score, not a zero. Paid kings older than the history window remain listed, but their reconfirmation score is not available here. This view refreshes with mining.json every 30 seconds.</p>
 <div class="table-wrap reconfirmation-table"><table><thead><tr><th>Scored round</th><th>Winner round</th><th>Winner UID</th><th class="right">Δ (pp)</th><th class="right">SE (pp)</th><th class="right">z (bar 1.00)</th><th>New / old pass rate</th><th class="right">Tasks</th><th>Payout</th></tr></thead><tbody id="reconfirmations-body"></tbody></table><div id="reconfirmations-empty" class="empty hidden">No reconfirmation results are available.</div></div>
</section>
<section id="round-evals-panel" class="section hidden">
 <div class="section-head"><h2>Round eval tasks</h2><p id="round-eval-summary">Published completed-round draws · 2,000 eval tasks per round</p></div>
 <div class="round-eval-controls">
  <label>Round <select id="round-eval-select"></select></label>
  <label>Category <select id="round-eval-category"><option value="all">All categories</option></select></label>
  <label>Find task or prompt <input id="round-eval-search" type="search" placeholder="Task ID or prompt…" autocomplete="off"></label>
  <button id="round-eval-refresh" type="button">Refresh eval data</button>
 </div>
 <div id="round-eval-status" class="notice">Eval task data has not been loaded.</div>
 <div id="round-eval-counts" class="round-eval-counts"></div>
 <div class="table-wrap round-eval-table"><table><thead><tr><th>Task ID</th><th>Category</th><th>Group</th><th>Source details</th><th>Prompt</th></tr></thead><tbody id="round-eval-body"></tbody></table><div id="round-eval-empty" class="empty hidden">No matching eval tasks.</div></div>
 <div class="round-eval-pager"><span id="round-eval-page">—</span><button id="round-eval-prev" type="button">Previous</button><button id="round-eval-next" type="button">Next</button></div>
 <div class="section-head" style="margin-top:18px"><h2>Origin (null M) vs winner outcomes</h2><p>Compares every non-anchor round eval task by task ID; P is pass, F is fail, C is capped, and E is an evaluator error.</p></div>
 <div id="round-compare-summary" class="round-compare-summary">Origin/winner comparison has not loaded.</div>
 <div id="round-compare-overview" class="round-compare-overview"></div>
 <div id="round-compare-counts" class="round-eval-counts"></div>
 <div class="table-wrap round-compare-breakdown"><table><thead><tr><th>Source category</th><th class="right">Task IDs</th><th class="right">Improved</th><th class="right">Regressed</th><th class="right">Unchanged</th><th class="right">Origin P rate</th><th class="right">Winner P rate</th><th class="right">Δ (pp)</th><th>Outcome distribution</th></tr></thead><tbody id="round-compare-breakdown-body"></tbody></table><div id="round-compare-breakdown-empty" class="empty hidden">No category breakdown available.</div></div>
 <div class="table-wrap round-compare-table"><table><thead><tr><th>Task ID</th><th>Category / source</th><th>Origin outcomes</th><th>Winner outcomes</th><th>Pass-rate change</th></tr></thead><tbody id="round-compare-body"></tbody></table><div id="round-compare-empty" class="empty hidden">No origin/winner eval outcomes are available for this round.</div></div>
 <div class="section-head" style="margin-top:20px"><h2>Winner's (king's) batch · task source breakdown</h2><p>Unique task IDs resolved by matching batch prompts to the source catalog.</p></div>
 <div id="round-king-batch-summary" class="round-compare-summary">Winner batch analysis has not loaded.</div>
 <div class="table-wrap round-king-batch-table"><table><thead><tr><th>Source category</th><th class="right">Unique task IDs</th><th class="right">Batch groups</th><th class="right">Rollouts</th><th class="right">Share of matched IDs</th></tr></thead><tbody id="round-king-batch-body"></tbody></table><div id="round-king-batch-empty" class="empty hidden">No winner batch category rows available.</div></div>
</section>
<div id="sources" class="source-status"></div>
<p class="footnote">Owner groups are connected components of successful transfers between current coldkeys; this is a heuristic, not verified identity. Historical v2 attempts count archived entries for currently registered hotkeys; only applied winners count as wins. Active entries are separate from completed attempts. Back/front/normal counts and the UID dialog use AFFiNE's full waiting queue from site-data.json when available; otherwise the dashboard marks the mining.json preview as partial. Back means demoted, front means explicitly moved forward, and normal is the remaining queue zone.</p>
<dialog id="turn-uids-modal" class="turn-modal">
 <div class="turn-modal-head"><div><h2 id="turn-uids-title">Remaining turn UIDs</h2><p id="turn-uids-caption" class="tiny"></p></div><form method="dialog"><button aria-label="Close dialog">Close</button></form></div>
 <div class="turn-modal-body"><div id="turn-uids-content" class="turn-uid-groups"></div></div>
</dialog>
<dialog id="score-history-modal" class="turn-modal">
 <div class="turn-modal-head"><div><h2 id="score-history-title">Consumed UID score history</h2><p id="score-history-caption" class="tiny"></p></div><form method="dialog"><button aria-label="Close score history">Close</button></form></div>
 <div class="turn-modal-body"><div class="table-wrap"><table class="score-history-table"><thead><tr><th>UID</th><th>Round</th><th class="right">z-score</th><th class="right">Score Δ (pp)</th><th class="right">SE</th><th>Status</th></tr></thead><tbody id="score-history-body"></tbody></table><div id="score-history-empty" class="empty hidden">No public scored entries for this owner.</div></div></div>
</dialog>
</main></div>
<script>
const $=id=>document.getElementById(id);
const pageRoutes={neurons:"uids",groups:"owner-groups",rounds:"v2-rounds","round-evals":"round-evals",slots:"slots"};
const routePages=Object.fromEntries(Object.entries(pageRoutes).map(([page,route])=>[route,page]));
const initialRoute=location.hash.slice(1);
let snapshot=null,tab=routePages[initialRoute]||"neurons",searchText="",role="all",analysis=null,analysisTimer=null;
let roundEvalIndex=null,roundEvalDetail=null,roundEvalLoading=false,roundEvalSearch="",roundEvalCategory="all",roundEvalPage=0;
const roundEvalPageSize=100;
const short=value=>value?value.slice(0,7)+"…"+value.slice(-5):"—";
const fmt=(value,digits=3)=>Number.isFinite(value)?value.toLocaleString("en-US",{maximumFractionDigits:digits}):"—";
const addr=value=>{const a=document.createElement("span");a.className="addr";a.textContent=short(value);a.title=value||"";return a};
function td(node,right=false){const cell=document.createElement("td");if(right)cell.className="right";if(node instanceof Node)cell.append(node);else cell.textContent=node??"—";return cell}
function badge(value){const el=document.createElement("span");el.className="badge neutral";el.textContent=value||"—";return el}
function matches(...values){return !searchText||values.some(v=>String(v??"").toLowerCase().includes(searchText))}
function renderNeurons(){
 const body=$("neurons-body");body.replaceChildren();let visible=0;
 for(const row of snapshot.neurons||[]){
  if(role==="validator"&&!row.validator||role==="miner"&&row.validator)continue;
  const v2=row.last_v2;
  if(!matches(row.uid,row.hotkey,row.coldkey,v2?.round_id,v2?.status))continue;
  const tr=document.createElement("tr");tr.append(td(String(row.uid)),td(addr(row.hotkey)),td(addr(row.coldkey)));
  tr.append(td(fmt(row.emission,6),true),td(fmt(row.incentive,5),true),td(fmt(row.dividends,5),true));
  const latest=v2?`${v2.round_id} · ${v2.status}`:"—";tr.append(td(latest));body.append(tr);visible++;
 }
 $("neurons-empty").classList.toggle("hidden",visible>0);
}
function renderGroups(){
 const body=$("groups-body");body.replaceChildren();const groups=analysis?.data?.groups||[];let visible=0;
 groups.forEach((group,index)=>{
  const keys=group.coldkeys||[];
  if(!matches(...keys,group.latest_round))return;
  const turns=group.remaining_turn_uids||{},back=turns.back||[],front=turns.front||[],normal=turns.normal||[];
  const tr=document.createElement("tr"),ownerCell=document.createElement("td"),ownerLabel=document.createElement("span");
  ownerLabel.className="badge "+(group.coldkey_count>1?"":"neutral");
  ownerLabel.textContent=group.coldkey_count>1?`${group.coldkey_count} linked coldkeys`:"single coldkey";
  ownerLabel.classList.add("owner-label");ownerCell.append(ownerLabel);
  const ownerList=document.createElement("div");ownerList.className="owner-coldkeys";
  for(const key of keys){const link=document.createElement("a");link.href=`https://taomarketcap.com/coldkey/${encodeURIComponent(key)}/transfers`;link.target="_blank";link.rel="noopener noreferrer";link.append(addr(key));ownerList.append(link)}
  ownerCell.append(ownerList);
  const uidButton=document.createElement("button"),uidCount=back.length+front.length+normal.length;
  uidButton.type="button";uidButton.dataset.groupIndex=String(index);uidButton.textContent=`View UIDs · ${uidCount}`;
  uidButton.disabled=uidCount===0;
  const scoreHistory=group.uid_score_history||[],scoredUids=new Set(scoreHistory.map(item=>item.uid));
  const scoreButton=document.createElement("button");scoreButton.type="button";scoreButton.dataset.scoreGroupIndex=String(index);scoreButton.textContent=`View scores · ${scoredUids.size} UIDs`;
  scoreButton.disabled=scoreHistory.length===0;
  tr.append(ownerCell,td(fmt(group.transfer_count,0),true),td(fmt(group.attempts,0),true),td(fmt(group.rounds_entered,0),true),td(fmt(group.wins,0),true),td(fmt(group.active_entries,0),true),td(fmt(back.length,0),true),td(fmt(front.length,0),true),td(fmt(normal.length,0),true),td(uidButton),td(scoreButton),td(group.latest_round||"—"));
  body.append(tr);visible++;
 });
 $("groups-empty").classList.toggle("hidden",visible>0);
 if(!analysis?.data?.groups?.length)$("groups-empty").textContent="No current coldkeys were found.";
}
function openTurnUids(groupIndex){
 const group=analysis?.data?.groups?.[groupIndex];if(!group)return;
 const coverage=analysis.data.queue_coverage||{},shown=coverage.shown??0,total=coverage.total??"unknown";
 $("turn-uids-title").textContent=`Remaining turn UIDs · ${group.coldkey_count===1?"single coldkey":"linked coldkeys"}`;
 const source=coverage.full_list?"full waiting queue":"partial queue preview";
 $("turn-uids-caption").textContent=`Showing this group's UIDs from AFFiNE's ${source} (${shown} of ${total} waiting seats). No hotkey list is shown.`;
 const content=$("turn-uids-content");content.replaceChildren();
 for(const category of ["back","front","normal"]){
  const section=document.createElement("section");section.className="turn-uid-group";
  const heading=document.createElement("h3");heading.textContent=`${category} · ${(group.remaining_turn_uids?.[category]||[]).length}`;section.append(heading);
  const list=document.createElement("div");list.className="turn-uid-list";
  for(const entry of group.remaining_turn_uids?.[category]||[]){
   const chip=document.createElement("span");chip.className="turn-uid-chip"+(entry.held?" held":"");
   chip.textContent=`UID ${entry.uid}${entry.held?" · held":""}`;list.append(chip);
  }
  if(!list.childElementCount){const empty=document.createElement("span");empty.className="tiny";empty.textContent=coverage.full_list?"None in full waiting queue":"None in available queue data";list.append(empty)}
  section.append(list);content.append(section);
 }
 $("turn-uids-modal").showModal();
}
function openScoreHistory(groupIndex){
 const group=analysis?.data?.groups?.[groupIndex];if(!group)return;
 const history=group.uid_score_history||[],body=$("score-history-body");
 $("score-history-title").textContent=`Consumed UID scores · ${group.coldkey_count===1?"single coldkey":"linked coldkeys"}`;
 $("score-history-caption").textContent=`${history.length} scored entries from ${new Set(history.map(item=>item.uid)).size} UIDs · current hotkeys · completed public round records`;
 body.replaceChildren();
 for(const item of history){
  const row=document.createElement("tr");
  row.append(td(String(item.uid)),td(item.round_id||"—"),td(fmt(item.z,3),true));
  const delta=Number.isFinite(item.score_delta_pp)?`${item.score_delta_pp>0?"+":""}${fmt(item.score_delta_pp,2)}`:"—";
  row.append(td(delta,true),td(fmt(item.se,4),true),td(item.status||"scored"));
  body.append(row);
 }
 $("score-history-empty").classList.toggle("hidden",history.length>0);
 $("score-history-modal").showModal();
}
function renderRounds(){
 const rows=analysis?.data?.rounds||snapshot?.rounds||[],body=$("rounds-body");body.replaceChildren();let visible=0;
 for(const round of rows){
  if(!matches(round.round_id,round.outcome,round.winner_uid))continue;
  const tr=document.createElement("tr"),phase=round.active?(round.phase||snapshot.phase||"ACTIVE"):round.outcome||"completed";
  tr.append(td(round.round_id||"—"),td(badge(phase)),td(fmt(round.entry_count,0),true),td(fmt(round.seats,0),true),td(round.winner_uid==null?"—":String(round.winner_uid)),td(round.opened_at||"—"),td(round.closed_at||"—"));body.append(tr);visible++;
 }
 $("rounds-empty").classList.toggle("hidden",visible>0);
 $("round-summary").textContent=analysis?.data?`${analysis.data.round_count} archived completed rounds · active ${analysis.data.current_round||"—"} shown separately`:`${snapshot.stats.v2_rounds} recent rounds from AFFiNE mining.json · history is a rolling feed window`;
}
function renderRoundEvalDetail(){
 const body=$("round-eval-body"),counts=$("round-eval-counts");body.replaceChildren();counts.replaceChildren();
 const detail=roundEvalDetail;
 if(!detail||detail.error){
  $("round-eval-status").textContent=detail?.error||"Select a completed round to view its eval tasks.";
  $("round-eval-empty").textContent=detail?.error||"No matching eval tasks.";
  $("round-eval-page").textContent="—";$("round-eval-prev").disabled=true;$("round-eval-next").disabled=true;
  $("round-eval-empty").classList.remove("hidden");renderOriginWinnerComparison(null);renderKingBatchCategories(null);return;
 }
 $("round-eval-status").textContent=`${detail.round_id} · ${fmt(detail.eval_count,0)} eval tasks · ${fmt(detail.anchor_count,0)} anchor tasks excluded from the eval list · ${fmt(detail.draw_task_count,0)} total drawn tasks`;
 for(const [label,values] of [["Groups",detail.source_counts||{}],["Categories",detail.category_counts||{}]]){
  const heading=document.createElement("span");heading.className="tiny";heading.textContent=label+":";counts.append(heading);
  for(const [name,count] of Object.entries(values)){
   const chip=badge(`${name} ${fmt(count,0)}`);counts.append(chip);
  }
 }
 const search=roundEvalSearch.toLowerCase(),category=roundEvalCategory;
 const rows=(detail.tasks||[]).filter(task=>
  (category==="all"||task.category===category)&&
  (!search||[task.task_id,task.category,task.source_group,task.source_detail,task.prompt].some(value=>String(value??"").toLowerCase().includes(search)))
 );
 const pageCount=Math.max(1,Math.ceil(rows.length/roundEvalPageSize));
 roundEvalPage=Math.min(roundEvalPage,pageCount-1);
 const pageRows=rows.slice(roundEvalPage*roundEvalPageSize,(roundEvalPage+1)*roundEvalPageSize);
 for(const task of pageRows){
  const row=document.createElement("tr"),idCell=td(task.task_id||"—");
  idCell.className="mono";row.append(idCell,td(task.category||"—"),td(task.source_group||"—"));
  const sourceCell=td(task.source_detail||"—");sourceCell.className="round-eval-source";sourceCell.title=task.license||"";
  const promptCell=td(task.prompt||"");promptCell.className="round-eval-prompt";
  row.append(sourceCell,promptCell);body.append(row);
 }
 $("round-eval-empty").classList.toggle("hidden",rows.length>0);
 $("round-eval-empty").textContent=rows.length?"":"No eval tasks match these filters.";
 $("round-eval-page").textContent=`${rows.length?roundEvalPage+1:0} / ${rows.length?pageCount:0} pages · ${fmt(rows.length,0)} tasks`;
 $("round-eval-prev").disabled=roundEvalPage<=0;
 $("round-eval-next").disabled=roundEvalPage>=pageCount-1;
 renderOriginWinnerComparison(detail.origin_winner_comparison);
 renderKingBatchCategories(detail.winner_batch_categories);
}
function renderOriginWinnerComparison(comparison){
 const body=$("round-compare-body"),counts=$("round-compare-counts"),overview=$("round-compare-overview");
 const breakdown=$("round-compare-breakdown-body");
 body.replaceChildren();counts.replaceChildren();overview.replaceChildren();breakdown.replaceChildren();
 const empty=$("round-compare-empty"),breakdownEmpty=$("round-compare-breakdown-empty"),summary=$("round-compare-summary");
 if(!comparison||comparison.status!=="available"){
  summary.textContent=comparison?.message||"Origin/winner comparison is unavailable.";
  empty.classList.remove("hidden");breakdownEmpty.classList.remove("hidden");return;
 }
 const transitions=comparison.transition_counts||{};
 summary.textContent=`All ${fmt(comparison.eval_count,0)} non-anchor eval task IDs compared · ${fmt(comparison.anchor_count,0)} anchors excluded · origin (null M) ${fmt(comparison.origin_samples_per_task,0)} samples/task vs winner ${fmt(comparison.winner_samples_per_task,0)}.`;
 const changeCards=[
  ["Improved task IDs",transitions.improved||0,"Winner pass rate higher","improved"],
  ["Regressed task IDs",transitions.regressed||0,"Winner pass rate lower","regressed"],
  ["Unchanged task IDs",transitions.unchanged||0,"Same pass rate","unchanged"],
  ["Overall pass-rate Δ",`${comparison.delta_pp>0?"+":""}${fmt(comparison.delta_pp,2)} pp`,`${fmt(comparison.origin_pass_rate*100,1)}% origin → ${fmt(comparison.winner_pass_rate*100,1)}% winner`,comparison.delta_pp>=0?"delta-positive":"delta-negative"],
 ];
 for(const [label,value,note,style] of changeCards){
  const card=document.createElement("div");card.className=`round-compare-card ${style}`;
  const heading=document.createElement("label");heading.textContent=label;
  const figure=document.createElement("strong");figure.textContent=typeof value==="number"?fmt(value,0):value;
  const caption=document.createElement("small");caption.textContent=note;
  card.append(heading,figure,caption);overview.append(card);
 }
 for(const [label,values] of [["Origin task results",comparison.origin_status_counts||{}],["Winner task results",comparison.winner_status_counts||{}],["Pass-rate changes",transitions]]){
  const heading=document.createElement("span");heading.className="tiny";heading.textContent=label+":";counts.append(heading);
  for(const [name,count] of Object.entries(values)){
   const chip=badge(`${name.replaceAll("_"," ")} ${fmt(count,0)}`);
   if(["improved","regressed","unchanged"].includes(name))chip.classList.add("round-compare-count",name);
   counts.append(chip);
  }
 }
 for(const category of comparison.source_breakdown||[]){
  const row=document.createElement("tr");
  row.append(td(category.source_group||"unknown"),td(fmt(category.task_count,0),true));
  for(const state of ["improved","regressed","unchanged"]){
   const cell=td(fmt(category[state]||0,0),true);cell.classList.add("round-compare-count",state);row.append(cell);
  }
  row.append(
   td(`${fmt(category.origin_pass_rate*100,1)}%`,true),
   td(`${fmt(category.winner_pass_rate*100,1)}%`,true),
   td(`${category.delta_pp>0?"+":""}${fmt(category.delta_pp,2)}`,true),
  );
  const distribution=document.createElement("td"),bar=document.createElement("div");
  bar.className="round-compare-bar";
  for(const state of ["improved","regressed","unchanged"]){
   const segment=document.createElement("span");
   segment.className=state;
   segment.style.width=`${category.task_count?category[state]/category.task_count*100:0}%`;
   segment.title=`${state}: ${fmt(category[state],0)} task IDs`;
   bar.append(segment);
  }
  distribution.append(bar);row.append(distribution);breakdown.append(row);
 }
 breakdownEmpty.classList.toggle("hidden",(comparison.source_breakdown||[]).length>0);
 for(const task of comparison.tasks||[]){
  const row=document.createElement("tr"),idCell=td(task.task_id||"—");idCell.className="mono";
  row.append(idCell,td(`${task.category||"—"} / ${task.source_group||"—"}`));
  const origin=`${String(task.origin_outcomes||"—").split("").join(" / ")} · ${task.origin_passes}/${task.origin_samples} P`;
  const winner=`${String(task.winner_outcomes||"—").split("").join(" / ")} · ${task.winner_passes}/${task.winner_samples} P`;
  row.append(td(origin),td(winner));
  const delta=task.winner_passes/task.winner_samples-task.origin_passes/task.origin_samples;
  const change=task.transition==="improved"?"Improved":task.transition==="regressed"?"Regressed":"Unchanged";
  row.append(td(`${change} · ${delta>0?"+":""}${fmt(delta*100,1)} pp`));body.append(row);
 }
 empty.classList.toggle("hidden",(comparison.tasks||[]).length>0);
}
function renderKingBatchCategories(analysis){
 const body=$("round-king-batch-body"),empty=$("round-king-batch-empty"),summary=$("round-king-batch-summary");
 body.replaceChildren();
 if(!analysis||analysis.status!=="available"){
  summary.textContent=analysis?.message||"Winner batch category analysis is unavailable.";
  empty.classList.remove("hidden");return;
 }
 summary.textContent=`${fmt(analysis.unique_task_count,0)} unique task IDs identified across ${fmt(analysis.batch_group_count,0)} batch groups · ${fmt(analysis.matched_group_count,0)} groups matched · ${fmt(analysis.unmatched_group_count,0)} unmatched · ${fmt(analysis.ambiguous_group_count,0)} ambiguous.`;
 for(const category of analysis.source_breakdown||[]){
  const row=document.createElement("tr"),share=analysis.unique_task_count?category.task_ids/analysis.unique_task_count*100:0;
  row.append(
   td(category.source_group||"unknown"),
   td(fmt(category.task_ids,0),true),
   td(fmt(category.batch_groups,0),true),
   td(fmt(category.rollouts,0),true),
   td(`${fmt(share,1)}%`,true),
  );
  body.append(row);
 }
 empty.classList.toggle("hidden",(analysis.source_breakdown||[]).length>0);
}
function renderRoundEvalIndex(){
 const select=$("round-eval-select"),categorySelect=$("round-eval-category");
 const rounds=roundEvalIndex?.rounds||[],previous=select.value;
 select.replaceChildren();
 for(const round of rounds){
  const option=document.createElement("option");option.value=round.round_id;
  const comparison=round.origin_winner_comparison;
  const compareLabel=comparison?.status==="available"?` · ${fmt(comparison.eval_count,0)} origin/winner`: "";
  option.textContent=round.error?`${round.round_id} · unavailable`:`${round.round_id} · ${fmt(round.eval_count,0)} eval · ${fmt(round.anchor_count,0)} anchors${compareLabel}`;
  select.append(option);
 }
 if(rounds.length){
  const selected=rounds.find(round=>round.round_id===previous)||rounds.find(round=>!round.error)||rounds[0];
  const available=rounds.find(round=>!round.error);
  select.value=selected.round_id;
  $("round-eval-summary").textContent=available
   ?`${rounds.length} recent completed rounds · each available round shows its ${fmt(available.eval_count,0)} non-anchor eval tasks`
   :`${rounds.length} recent completed rounds · none has a published eval draw`;
 }else{
  $("round-eval-summary").textContent="No published completed-round eval draws are available.";
 }
 const categories=[...new Set(rounds.flatMap(round=>Object.keys(round.category_counts||{})))].sort();
 const selectedCategory=roundEvalCategory;
 categorySelect.replaceChildren();
 const all=document.createElement("option");all.value="all";all.textContent="All categories";categorySelect.append(all);
 for(const category of categories){const option=document.createElement("option");option.value=category;option.textContent=category;categorySelect.append(option)}
 categorySelect.value=categories.includes(selectedCategory)?selectedCategory:"all";
 if(roundEvalIndex?.error)$("round-eval-status").textContent=roundEvalIndex.error;
}
async function loadRoundEvalDetail(roundId){
 if(!roundId)return;
 roundEvalDetail=null;roundEvalPage=0;
 const summary=(roundEvalIndex?.rounds||[]).find(round=>round.round_id===roundId);
 if(summary?.error){roundEvalDetail={error:summary.error};renderRoundEvalDetail();return}
 $("round-eval-status").textContent=`Loading ${roundId} eval prompts…`;
 try{
  const response=await fetch(`/api/round-evals?round_id=${encodeURIComponent(roundId)}`,{cache:"no-store"});
  const payload=await response.json();if(!response.ok)throw new Error(payload.error||`HTTP ${response.status}`);
  roundEvalDetail=payload;renderRoundEvalDetail();
 }catch(error){roundEvalDetail={error:error.message};renderRoundEvalDetail()}
}
async function loadRoundEvalIndex(force=false){
 if(roundEvalLoading)return;
 roundEvalLoading=true;$("round-eval-status").textContent="Loading completed-round eval summaries…";
 try{
  const response=await fetch("/api/round-evals"+(force?"?refresh=1":""),{cache:"no-store"});
  const payload=await response.json();if(!response.ok)throw new Error(payload.error||`HTTP ${response.status}`);
  roundEvalIndex=payload;renderRoundEvalIndex();
  await loadRoundEvalDetail($("round-eval-select").value);
 }catch(error){
  roundEvalIndex={rounds:[],error:`Round eval data unavailable: ${error.message}`};
  renderRoundEvalIndex();renderRoundEvalDetail();
 }finally{roundEvalLoading=false}
}
function renderReconfirmations(){
 const records=snapshot.reconfirmations||[],body=$("reconfirmations-body");body.replaceChildren();let visible=0;
 const count=statuses=>records.filter(item=>statuses.includes(item.status)).length;
 $("reconfirmation-paid").textContent=fmt(count(["paid"]),0);
 $("reconfirmation-unpaid").textContent=fmt(count(["unpaid","confirmed_unpaid","no_decision"]),0);
 $("reconfirmation-awaiting").textContent=fmt(count(["awaiting"]),0);
 $("reconfirmation-round-count").textContent=fmt(snapshot.stats.v2_rounds,0);
 const generated=snapshot.sources?.mining?.updated_at;
 const generatedAt=typeof generated==="number"?new Date(generated*1000):null;
 const age=generatedAt&&Number.isFinite(generatedAt.getTime())?` · mining.json ${generatedAt.toLocaleTimeString()}`:"";
 $("reconfirmation-summary").textContent=`${records.length} winners · ${snapshot.stats.v2_rounds} mining.json history rounds${age}`;
 for(const item of records){
  if(!matches(item.scored_round,item.winner_round,item.winner_uid,item.status))continue;
  const row=document.createElement("tr");row.title=item.reason||"";
  const scored=td(item.scored_round||"—");
  if(Number.isFinite(item.timestamp))scored.title=new Date(item.timestamp*1000).toLocaleString();
  row.append(scored,td(item.winner_round||"—"),td(item.winner_uid==null?"—":String(item.winner_uid)));
  const delta=Number.isFinite(item.delta)?`${item.delta>0?"+":""}${fmt(item.delta*100,2)}`:"—";
  row.append(td(delta,true),td(Number.isFinite(item.se)?fmt(item.se*100,2):"—",true),td(fmt(item.z,3),true));
  const rates=item.n_tasks>0&&Number.isFinite(item.new_pass_rate)&&Number.isFinite(item.old_pass_rate)
   ?`${fmt(item.new_pass_rate*100,2)}% / ${fmt(item.old_pass_rate*100,2)}%`:"—";
  row.append(td(rates),td(fmt(item.n_tasks,0),true));
  const label=item.status==="paid"?(item.paid_king?"PAID KING":"PAID")
   :item.status==="confirmed_unpaid"?"CONFIRMED · UNPAID"
   :item.status==="no_decision"?"NO DECISION"
   :item.status==="awaiting"?"AWAITING":"UNPAID";
  const outcome=badge(label);
  outcome.classList.remove("neutral");
  if(item.status==="paid")outcome.classList.add("reconfirm-paid");
  else if(item.status==="unpaid"||item.status==="confirmed_unpaid")outcome.classList.add("reconfirm-unpaid");
  else outcome.classList.add("neutral");
  row.append(td(outcome));body.append(row);visible++;
 }
 $("reconfirmations-empty").classList.toggle("hidden",visible>0);
 if(!visible)$("reconfirmations-empty").textContent=snapshot.sources?.mining?.ok
  ?"No reconfirmation results are available in the current history window."
  :"Reconfirmation data unavailable: "+(snapshot.sources?.mining?.error||"mining.json could not be read.");
}
function renderSlots(){
 const slots=snapshot.slots||{},active=slots.active||[],queue=slots.queue||[],v2Queue=slots.v2_queue||[];
 $("slots-cycle").textContent=slots.cycle??"—";
 $("slots-king").textContent=slots.king?.uid==null?"—":`UID ${slots.king.uid}`;
 $("slots-king").title=slots.king?.hotkey||"";
 $("slots-queue-count").textContent=fmt(queue.length,0);
 $("v2-queue-count").textContent=slots.v2_queue_length==null?"—":fmt(slots.v2_queue_length,0);
 $("slots-live-status").textContent=slots.ok
  ?`Live Slots state · ${active.length} active seats · ${fmt(queue.length,0)} registration requests · ${slots.identity_source_ok?"current UIDs and coldkeys matched":"current UIDs and coldkeys unverified"}`
  :`Slots data unavailable: ${slots.error||"the live Slots feed could not be read."}`;

 const activeBody=$("slots-active-body");activeBody.replaceChildren();
 for(const item of active){
  const row=document.createElement("tr"),identityLabel=item.identity_status==="unverified"?"Unverified":"Not registered";
  row.append(td(item.slot),td(item.uid??identityLabel),td(addr(item.hotkey)),td(addr(item.coldkey)));
  row.append(td(item.cycles_done==null?"—":`${item.cycles_done} / 8`),td(Number.isFinite(item.window_score)?`${(item.window_score*100).toFixed(2)}%`:"—"));
  row.append(td(fmt(item.tasks_scored,0)),td(fmt(item.batches,0)),td(badge(item.status||"unknown")));
  activeBody.append(row);
 }
 $("slots-active-empty").classList.toggle("hidden",active.length>0);
 if(!slots.ok)$("slots-active-empty").textContent="Active Slots data is unavailable.";
 else if(!active.length)$("slots-active-empty").textContent="No active Slots were reported.";

 const queueBody=$("slots-queue-body");queueBody.replaceChildren();
 for(const item of queue){
  const row=document.createElement("tr"),identityLabel=item.identity_status==="unverified"?"Unverified":"Not registered";
  row.append(td(item.position),td(item.uid??identityLabel),td(addr(item.hotkey)),td(addr(item.coldkey)),td(item.requested_at||"—"));
  queueBody.append(row);
 }
 $("slots-queue-caption").textContent=`${fmt(queue.length,0)} miners · API order`;
 $("slots-queue-empty").classList.toggle("hidden",slots.ok&&queue.length>0);
 if(slots.ok&&!queue.length)$("slots-queue-empty").textContent="No miners are waiting in the Slots queue.";

 const v2Body=$("v2-queue-body");v2Body.replaceChildren();
 for(const [index,item] of v2Queue.entries()){
  const row=document.createElement("tr"),identityLabel=item.identity_status==="unverified"?"Unverified":"Not registered";
  row.append(td(index+1),td(item.uid??identityLabel),td(addr(item.hotkey)),td(addr(item.coldkey)),td(item.zone||"—"),td(item.held?"Yes":"No"));
  v2Body.append(row);
 }
 $("v2-queue-caption").textContent=slots.v2_queue_full
  ?`${fmt(v2Queue.length,0)} of ${fmt(slots.v2_queue_length,0)} miners · full live queue`
  :`${fmt(v2Queue.length,0)} available preview entries · full queue unavailable`;
 $("v2-queue-empty").classList.toggle("hidden",v2Queue.length>0);
 if(!v2Queue.length)$("v2-queue-empty").textContent=slots.v2_queue_full?"No miners are waiting in the V2 queue.":"V2 waiting queue is unavailable.";
}
function renderSources(){
 const root=$("sources");root.replaceChildren();
 for(const [key,label] of [["mining","AFFiNE mining.json"],["site_queue","AFFiNE full queue"],["metagraph","on-chain metagraph"],["slots_state","Slots live state"]]){
  const state=snapshot.sources?.[key],item=document.createElement("span");item.className=state?.ok?"":"bad";
  const updated=state?.updated_at,observed=typeof updated==="number"?new Date(updated*1000):new Date(updated);
  const age=updated&&Number.isFinite(observed.getTime())?` · ${observed.toLocaleTimeString()}`:"";
  item.textContent=`${label}: ${state?.ok?"ok"+age:state?.error||"unavailable"}`;root.append(item);
 }
}
function render(){
 if(!snapshot)return;
 $("s-registered").textContent=fmt(snapshot.stats.registered,0);$("s-coldkeys").textContent=fmt(snapshot.stats.coldkeys,0);
 $("s-round").textContent=snapshot.current_round?.round_id||"—";$("s-history").textContent=fmt(snapshot.stats.v2_rounds,0);
 $("s-phase").textContent=snapshot.phase||"—";
 const queue=snapshot.queue?.ready||[];
 $("queue-preview").textContent=queue.length?`V2 QUEUE · ${fmt(snapshot.queue.length,0)} pending · ${queue.slice(0,8).map(item=>`UID ${item.uid} ${short(item.hotkey)}`).join(" / ")}`:"V2 QUEUE · no queued entries";
 $("block-label").textContent=`FINNEY · ${snapshot.block?Number(snapshot.block).toLocaleString():"—"}`;
 $("updated").textContent=`Updated ${new Date(snapshot.updated_at*1000).toLocaleTimeString()}`;
 $("live-led").classList.toggle("off",!snapshot.sources?.metagraph?.ok);
 $("live-state").textContent=snapshot.sources?.metagraph?.ok?"live":"partial";
 $("neurons-panel").classList.toggle("hidden",tab!=="neurons");$("groups-panel").classList.toggle("hidden",tab!=="groups");$("rounds-panel").classList.toggle("hidden",tab!=="rounds");$("round-evals-panel").classList.toggle("hidden",tab!=="round-evals");$("slots-panel").classList.toggle("hidden",tab!=="slots");
 document.querySelectorAll("[data-tab]").forEach(button=>{const selected=button.dataset.tab===tab;button.classList.toggle("active",selected);button.setAttribute("aria-pressed",String(selected));if(selected)button.setAttribute("aria-current","page");else button.removeAttribute("aria-current")});
 renderNeurons();renderGroups();renderRounds();renderReconfirmations();renderSlots();renderSources();
 if(tab==="round-evals"&&!roundEvalIndex&&!roundEvalLoading)loadRoundEvalIndex();
}
function renderMiningStatus(status){
 const panel=$("mining-kit"),title=$("mining-title"),detail=$("mining-detail"),tag=$("mining-tag");
 panel.classList.remove("open","paused","blocked");
 if(!status){title.textContent="AFFiNE status unavailable";detail.textContent="Could not verify mining.json.";tag.textContent="UNKNOWN";return}
 if(status.blocked){panel.classList.add("blocked");title.textContent="Uploads and submissions blocked";detail.textContent="Validator status: discovery_binding_error. Wait for this status to clear before submitting.";tag.textContent="BLOCKED";return}
 if(status.accepting_submissions===true){panel.classList.add("open");title.textContent="Submissions are open";detail.textContent=`accept_submissions became true · first observed ${status.accepting_since?new Date(status.accepting_since*1000).toLocaleString():"unknown"}`;tag.textContent="OPEN";return}
 if(status.accepting_submissions===false){panel.classList.add("paused");title.textContent="Submissions are not being accepted";detail.textContent="AFFiNE explicitly reports submissions are closed.";tag.textContent="CLOSED";return}
 const round=status.round?.round_id||"no active round",phase=status.phase||"unknown phase";
 panel.classList.add("paused");title.textContent=`AFFiNE v2 · ${phase} · ${round}`;
 detail.textContent=`Schema ${status.schema||"unknown"} · ${status.round?.entries??0} current entries. Phase does not indicate whether uploads are open.`;
 tag.textContent="V2 STATUS";
}
async function loadMiningStatus(){
 try{const response=await fetch("/api/mining",{cache:"no-store"}),payload=await response.json();if(!response.ok)throw new Error(payload.error||`HTTP ${response.status}`);renderMiningStatus(payload)}
 catch(error){renderMiningStatus(null);$("mining-detail").textContent=`Could not verify AFFiNE mining.json: ${error.message}`}
}
async function load(force=false){
 $("refresh").disabled=true;$("refresh").textContent="Loading";
 try{const response=await fetch("/api/data"+(force?"?refresh=1":""),{cache:"no-store"}),payload=await response.json();if(!response.ok)throw new Error(payload.error||`HTTP ${response.status}`);snapshot=payload;render()}
 catch(error){$("live-state").textContent=error.message;$("live-led").classList.add("off")}
 finally{$("refresh").disabled=false;$("refresh").textContent="Refresh"}
}
function renderAnalysis(state){
 analysis=state;
 const button=$("analyze"),message=$("analysis-message"),meter=$("analysis-meter"),warning=$("analysis-warning");
 const running=state?.status==="running";
 button.disabled=running;button.textContent=running?"Analyzing…":state?.status==="complete"?"Refresh analysis":"Analyze transfers";
 const progress=state?.total?Math.min(100,state.progress/state.total*100):0;meter.style.width=`${progress}%`;
 message.textContent=state?.message||"Analyze all current coldkeys using public Taomarketcap transfer history.";
 message.classList.toggle("error-text",state?.status==="error");
 warning.classList.toggle("hidden",!state?.data);
 if(state?.data){
  const queue=state.data.queue_coverage||{},source=queue.full_list?"AFFiNE's full waiting queue":"the available partial queue preview";
  warning.textContent=`${state.data.heuristic} ${state.data.coverage} Checked ${state.data.coldkeys_checked} coldkeys; ${state.data.linked_groups} linked groups and ${state.data.single_coldkey_groups} single-coldkey groups; ${state.data.round_count} completed rounds. Turn counts/UIDs use ${source} (${queue.shown??0} of ${queue.total??"unknown"} waiting seats).`;
 }else if(state?.status==="error"){warning.classList.remove("hidden");warning.textContent=state.error||"Analysis failed; no partial grouping was returned."}
 renderGroups();renderRounds();
 if(running)startAnalysisPolling();
 else if(analysisTimer){clearInterval(analysisTimer);analysisTimer=null}
}
async function pollAnalysis(){
 try{const response=await fetch("/api/owner-analysis",{cache:"no-store"}),state=await response.json();if(response.ok)renderAnalysis(state)}
 catch(error){$("analysis-message").textContent=`Analysis status check failed: ${error.message}`}
}
function startAnalysisPolling(){if(!analysisTimer)analysisTimer=setInterval(pollAnalysis,1000)}
async function startAnalysis(){
 const force=analysis?.status==="complete";$("analyze").disabled=true;
 try{const response=await fetch("/api/owner-analysis/start"+(force?"?refresh=1":""),{method:"POST",cache:"no-store"}),state=await response.json();if(!response.ok)throw new Error(state.error||`HTTP ${response.status}`);renderAnalysis(state)}
 catch(error){renderAnalysis({status:"error",error:error.message,message:"Could not start transfer analysis."})}
}
document.querySelectorAll("[data-tab]").forEach(button=>button.addEventListener("click",()=>{
 const route=pageRoutes[button.dataset.tab];
 if(route)location.hash=route;
}));
window.addEventListener("hashchange",()=>{
 const route=location.hash.slice(1);
 tab=routePages[route]||"neurons";
 if(snapshot)render();
});
$("search").addEventListener("input",event=>{searchText=event.target.value.trim().toLowerCase();render()});
$("role").addEventListener("change",event=>{role=event.target.value;renderNeurons()});
$("refresh").addEventListener("click",()=>load(true));$("analyze").addEventListener("click",startAnalysis);
$("round-eval-select").addEventListener("change",event=>loadRoundEvalDetail(event.target.value));
$("round-eval-category").addEventListener("change",event=>{roundEvalCategory=event.target.value;roundEvalPage=0;renderRoundEvalDetail()});
$("round-eval-search").addEventListener("input",event=>{roundEvalSearch=event.target.value.trim();roundEvalPage=0;renderRoundEvalDetail()});
$("round-eval-refresh").addEventListener("click",()=>loadRoundEvalIndex(true));
$("round-eval-prev").addEventListener("click",()=>{roundEvalPage=Math.max(0,roundEvalPage-1);renderRoundEvalDetail()});
$("round-eval-next").addEventListener("click",()=>{roundEvalPage++;renderRoundEvalDetail()});
$("groups-body").addEventListener("click",event=>{
 const scoreButton=event.target.closest("button[data-score-group-index]");
 if(scoreButton){openScoreHistory(Number(scoreButton.dataset.scoreGroupIndex));return}
 const uidButton=event.target.closest("button[data-group-index]");
 if(uidButton)openTurnUids(Number(uidButton.dataset.groupIndex));
});
load();setInterval(()=>load(false),30000);loadMiningStatus();setInterval(loadMiningStatus,10000);
</script>
</body></html>"""


class DashboardHandler(BaseHTTPRequestHandler):
    server_version = "AffineDashboard/0.1"

    def send_json(self, payload: object, status: int = 200) -> None:
        encoded = json.dumps(payload, allow_nan=False, separators=(",", ":")).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(encoded)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(encoded)

    def do_GET(self) -> None:
        request = urllib.parse.urlsplit(self.path)
        if request.path == "/":
            body = PAGE.encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        if request.path == "/api/data":
            try:
                force = urllib.parse.parse_qs(request.query).get("refresh") == ["1"]
                self.send_json(get_snapshot(force=force))
            except Exception as error:
                self.send_json({"error": f"{type(error).__name__}: {error}"}, 502)
            return
        if request.path == "/api/mining":
            try:
                self.send_json(get_mining_status())
            except Exception as error:
                self.send_json({"error": f"{type(error).__name__}: {error}"}, 502)
            return
        if request.path == "/api/round-evals":
            try:
                query = urllib.parse.parse_qs(request.query)
                bundle = get_round_eval_bundle(force=query.get("refresh") == ["1"])
                round_id = query.get("round_id", [None])[0]
                if round_id:
                    details = bundle.get("details")
                    detail = details.get(round_id) if isinstance(details, dict) else None
                    if isinstance(detail, dict):
                        response = dict(detail)
                        try:
                            response["winner_batch_categories"] = (
                                get_winner_batch_categories(round_id)
                            )
                        except Exception as error:
                            response["winner_batch_categories"] = {
                                "status": "unavailable",
                                "message": (
                                    "Winner batch category analysis failed: "
                                    f"{type(error).__name__}: {error}"
                                ),
                                "source_breakdown": [],
                            }
                        self.send_json(response)
                        return
                    rounds = bundle.get("rounds")
                    summary = next(
                        (
                            row
                            for row in rounds
                            if isinstance(row, dict) and row.get("round_id") == round_id
                        ),
                        None,
                    ) if isinstance(rounds, list) else None
                    if isinstance(summary, dict) and summary.get("error"):
                        if summary["error"] == ROUND_EVAL_NO_DRAW:
                            self.send_json(
                                {
                                    "status": "unavailable",
                                    "round_id": round_id,
                                    "error": summary["error"],
                                }
                            )
                        else:
                            self.send_json({"error": summary["error"]}, 502)
                    else:
                        self.send_json({"error": "Round evaluation not found."}, 404)
                    return
                self.send_json(
                    {
                        "updated_at": bundle.get("updated_at"),
                        "rounds": bundle.get("rounds", []),
                    }
                )
            except Exception as error:
                self.send_json({"error": f"{type(error).__name__}: {error}"}, 502)
            return
        if request.path == "/api/owner-analysis":
            job_id = urllib.parse.parse_qs(request.query).get("job_id", [None])[0]
            self.send_json(owner_analysis_status(job_id))
            return
        self.send_json({"error": "Not found"}, 404)

    def do_POST(self) -> None:
        request = urllib.parse.urlsplit(self.path)
        if request.path == "/api/owner-analysis/start":
            force = urllib.parse.parse_qs(request.query).get("refresh") == ["1"]
            self.send_json(start_owner_analysis(force=force))
            return
        self.send_json({"error": "Not found"}, 404)

    def log_message(self, format: str, *args: object) -> None:
        print(f"[{self.log_date_time_string()}] {format % args}")


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Run the read-only AFFiNE SN120 dashboard."
    )
    parser.add_argument(
        "--host",
        default=HOST,
        help=f"Bind address (default: {HOST}, all IPv4 interfaces)",
    )
    parser.add_argument(
        "--port", type=int, default=PORT, help=f"Port (default: {PORT})"
    )
    arguments = parser.parse_args()
    server = ThreadingHTTPServer((arguments.host, arguments.port), DashboardHandler)
    if arguments.host == "0.0.0.0":
        print(f"AFFiNE SN120 dashboard: http://<VPS-IP>:{server.server_port}")
        print(
            f"Listening on all IPv4 interfaces; allow TCP port {server.server_port} in the VPS firewall."
        )
        print(
            "This dashboard has no authentication; restrict the firewall rule to trusted IPs."
        )
    else:
        print(f"AFFiNE SN120 dashboard: http://{arguments.host}:{server.server_port}")
    print("Read-only chain access uses the installed bittensor SDK.")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopping dashboard.")
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
