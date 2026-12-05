#!/usr/bin/env python3
"""Classify round task IDs or winner-batch prompts against a local AffiNE task catalog.

Examples:
  python analyze_task_categories.py round.json --round-id r000208
  python analyze_task_categories.py king_batch.json
  python analyze_task_categories.py task_ids.json --out categories.json

Set AFFINE_SOURCE_ROOT or pass --source-root if the AffiNE checkout is not at
../carla/affine relative to this dashboard.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any


SYSTEM_PROMPT = (
    "Solve the math problem. Reason step by step in plain text, then end your response with the final answer in `\\boxed{}`. "
    "Emit exactly one `\\boxed{}` block and nothing after it."
)


def normalize_prompt(prompt: str) -> str:
    prefix = SYSTEM_PROMPT + "\n\n"
    if prompt.startswith(prefix):
        prompt = prompt[len(prefix) :]
    return prompt.strip()


def source_root(configured: str | None) -> Path:
    candidates = (
        [Path(configured).expanduser()]
        if configured
        else [
            Path(os.environ["AFFINE_SOURCE_ROOT"]).expanduser()
            if os.environ.get("AFFINE_SOURCE_ROOT")
            else Path(__file__).resolve().parent.parent / "carla" / "affine"
        ]
    )
    required = (
        "miner/data/gate-pool-v2.jsonl",
        "gen_task_list/gen_ids.json",
        "v2/sn120_v2/envs/reserve/MANIFEST.jsonl",
    )
    for candidate in candidates:
        if all((candidate / rel).is_file() for rel in required):
            return candidate
    raise FileNotFoundError(
        "Could not find local task catalogs. Set AFFINE_SOURCE_ROOT or pass --source-root."
    )


def source_group(task_id: str, merge_math_into_gen: bool = False) -> str:
    namespace = task_id.split(":", 1)[0]
    if namespace == "gen" or (namespace == "math" and merge_math_into_gen):
        return "gen"
    if namespace in ("dapo", "math"):
        return namespace
    return "shards"


def load_catalog(root: Path, merge_math_into_gen: bool = False) -> dict[str, dict[str, Any]]:
    """Load local base, generated, and manifest-listed reserve tasks."""
    catalog: dict[str, dict[str, Any]] = {}

    def add(row: Any, origin: str) -> None:
        if not isinstance(row, dict):
            raise ValueError(f"{origin}: expected a task object")
        task_id, prompt = row.get("id"), row.get("problem")
        env, answer = row.get("env"), row.get("answer")
        if not all(isinstance(value, str) and value for value in (task_id, prompt, env, answer)):
            raise ValueError(f"{origin}: task needs non-empty id, env, problem, and answer strings")
        namespace = task_id.split(":", 1)[0]
        group = source_group(task_id, merge_math_into_gen)
        default_detail = {
            "gen": "SN120 generated task",
            "dapo": "Built-in DAPO pool",
            "math": "Built-in math pool",
        }.get(namespace, f"Reserve shard · {namespace}")
        source = {
            "task_id": task_id,
            "category": namespace,
            "source_group": group,
            "source_detail": str(row.get("source") or default_detail),
            "env": env,
            "prompt": prompt,
            "answer": answer,
        }
        previous = catalog.get(task_id)
        if previous is not None and any(
            previous[key] != source[key] for key in ("env", "prompt", "answer")
        ):
            raise ValueError(f"{origin}: conflicting local records for {task_id}")
        catalog.setdefault(task_id, source)

    pool_path = root / "miner/data/gate-pool-v2.jsonl"
    with pool_path.open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, 1):
            if line.strip():
                add(json.loads(line), f"{pool_path}:{line_number}")

    gen_path = root / "gen_task_list/gen_ids.json"
    gen_rows = json.loads(gen_path.read_text(encoding="utf-8"))
    if not isinstance(gen_rows, list):
        raise ValueError(f"{gen_path}: expected a JSON list")
    for index, row in enumerate(gen_rows, 1):
        add(row, f"{gen_path}:entry {index}")

    reserve = root / "v2/sn120_v2/envs/reserve"
    manifest_path = reserve / "MANIFEST.jsonl"
    manifest: list[dict[str, str]] = []
    with manifest_path.open(encoding="utf-8") as handle:
        for line_number, line in enumerate(handle, 1):
            if line.strip():
                row = json.loads(line)
                if not isinstance(row, dict):
                    raise ValueError(f"{manifest_path}:{line_number}: invalid shard manifest entry")
                if not isinstance(row.get("shard"), str):
                    continue
                manifest.append({"shard": row["shard"], "sha256": str(row.get("sha256") or "")})

    for item in manifest:
        shard_path = reserve / "shards" / item["shard"]
        raw = shard_path.read_bytes()
        found = hashlib.sha256(raw).hexdigest()
        if found != item["sha256"]:
            raise ValueError(f"{shard_path}: SHA-256 does not match the reserve manifest")
        for line_number, line in enumerate(raw.decode("utf-8").splitlines(), 1):
            if line.strip():
                add(json.loads(line), f"{shard_path}:{line_number}")
    return catalog


def batch_records(document: dict[str, Any]) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []

    def append(collection: Any, kind: str, stage: int | None) -> None:
        if not isinstance(collection, list):
            return
        for index, entry in enumerate(collection):
            if not isinstance(entry, dict):
                raise ValueError(f"{kind} entry {index} must be an object")
            prompt = entry.get("prompt")
            if not isinstance(prompt, str):
                raise ValueError(f"{kind} entry {index} has no string prompt")
            rollouts = entry.get("rollouts")
            count = len(rollouts) if isinstance(rollouts, list) else (1 if kind == "sft" else 0)
            records.append(
                {
                    "kind": kind,
                    "stage": stage,
                    "index": index,
                    "prompt": prompt,
                    "rollouts_or_traces": count,
                }
            )

    append(document.get("groups"), "grpo", None)
    append(document.get("sft"), "sft", None)
    stages = document.get("stages")
    if isinstance(stages, list):
        for stage_index, stage in enumerate(stages):
            if not isinstance(stage, dict):
                raise ValueError(f"stage {stage_index} must be an object")
            append(stage.get("groups"), "grpo", stage_index)
            append(stage.get("sft"), "sft", stage_index)
    return records


def round_records(document: dict[str, Any], round_id: str | None, include_anchors: bool) -> tuple[list[dict[str, Any]], int]:
    candidates: list[dict[str, Any]] = []
    if isinstance(document.get("draw"), dict):
        candidates.append(document)
    else:
        current = document.get("round")
        if isinstance(current, dict) and isinstance(current.get("draw"), dict):
            candidates.append(current)
        history = document.get("history")
        if isinstance(history, list):
            candidates.extend(
                row for row in history
                if isinstance(row, dict) and isinstance(row.get("draw"), dict)
            )

    if candidates:
        if round_id:
            candidates = [row for row in candidates if row.get("round_id") == round_id]
        if len(candidates) != 1:
            raise ValueError("Select exactly one round with --round-id.")
        draw = candidates[0]["draw"]
        task_ids, anchors = draw.get("task_ids"), draw.get("anchor_ids", [])
        if not isinstance(task_ids, list) or not all(isinstance(value, str) for value in task_ids):
            raise ValueError("Round draw must have a task_ids string list.")
        if not isinstance(anchors, list) or not all(isinstance(value, str) for value in anchors):
            raise ValueError("Round draw anchor_ids must be a string list.")
        anchor_set = set(anchors)
        selected = task_ids if include_anchors else [task_id for task_id in task_ids if task_id not in anchor_set]
        return [{"task_id": task_id} for task_id in selected], len(anchor_set)

    task_ids = document.get("task_ids")
    if isinstance(task_ids, list):
        return [{"task_id": task_id} if isinstance(task_id, str) else task_id for task_id in task_ids], 0
    tasks = document.get("tasks")
    if isinstance(tasks, list):
        return tasks, 0
    raise ValueError("Input is not a batch, a round draw, or a task_ids/tasks list.")


def classify(
    records: list[dict[str, Any]],
    catalog: dict[str, dict[str, Any]],
    input_kind: str,
    anchors_excluded: int = 0,
) -> dict[str, Any]:
    ids_by_prompt: dict[str, set[str]] = defaultdict(set)
    for task_id, source in catalog.items():
        ids_by_prompt[normalize_prompt(source["prompt"])].add(task_id)

    items: list[dict[str, Any]] = []
    record_counts: Counter[str] = Counter()
    rollout_counts: Counter[str] = Counter()
    task_ids_by_group: dict[str, set[str]] = defaultdict(set)
    unmatched: list[dict[str, Any]] = []
    ambiguous: list[dict[str, Any]] = []

    for record in records:
        if not isinstance(record, dict):
            unmatched.append({"input": record, "reason": "not an object"})
            continue
        task_id = record.get("task_id") or record.get("id")
        if isinstance(task_id, str):
            source = catalog.get(task_id)
            if source is None:
                unmatched.append({"task_id": task_id, "reason": "ID not found in local catalogs"})
                continue
        else:
            prompt = record.get("prompt")
            if not isinstance(prompt, str):
                unmatched.append({"record": record, "reason": "no task_id or string prompt"})
                continue
            matches = sorted(ids_by_prompt.get(normalize_prompt(prompt), set()))
            if not matches:
                unmatched.append({"prompt": prompt, "reason": "no exact normalized prompt match"})
                continue
            if len(matches) > 1:
                ambiguous.append({"prompt": prompt, "candidate_task_ids": matches})
                continue
            task_id = matches[0]
            source = catalog[task_id]

        group = str(source["source_group"])
        record_counts[group] += 1
        rollout_counts[group] += int(record.get("rollouts_or_traces", 1))
        task_ids_by_group[group].add(task_id)
        items.append(
            {
                **{key: record[key] for key in ("kind", "stage", "index") if key in record},
                "task_id": task_id,
                "category": source["category"],
                "source_group": group,
                "source_detail": source["source_detail"],
                "env": source["env"],
                "prompt": record.get("prompt", source["prompt"]),
            }
        )

    category_counts = {
        group: {
            "records": record_counts[group],
            "unique_task_ids": len(task_ids_by_group[group]),
            "rollouts_or_traces": rollout_counts[group],
        }
        for group in sorted(record_counts)
    }
    return {
        "input_kind": input_kind,
        "total_records": len(records),
        "matched_records": len(items),
        "unmatched_records": len(unmatched),
        "ambiguous_records": len(ambiguous),
        "anchors_excluded": anchors_excluded,
        "category_counts": category_counts,
        "items": items,
        "unmatched": unmatched,
        "ambiguous": ambiguous,
    }


def read_input(path: Path) -> Any:
    if path.suffix.lower() in (".txt", ".ids"):
        return {"task_ids": [line.strip() for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]}
    return json.loads(path.read_text(encoding="utf-8"))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="batch JSON, round/mining JSON, task_ids JSON, or one ID per line")
    parser.add_argument("--round-id", help="select a round when input contains mining history")
    parser.add_argument("--include-anchors", action="store_true", help="include anchor IDs in round counts")
    parser.add_argument("--source-root", help="AFFiNE checkout; defaults to AFFINE_SOURCE_ROOT or ../carla/affine")
    parser.add_argument("--merge-math-into-gen", action="store_true", help="count math: IDs under gen instead of separately")
    parser.add_argument("--out", type=Path, help="report path; defaults to <input>_categories.json")
    args = parser.parse_args()

    try:
        data = read_input(args.input)
        root = source_root(args.source_root)
        catalog = load_catalog(root, args.merge_math_into_gen)
        if isinstance(data, dict) and any(key in data for key in ("groups", "stages", "sft")):
            records = batch_records(data)
            report = classify(records, catalog, "batch_prompts")
        elif isinstance(data, dict):
            records, anchors_excluded = round_records(data, args.round_id, args.include_anchors)
            report = classify(records, catalog, "round_task_ids", anchors_excluded)
        else:
            raise ValueError("Input JSON must be an object containing a batch, round, or task list.")

        output = args.out or args.input.with_name(f"{args.input.stem}_categories.json")
        if output.resolve() == args.input.resolve():
            raise ValueError("Output path must not overwrite the input.")
        output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        print(f"Local task records loaded: {len(catalog)}")
        print(f"Matched {report['matched_records']} / {report['total_records']} records")
        for category, counts in report["category_counts"].items():
            print(
                f"  {category}: {counts['records']} records, "
                f"{counts['unique_task_ids']} unique task IDs, "
                f"{counts['rollouts_or_traces']} rollouts/traces"
            )
        print(f"Unmatched: {report['unmatched_records']}; ambiguous: {report['ambiguous_records']}")
        print(f"Report written to {output}")
        return 0
    except (OSError, ValueError, json.JSONDecodeError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
