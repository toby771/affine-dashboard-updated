import gzip
import hashlib
import json
import unittest
from unittest.mock import patch

import app


class PublicEvalFeedTests(unittest.TestCase):
    def setUp(self):
        self.live_feed = {
            "schema": "sn120-liquid-public-evals-1",
            "generated_at": "2026-12-11T20:00:00Z",
            "rules": {
                "eval": "async: a valid committed batch gets a GPU immediately, no queue",
                "gate": "2000 tasks vs the king; win needs z > 1.5",
                "confirm": "fresh 2000 tasks vs the king; z > 0.5 crowns",
                "payout": "equal split over the 10 most recent kings",
            },
            "counts": {"in_flight": 1, "waiting": 1, "finished": 1},
            "in_flight": [{"seat": "active-seat", "phase": "gate", "uid": 1}],
            "waiting": [{"seat": "waiting-seat", "phase": "gate", "uid": 2}],
            "evals": [
                {
                    "seat": "finished-seat",
                    "phase": "gate",
                    "uid": 3,
                    "status": "win",
                    "z": 1.7,
                    "pass_rate": 0.7,
                    "king_pass_rate": 0.68,
                    "candidate_outcomes": "PFC",
                }
            ],
            "weights": {"weights": {"3": 0.1}},
            "head": {"version_id": "head-id"},
            "rollouts_index": app.PUBLIC_ROLLOUTS_INDEX_URL,
        }
        self.rollouts_index = {
            "schema": "sn120-liquid-public-rollouts-1",
            "generated_at": "2026-12-11T20:00:00Z",
            "seats": [],
            "kings": [],
        }
        self.state = patch.dict(
            app._live_evals_state, {"at": 0.0, "data": None}
        )
        self.state.start()

    def tearDown(self):
        self.state.stop()

    def test_loads_public_async_evals_and_rollout_index(self):
        def fetch(url, headers=None):
            return (
                self.live_feed
                if url == app.PUBLIC_EVALS_URL
                else self.rollouts_index
            )

        with patch("app.fetch_json", side_effect=fetch):
            result = app.get_live_evals(force=True)

        self.assertEqual(len(result["in_flight"]), 1)
        self.assertEqual(result["evals"][0]["candidate_outcomes"], "PFC")
        self.assertEqual(result["weights"]["weights"]["3"], 0.1)
        self.assertEqual(result["rollouts_index_data"]["schema"], self.rollouts_index["schema"])
        self.assertIsNone(result["rollouts_error"])

    def test_rejects_invalid_eval_feed_schema(self):
        with patch("app.fetch_json", return_value={"evals": "not a list"}):
            with self.assertRaisesRegex(ValueError, "invalid schema"):
                app.get_live_evals(force=True)

    def test_rollout_rows_are_sha_checked_and_paged(self):
        rows = [
            {"task_id": "math:1", "prompt": "Prompt 1"},
            {"task_id": "math:2", "prompt": "Prompt 2"},
            {"task_id": "math:3", "prompt": "Prompt 3"},
        ]
        compressed = gzip.compress(
            "".join(json.dumps(row) + "\n" for row in rows).encode()
        )
        entry = {
            "seat": "public-seat",
            "url": "https://affine.io/public/evals/rollouts/seats/public-seat.jsonl.gz",
            "rows": len(rows),
            "bytes": len(compressed),
            "sha256": hashlib.sha256(compressed).hexdigest(),
        }
        with (
            patch("app.fetch_bytes", return_value=compressed),
            patch.dict(app._rollout_file_cache, {"key": None, "data": None}),
        ):
            result = app._rollout_page(entry, "public-seat", offset=1, limit=1)

        self.assertEqual(result["total"], 3)
        self.assertEqual(result["rows"], [rows[1]])
        self.assertEqual(result["download_url"], entry["url"])

    def test_rejects_rollout_file_with_wrong_sha256(self):
        entry = {
            "seat": "public-seat",
            "url": "https://affine.io/public/evals/rollouts/seats/public-seat.jsonl.gz",
            "rows": 0,
            "bytes": 1,
            "sha256": "0" * 64,
        }
        with patch("app.fetch_bytes", return_value=b"x"):
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                app._rollout_page(entry, "public-seat", offset=0, limit=25)

    def test_live_evals_api_serves_the_async_feed(self):
        handler = object.__new__(app.DashboardHandler)
        handler.path = "/api/live-evals"
        payload = {"evals": [{"seat": "public-seat"}]}
        with (
            patch("app.get_live_evals", return_value=payload),
            patch.object(app.DashboardHandler, "send_json") as send_json,
        ):
            handler.do_GET()

        send_json.assert_called_once_with(payload)

    def test_live_evals_page_exposes_all_public_eval_sections(self):
        for element_id in (
            'data-tab="live-evals"',
            'id="live-evals-panel"',
            'id="live-evals-body"',
            'id="live-weights-body"',
            'id="rollout-file"',
            'id="eval-detail-modal"',
            "Candidate per-task outcomes",
        ):
            self.assertIn(element_id, app.PAGE)


if __name__ == "__main__":
    unittest.main()
