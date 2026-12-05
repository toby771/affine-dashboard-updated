import unittest
import urllib.error
from unittest.mock import patch

import app


class OwnerAnalysisTests(unittest.TestCase):
    def test_missing_round_archives_do_not_abort_transfer_analysis(self):
        snapshot = {
            "neurons": [
                {"coldkey": "coldkey-a", "hotkey": "hotkey-a", "emission": 0}
            ],
            "sources": {
                "metagraph": {"ok": True},
                "mining": {"ok": True},
            },
            "queue": {"waiting": [], "length": 0, "full_list": True},
        }
        mining = {
            "history": [
                {"round_id": "r000001", "outcome": "no_decision", "entries": []},
                {"round_id": "r000003", "outcome": "no_decision", "entries": []},
            ],
            "round": {"round_id": "r000004", "entries": []},
        }
        not_found = urllib.error.HTTPError(
            "https://affine.io/public/rounds/r000002/round.json",
            404,
            "Not Found",
            {},
            None,
        )

        with (
            patch.dict(
                app._owner_analysis_state,
                {"job_id": "test-job", "status": "running"},
            ),
            patch.dict(app._owner_analysis_cache, {"at": 0.0, "data": None}),
            patch("app.get_snapshot", return_value=snapshot),
            patch("app.fetch_json", return_value=mining),
            patch("app._coldkey_transfer_edges", return_value={}),
            patch("app._round_record", side_effect=not_found),
        ):
            app._owner_analysis_worker("test-job")
            state = app.owner_analysis_status("test-job")

        self.assertEqual(state["status"], "complete")
        self.assertEqual(state["data"]["round_count"], 2)
        self.assertIn("1 unavailable archive records (HTTP 404) were skipped", state["data"]["coverage"])


if __name__ == "__main__":
    unittest.main()
