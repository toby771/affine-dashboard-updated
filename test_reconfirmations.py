import unittest
from unittest.mock import patch

from app import MINING_URL, SITE_DATA_URL, SLOTS_STATE_URL, create_snapshot, project_reconfirmations


class ReconfirmationProjectionTests(unittest.TestCase):
    def test_links_confirmation_to_winner_and_keeps_payout_states_distinct(self):
        mining = {
            "history": [
                {"round_id": "r000001", "winner_uid": 7, "closed_at": 10},
                {
                    "round_id": "r000002",
                    "winner_uid": 8,
                    "closed_at": 20,
                    "confirmation": {
                        "pending_round_id": "r000001",
                        "pending_uid": 7,
                        "delta": 0.02,
                        "se": 0.01,
                        "z": 2.0,
                        "new_pass_rate": 0.6,
                        "old_pass_rate": 0.58,
                        "n_tasks": 2000,
                        "confirmed": True,
                        "paid": True,
                        "payout_status": "paid",
                    },
                },
                {
                    "round_id": "r000003",
                    "winner_uid": 9,
                    "closed_at": 30,
                    "confirmation": {
                        "pending_round_id": "r000002",
                        "pending_uid": 8,
                        "delta": -0.02,
                        "se": 0.01,
                        "z": -2.0,
                        "new_pass_rate": 0.5,
                        "old_pass_rate": 0.52,
                        "n_tasks": 2000,
                        "confirmed": False,
                        "paid": False,
                        "payout_status": "unpaid",
                    },
                },
                {
                    "round_id": "r000004",
                    "winner_uid": 10,
                    "closed_at": 40,
                    "confirmation": {
                        "pending_round_id": "r000003",
                        "pending_uid": 9,
                        "delta": 0,
                        "se": 0,
                        "z": 0,
                        "new_pass_rate": 0,
                        "old_pass_rate": 0,
                        "n_tasks": 0,
                        "confirmed": False,
                        "paid": False,
                        "payout_status": "unpaid",
                    },
                },
                {"round_id": "r000005", "winner_uid": 11, "closed_at": 50},
            ],
            "paid_kings": [
                {"round_id": "r000001", "uid": 7},
                {"round_id": "r000000", "uid": 6},
            ],
        }

        records = {
            record["winner_round"]: record
            for record in project_reconfirmations(mining)
        }
        self.assertEqual(records["r000001"]["status"], "paid")
        self.assertTrue(records["r000001"]["paid_king"])
        self.assertEqual(records["r000001"]["z"], 2.0)
        self.assertEqual(records["r000002"]["status"], "unpaid")
        self.assertEqual(records["r000002"]["delta"], -0.02)
        self.assertEqual(records["r000003"]["status"], "no_decision")
        self.assertIsNone(records["r000003"]["z"])
        self.assertIsNone(records["r000003"]["delta"])
        self.assertEqual(records["r000004"]["status"], "awaiting")
        self.assertIsNone(records["r000004"]["scored_round"])
        self.assertIsNone(records["r000004"]["z"])
        self.assertEqual(records["r000000"]["status"], "paid")
        self.assertTrue(records["r000000"]["paid_king"])
        self.assertIsNone(records["r000000"]["z"])

    def test_empty_or_invalid_mining_history_returns_no_records(self):
        self.assertEqual(project_reconfirmations(None), [])
        self.assertEqual(project_reconfirmations({"history": "invalid"}), [])

    def test_snapshot_includes_reconfirmation_projection(self):
        mining = {
            "history": [
                {"round_id": "r000001", "winner_uid": 7, "closed_at": 10},
                {
                    "round_id": "r000002",
                    "closed_at": 20,
                    "confirmation": {
                        "pending_round_id": "r000001",
                        "pending_uid": 7,
                        "delta": 0.02,
                        "se": 0.01,
                        "z": 2.0,
                        "n_tasks": 2000,
                        "confirmed": True,
                        "paid": True,
                        "payout_status": "paid",
                    },
                },
            ],
            "paid_kings": [{"round_id": "r000001", "uid": 7}],
        }
        sources = {
            MINING_URL: mining,
            SITE_DATA_URL: {"queue": {"waiting": [], "total": 0}},
            SLOTS_STATE_URL: {"slots": [], "queue": []},
        }

        with (
            patch("app.fetch_json", side_effect=lambda url: sources[url]),
            patch("app.read_metagraph", return_value={"rows": [], "block": 1}),
        ):
            snapshot = create_snapshot()

        self.assertEqual(snapshot["reconfirmations"][0]["winner_round"], "r000001")
        self.assertEqual(snapshot["reconfirmations"][0]["status"], "paid")


if __name__ == "__main__":
    unittest.main()
