import unittest
from unittest.mock import patch

from app import (
    MINING_URL,
    PAGE,
    SITE_DATA_URL,
    SLOTS_STATE_URL,
    create_snapshot,
    project_sprt,
)


class SprtProjectionTests(unittest.TestCase):
    def test_sprt_scores_are_not_a_standalone_dashboard_page(self):
        self.assertIn('data-tab="live-evals"', PAGE)
        self.assertIn('data-tab="groups"', PAGE)
        self.assertNotIn('data-tab="sprt"', PAGE)
        self.assertNotIn('id="sprt-panel"', PAGE)
        self.assertIn('id="sprt-score-history-body"', PAGE)

    def test_projects_published_running_score_and_parameters(self):
        projected = project_sprt(
            {
                "sprt": {
                    "alpha": 0.08,
                    "beta": 0.1,
                    "A": 2.4,
                    "B": -2.2,
                    "delta1": 0.01,
                    "shared_sd": 0.006,
                    "clip_z": 4.0,
                    "min_rounds": 2,
                    "carry_cap": 4,
                    "carried": [
                        {
                            "uid": 12,
                            "score": 0.27,
                            "rounds": 2,
                            "pooled_delta": 0.006,
                            "first_round_id": "r000010",
                        }
                    ],
                }
            }
        )

        self.assertTrue(projected["available"])
        self.assertEqual(projected["upper_bound"], 2.4)
        self.assertEqual(projected["lower_bound"], -2.2)
        self.assertEqual(
            projected["carried"],
            [
                {
                    "uid": 12,
                    "score": 0.27,
                    "rounds": 2,
                    "pooled_delta": 0.006,
                    "first_round_id": "r000010",
                }
            ],
        )

    def test_projects_running_scores_for_each_uid_and_round(self):
        projected = project_sprt(
            {
                "sprt": {"carried": []},
                "history": [
                    {
                        "round_id": "r000010",
                        "entries": [{"uid": 12, "hotkey": "miner-hotkey"}],
                        "sprt": {
                            "results": [
                                {
                                    "uid": 12,
                                    "score": 0.27,
                                    "rounds": 2,
                                    "pooled_delta": 0.006,
                                    "status": "carried",
                                    "first_round_id": "r000009",
                                }
                            ]
                        },
                    }
                ],
            }
        )

        self.assertEqual(
            projected["history"],
            [
                {
                    "round_id": "r000010",
                    "uid": 12,
                    "hotkey": "miner-hotkey",
                    "score": 0.27,
                    "rounds": 2,
                    "pooled_delta": 0.006,
                    "status": "carried",
                    "first_round_id": "r000009",
                    "step": 0.27,
                }
            ],
        )

    def test_running_score_increments_and_resets_at_track_restart(self):
        def result(round_id, score, rounds, first_round_id):
            return {
                "round_id": round_id,
                "entries": [{"uid": 12, "hotkey": "miner-hotkey"}],
                "sprt": {
                    "results": [
                        {
                            "uid": 12,
                            "score": score,
                            "rounds": rounds,
                            "pooled_delta": 0.01,
                            "status": "carried",
                            "first_round_id": first_round_id,
                        }
                    ]
                },
            }

        projected = project_sprt(
            {
                "sprt": {"carried": []},
                "history": [
                    result("r000010", 0.27, 1, "r000010"),
                    result("r000011", 0.42, 2, "r000010"),
                    result("r000012", 0.05, 1, "r000012"),
                ],
            }
        )

        for row, expected in zip(projected["history"], [0.27, 0.15, 0.05]):
            self.assertAlmostEqual(row["step"], expected)

    def test_does_not_turn_missing_or_invalid_tracks_into_zero_scores(self):
        missing = project_sprt({})
        invalid = project_sprt({"sprt": {"carried": [{"uid": 12, "score": float("nan")}]}})

        self.assertFalse(missing["available"])
        self.assertEqual(missing["carried"], [])
        self.assertFalse(invalid["available"])
        self.assertEqual(invalid["carried"], [])
        self.assertIn("invalid SPRT track", invalid["error"])

    def test_snapshot_includes_published_sprt_tracks(self):
        mining = {
            "sprt": {
                "A": 2.4,
                "B": -2.2,
                "carried": [
                    {
                        "uid": 12,
                        "score": 0.27,
                        "rounds": 2,
                        "pooled_delta": 0.006,
                    }
                ],
            }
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

        self.assertEqual(snapshot["sprt"]["carried"][0]["uid"], 12)
        self.assertEqual(snapshot["sprt"]["carried"][0]["score"], 0.27)


if __name__ == "__main__":
    unittest.main()
