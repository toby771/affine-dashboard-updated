import unittest
from unittest.mock import patch

import app


class MiningStatusTests(unittest.TestCase):
    def test_projects_service_state_reason_and_next_open_time(self):
        payload = {
            "schema": "sn120-v2-public-1",
            "phase": "RUNNING",
            "service": {
                "state": "async_eval",
                "reason": "evaluation workers are processing results",
                "next_open_at": "2026-12-10T12:00:00Z",
            },
        }

        with (
            patch("app.fetch_json", return_value=payload),
            patch.dict(
                app._mining_state,
                {
                    "at": 0.0,
                    "data": None,
                    "previous_accepting": None,
                    "accepting_since": None,
                },
            ),
        ):
            status = app.get_mining_status(force=True)

        self.assertEqual(
            status["service"],
            {
                "state": "async_eval",
                "reason": "evaluation workers are processing results",
                "next_open_at": "2026-12-10T12:00:00Z",
            },
        )

    def test_dashboard_uses_only_the_live_eval_and_owner_group_pages(self):
        self.assertIn('data-tab="live-evals"', app.PAGE)
        self.assertIn('data-tab="groups"', app.PAGE)
        self.assertEqual(app.PAGE.count("data-tab="), 2)
        for panel in ("neurons", "sprt", "rounds", "round-evals", "slots"):
            self.assertNotIn(f'id="{panel}-panel"', app.PAGE)


if __name__ == "__main__":
    unittest.main()
