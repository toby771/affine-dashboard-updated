import unittest
from unittest.mock import patch

from app import (
    DashboardHandler,
    PAGE,
    ROUND_BATCH_SYSTEM_PROMPT,
    ROUND_EVAL_NO_DRAW,
    project_origin_winner_comparison,
    project_round_eval,
    project_winner_batch_categories,
)


class RoundEvalProjectionTests(unittest.TestCase):
    def test_round_without_draw_is_reported_as_unavailable_not_gateway_failure(self):
        handler = object.__new__(DashboardHandler)
        handler.path = "/api/round-evals?round_id=r000208"
        bundle = {
            "rounds": [
                {
                    "round_id": "r000208",
                    "error": ROUND_EVAL_NO_DRAW,
                }
            ],
            "details": {},
        }

        with (
            patch("app.get_round_eval_bundle", return_value=bundle),
            patch.object(DashboardHandler, "send_json") as send_json,
        ):
            handler.do_GET()

        send_json.assert_called_once_with(
            {
                "status": "unavailable",
                "round_id": "r000208",
                "error": ROUND_EVAL_NO_DRAW,
            }
        )

    def test_round_evals_has_a_top_level_dashboard_tab(self):
        self.assertIn('data-tab="round-evals"', PAGE)
        self.assertIn('<section id="round-evals-panel" class="section hidden">', PAGE)
        rounds_end = PAGE.index("</section>", PAGE.index('<section id="rounds-panel"'))
        evals_start = PAGE.index('<section id="round-evals-panel"')
        self.assertGreater(evals_start, rounds_end)

    def test_excludes_anchor_tasks_and_counts_categories_and_sources(self):
        record = {
            "round_id": "r000197",
            "n_tasks": 3,
            "draw": {
                "task_ids": ["gen:1", "dapo:2", "crys:3", "math:4"],
                "anchor_ids": ["math:4"],
            },
        }
        sources = {
            task_id: {
                "task_id": task_id,
                "category": task_id.split(":", 1)[0],
                "source_group": group,
                "source_detail": source,
                "env": "affine_math",
                "prompt": f"Prompt for {task_id}",
                "license": None,
                "answer": "answer",
            }
            for task_id, group, source in (
                ("gen:1", "gen", "generator"),
                ("dapo:2", "dapo", "DAPO pool"),
                ("crys:3", "shards", "Crystal Math"),
                ("math:4", "math", "Math pool"),
            )
        }

        result = project_round_eval(record, sources)

        self.assertEqual(result["eval_count"], 3)
        self.assertEqual(result["draw_task_count"], 4)
        self.assertEqual(result["anchor_count"], 1)
        self.assertEqual(result["category_counts"], {"crys": 1, "dapo": 1, "gen": 1})
        self.assertEqual(result["source_counts"], {"dapo": 1, "gen": 1, "shards": 1})
        self.assertNotIn("math:4", {task["task_id"] for task in result["tasks"]})

    def test_rejects_missing_prompt_source(self):
        record = {
            "round_id": "r000197",
            "n_tasks": 1,
            "draw": {"task_ids": ["gen:1"], "anchor_ids": []},
        }

        with self.assertRaisesRegex(ValueError, "No prompt source"):
            project_round_eval(record, {})

    def test_origin_winner_comparison_covers_every_non_anchor_eval_id(self):
        record = {
            "round_id": "r000197",
            "draw": {
                "task_ids": ["gen:1", "dapo:2", "math:anchor", "gen:3"],
                "anchor_ids": ["math:anchor"],
            },
            "null_outcomes": {"box-0": ["PFPF", "FFPP"]},
            "winner_outcomes": ["FPFF"],
        }
        sources = {
            task_id: {
                "task_id": task_id,
                "category": task_id.split(":", 1)[0],
                "source_group": task_id.split(":", 1)[0],
            }
            for task_id in (
                "gen:1",
                "dapo:2",
                "math:anchor",
                "gen:3",
            )
        }

        result = project_origin_winner_comparison(record, sources)

        self.assertEqual(result["status"], "available")
        self.assertEqual(result["eval_count"], 3)
        self.assertEqual(result["anchor_count"], 1)
        self.assertEqual(
            [task["task_id"] for task in result["tasks"]],
            ["gen:1", "dapo:2", "gen:3"],
        )
        self.assertEqual(result["transition_counts"], {"improved": 1, "regressed": 2})
        self.assertEqual(result["origin_passes"], 2)
        self.assertEqual(result["winner_passes"], 1)
        self.assertEqual(result["tasks"][1]["transition"], "improved")
        categories = {
            row["source_group"]: row for row in result["source_breakdown"]
        }
        self.assertEqual(categories["dapo"]["task_count"], 1)
        self.assertEqual(categories["dapo"]["improved"], 1)
        self.assertEqual(categories["gen"]["regressed"], 2)
        self.assertEqual(categories["gen"]["unchanged"], 0)

    def test_reports_absent_winner_outcomes_explicitly(self):
        record = {
            "round_id": "r000197",
            "draw": {"task_ids": ["gen:1"], "anchor_ids": []},
            "null_outcomes": {"box-0": ["P"]},
            "winner_outcomes": None,
        }

        result = project_origin_winner_comparison(record, {})

        self.assertEqual(result["status"], "no_winner_outcomes")
        self.assertEqual(result["tasks"], [])

    def test_winner_batch_category_summary_counts_unique_ids_and_unresolved_groups(self):
        prefix = ROUND_BATCH_SYSTEM_PROMPT + "\n\n"
        batch = {
            "version": "affine-batch-v3",
            "groups": [
                {"prompt": prefix + "Gen prompt", "rollouts": [{"reward": 1}, {"reward": 0}]},
                {"prompt": prefix + "Gen prompt", "rollouts": []},
                {"prompt": prefix + "Dapo prompt", "rollouts": [{"reward": 1}]},
                {"prompt": prefix + "Ambiguous prompt", "rollouts": []},
                {"prompt": prefix + "Missing prompt", "rollouts": []},
            ],
        }
        sources = {
            "gen:1": {"source_group": "gen", "prompt": "Gen prompt"},
            "dapo:2": {"source_group": "dapo", "prompt": "Dapo prompt"},
            "crys:3": {"source_group": "shards", "prompt": "Ambiguous prompt"},
            "polaris:4": {"source_group": "shards", "prompt": "Ambiguous prompt"},
        }

        result = project_winner_batch_categories(batch, sources)

        self.assertEqual(result["status"], "available")
        self.assertEqual(result["batch_group_count"], 5)
        self.assertEqual(result["matched_group_count"], 3)
        self.assertEqual(result["unique_task_count"], 2)
        self.assertEqual(result["ambiguous_group_count"], 1)
        self.assertEqual(result["unmatched_group_count"], 1)
        categories = {row["source_group"]: row for row in result["source_breakdown"]}
        self.assertEqual(categories["gen"]["task_ids"], 1)
        self.assertEqual(categories["gen"]["batch_groups"], 2)
        self.assertEqual(categories["gen"]["rollouts"], 2)
        self.assertEqual(categories["dapo"]["task_ids"], 1)


if __name__ == "__main__":
    unittest.main()
