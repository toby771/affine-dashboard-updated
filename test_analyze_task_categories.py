import hashlib
import json
from pathlib import Path

from analyze_task_categories import (
    SYSTEM_PROMPT,
    batch_records,
    classify,
    load_catalog,
    round_records,
)


def write_catalog(root: Path) -> None:
    (root / "miner/data").mkdir(parents=True)
    (root / "gen_task_list").mkdir(parents=True)
    reserve = root / "v2/sn120_v2/envs/reserve"
    (reserve / "shards").mkdir(parents=True)

    base_rows = [
        {"id": "math:0", "env": "affine_math", "problem": "math prompt", "answer": "0"},
        {"id": "dapo:0", "env": "dapo", "problem": "dapo prompt", "answer": "1"},
    ]
    (root / "miner/data/gate-pool-v2.jsonl").write_text(
        "".join(json.dumps(row) + "\n" for row in base_rows)
    )
    (root / "gen_task_list/gen_ids.json").write_text(
        json.dumps([{"id": "gen:0", "env": "affine_math", "problem": "generated prompt", "answer": "2"}])
    )

    shard_name = "0001-test.jsonl"
    shard_rows = [{"id": "nmv2:0", "env": "math", "problem": "shard prompt", "answer": "3"}]
    shard_bytes = ("".join(json.dumps(row) + "\n" for row in shard_rows)).encode()
    (reserve / "shards" / shard_name).write_bytes(shard_bytes)
    manifest = [
        {"shard": shard_name, "sha256": hashlib.sha256(shard_bytes).hexdigest()},
        {"withdrawn": {"count": 0}},
    ]
    (reserve / "MANIFEST.jsonl").write_text(
        "".join(json.dumps(row) + "\n" for row in manifest)
    )


def test_batch_prompts_map_to_local_categories_and_preserve_unmatched(tmp_path):
    write_catalog(tmp_path)
    catalog = load_catalog(tmp_path)
    batch = {
        "version": "affine-batch-v4",
        "stages": [
            {
                "groups": [{"prompt": "dapo prompt", "rollouts": [{"output": "x", "reward": 1.0}]}],
                "sft": [{"prompt": f"{SYSTEM_PROMPT}\n\ngenerated prompt", "output": "x"}],
            }
        ],
    }

    report = classify(batch_records(batch), catalog, "batch_prompts")

    assert report["category_counts"]["dapo"]["records"] == 1
    assert report["category_counts"]["gen"]["records"] == 1
    assert report["unmatched_records"] == 0


def test_round_draw_omits_anchors_and_classifies_ids(tmp_path):
    write_catalog(tmp_path)
    catalog = load_catalog(tmp_path)
    records, anchors = round_records(
        {"draw": {"task_ids": ["gen:0", "dapo:0", "math:0"], "anchor_ids": ["math:0"]}},
        None,
        False,
    )

    report = classify(records, catalog, "round_task_ids", anchors)

    assert report["anchors_excluded"] == 1
    assert report["category_counts"]["gen"]["records"] == 1
    assert report["category_counts"]["dapo"]["records"] == 1
