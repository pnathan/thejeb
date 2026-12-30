"""Regression checks for the index contract. No local Lean installation required."""
import json
import unittest
from unittest.mock import patch

import build


def rows(*nodes):
    return '\n'.join(map(json.dumps, [{"imported": "Ste"}, *nodes]))


def theorem(name, **kw):
    return dict(dict(id=name, module="Ste", kind="theorem", line=0, end=0,
                     body=[], statement=[], axioms=[]), **kw)


@patch("build.subprocess.check_output", return_value="lean/Ste.lean\n")
class RecordsTest(unittest.TestCase):
    def test_import_coverage(self, git):
        git.return_value += "lean/Ste/Orphan.lean\n"
        with self.assertRaisesRegex(ValueError, "Orphan"):
            build.records(rows())

    def test_project_edge_must_resolve(self, git):
        with self.assertRaisesRegex(ValueError, "missing"):
            build.records(rows(theorem("a", body=["missing"])))

    def test_statement_and_body_remain_separate(self, git):
        _, graph = build.records(rows(theorem("a", body=["b", "b"], statement=["c"]),
                                      theorem("b"), theorem("c")))
        self.assertEqual(graph["a"]["body"], ["b"])
        self.assertEqual(graph["a"]["statement"], ["c"])

    def test_identical_generated_helpers_share_a_node(self, git):
        helper = theorem("a.eq_1")
        raw = rows({"imported": "Ste.Other"}, helper, dict(helper, module="Ste.Other"))
        _, graph = build.records(raw)
        self.assertEqual(graph["a.eq_1"]["modules"], ["Ste", "Ste.Other"])
        with self.assertRaisesRegex(ValueError, "Conflicting"):
            build.records(rows(helper, dict(helper, body=["x"])))


if __name__ == "__main__":
    unittest.main()
