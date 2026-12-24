import itertools
import json
import tempfile
import unittest
from fractions import Fraction as F
from pathlib import Path
from casebook import Case, FIELDS, ROOT, certificate, evaluate, load_cases, parse_case, report

class CasebookTest(unittest.TestCase):
    def test_snapshot_and_expected_outcomes(self):
        cases = load_cases(ROOT / "casebook/interventions.json")
        expected = {
            "baseline": (-1, None),
            "path1_plus_one": (0, (4, 2)),
            "path2_plus_one": (-1, None),
            "resistance_plus_one": (0, (3, 2)),
            "combined": (1, (4, 1)),
            "path1_closed": (-4, None),
            "zero_boundary": (0, (0, 0)),
            "fractional": (0, (F(7, 2), 2)),
        }
        self.assertEqual({c.name: evaluate(c)[3:] for c in cases}, expected)
        self.assertEqual(report(cases), (ROOT / "casebook/results.md").read_text())
        self.assertEqual(certificate(cases), (ROOT / "Examples/InterventionCasebook.lean").read_text())

    def test_integer_grid_against_direct_constraints(self):
        # Independent finite enumeration: no min-based criterion in the oracle.
        # This is a regression check, not a proof over all real inputs.
        for a1, a2, C1, C2, d in itertools.product(range(5), repeat=5):
            c = Case("grid", *map(F, (a1, a2, C1, C2, 0, d)))
            _, _, _, _, q = evaluate(c)
            def admissible(x, y):
                return (0 <= x <= C1 and 0 <= y <= C2
                        and a1 - x >= 0 and a2 - y >= 0
                        and -d + x + y >= 0 and x + y <= d)
            exists = any(admissible(x, y) for x, y in itertools.product(range(5), repeat=2))
            self.assertEqual(q is not None, exists, c)
            if q is not None:
                self.assertTrue(admissible(*q), c)
                self.assertEqual(sum(q), d)

    def test_fractional_exactness(self):
        c = Case("decimal", F("0.1"), F("0.2"), F("0.1"), F("0.2"), F(0), F("0.3"))
        self.assertEqual(evaluate(c)[3:], (F(0), (F("0.1"), F("0.2"))))

    def test_invalid_case(self):
        raw = dict(id="valid", **{k: "0" for k in FIELDS})
        for patch in ({"a1": -1}, {"a1": "-1"}, {"C1": "1/0"}, {"D": 0.1},
                      {"R": "1"}, {"id": "bad\nname"}, {"a2": "NaN"}, {"extra": "0"}):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                parse_case(dict(raw, **patch))
        with self.assertRaises(ValueError):
            parse_case({"id": "missing"})

    def test_invalid_document(self):
        raw = dict(id="valid", **{k: "0" for k in FIELDS})
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.json"
            for doc in ({"unit": "N", "cases": [raw]}, {"unit": "kN", "cases": []},
                        {"unit": "kN", "cases": [raw, raw]}):
                path.write_text(json.dumps(doc))
                with self.assertRaises(ValueError):
                    load_cases(path)
            path.write_text('{"unit":"N","unit":"kN","cases":[]}')
            with self.assertRaises(ValueError):
                load_cases(path)

if __name__ == "__main__":
    unittest.main()
