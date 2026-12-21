"""Independent finite checks for the agreement bounds. Run with python3 test_check.py."""
import unittest
from collections import defaultdict
from itertools import product

from check import endpoints, quotas


class SmallCases(unittest.TestCase):
    def test_all_binary_traces_through_four_tasks(self):
        cases = 0
        for n in range(1, 5):
            for h in range(n + 1):
                # Any historical vector can be brought to this order by permuting rows.
                old = [True] * h + [False] * (n - h)
                possible = defaultdict(set)
                for bits in product((0, 1), repeat=3*n):
                    rows = [bits[i:i+3] for i in range(0, 3*n, 3)]
                    totals = tuple(map(sum, zip(*rows)))
                    union = sum(any(row) for row in rows)
                    unanimous = sum(len(set(row)) == 1 for row in rows)
                    agree = sum(all(bit == b for bit in row) for row, b in zip(rows, old))
                    possible[totals, union, unanimous].add(agree)
                for target, scores in possible.items():
                    self.assertEqual(endpoints(old, target)[-2:], (min(scores), max(scores)))
                    cases += 1
        self.assertEqual(cases, 1829)

    def test_contradictory_totals_rejected(self):
        with self.assertRaises(ValueError):
            endpoints([True, False], ((2, 2, 2), 1, 2))

    def test_unresolved_rounding_tie_rejected(self):
        with self.assertRaises(ValueError):
            quotas({"A": 1, "B": 1}, 1)


if __name__ == "__main__":
    unittest.main()
