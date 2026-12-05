import unittest
from collections import defaultdict
from itertools import combinations

from library.zeckendorf.prefix_interval import count_with_prefix, prefix_interval, select_with_prefix


class PrefixIntervalTests(unittest.TestCase):
    def test_every_prefix_through_index_thirteen(self):
        weights = [0, 1]
        for _ in range(12):
            weights.append(weights[-1] + weights[-2])
        groups = defaultdict(set)
        by_weight = defaultdict(list)
        for length in range(1, 7):
            for digits in combinations(range(13, 1, -1), length):
                if any(a == b + 1 for a, b in zip(digits, digits[1:])):
                    continue
                value = sum(weights[i] for i in digits)
                for k in range(1, length + 1):
                    groups[digits[:k]].add(value)
                    by_weight[digits[:k], length].append(value)
        for prefix, values in groups.items():
            self.assertEqual(set(range(*prefix_interval(prefix))), values, prefix)

            for weight in range(8):
                expected = sorted(by_weight[prefix, weight])
                self.assertEqual(count_with_prefix(prefix, weight), len(expected))
                actual = [select_with_prefix(prefix, weight, r) for r in range(len(expected) + 1)]
                self.assertEqual(actual, expected + [None], (prefix, weight))

    def test_rank_boundaries(self):
        self.assertEqual([select_with_prefix([11, 6], 3, r) for r in range(3)], [98, 99, 100])
        self.assertIsNone(select_with_prefix([11, 6], 3, -1))
        self.assertEqual(count_with_prefix([1000], 2), 997)
        start, _ = prefix_interval([1000])
        self.assertEqual(select_with_prefix([1000], 2, 0), start + 1)
        self.assertEqual(select_with_prefix([2], 1, 0), 1)
        self.assertEqual(count_with_prefix([2], 2), 0)

    def test_boundaries_and_large_index(self):
        self.assertEqual(prefix_interval([11, 6]), (97, 102))
        self.assertEqual(prefix_interval([2]), (1, 2))
        start, stop = prefix_interval([1000, 6])
        self.assertGreater(start, 2**600)
        self.assertEqual(stop - start, 5)

    def test_invalid_prefixes(self):
        for prefix in ([], [1], [0], [5, 4], [5, 5], [2, 6]):
            with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                prefix_interval(prefix)
