import itertools
import math
import unittest

from library.periods.count_moduli import fib_pair
from library.sequence.lcm_indices import lcm_divides, reduced_indices


def value(indices):
    return math.lcm(*(fib_pair(i)[0] for i in indices))


class FibonacciLcmIndices(unittest.TestCase):
    def test_reduction_and_uniqueness(self):
        by_value = {}
        for size in range(5):
            for indices in itertools.combinations_with_replacement(range(14), size):
                result = reduced_indices(reversed(indices))
                self.assertEqual(value(result), value(indices))
                self.assertEqual(result, by_value.setdefault(value(indices), result))
                self.assertEqual(result, reduced_indices(result))

    def test_divisibility(self):
        lists = [subset for size in range(3)
                 for subset in itertools.combinations_with_replacement(range(14), size)]
        for xs, a in zip(lists, map(value, lists)):
            for ys, b in zip(lists, map(value, lists)):
                self.assertEqual(lcm_divides(xs, ys), b % a == 0 if a else b == 0,
                                 (xs, ys))

    def test_large_indices_and_exceptions(self):
        k = 10**100
        self.assertTrue(lcm_divides([3*k, 5*k], [6*k, 10*k]))
        self.assertFalse(lcm_divides([7*k], [6*k, 10*k]))
        self.assertEqual(reduced_indices([3, 4, 6, 8, 12]), (8, 12))
        for n, witness in [(6, 8), (12, 16)]:
            self.assertEqual(value([n]) % witness, 0)
            self.assertNotEqual(value(range(1, n)) % witness, 0)

    def test_negative_indices(self):
        for xs, ys in [([0, -1], []), ([0], [-1]), ([], [-1])]:
            with self.assertRaises(ValueError):
                lcm_divides(xs, ys)
