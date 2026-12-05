import math
import unittest
from collections import Counter

from library.periods.prime_seeds import prime_seed_census


def cycle_counts(p):
    """Partition all p squared states by direct iteration of the recurrence."""
    unseen = {(a, b) for a in range(p) for b in range(p)}
    counts = Counter()
    while unseen:
        start = next(iter(unseen))
        a, b = start
        length = 0
        while (a, b) in unseen:
            unseen.remove((a, b))
            a, b = b, (a+b) % p
            length += 1
        assert (a, b) == start
        counts[length] += length
    return counts


class PrimeSeedCensus(unittest.TestCase):
    def test_all_prime_moduli_through_97(self):
        for p in range(2, 98):
            if all(p % k for k in range(2, math.isqrt(p) + 1)):
                with self.subTest(p=p):
                    counts = prime_seed_census(p)
                    self.assertEqual(counts, cycle_counts(p))
                    self.assertEqual(sum(counts.values()), p*p)

    def test_distinct_period_patterns(self):
        for p, expected in [(2, {1: 1, 3: 3}), (5, {1: 1, 4: 4, 20: 20}),
                            (11, {1: 1, 5: 10, 10: 110}), (41, {1: 1, 40: 1680})]:
            self.assertEqual(prime_seed_census(p), expected)

    def test_requires_prime(self):
        for p in [-5, 0, 1, 4, 25, 49, 91]:
            with self.assertRaises(ValueError):
                prime_seed_census(p)
