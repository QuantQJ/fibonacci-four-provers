import unittest
from collections import Counter

from library.periods.return_population import (
    exact_population, excluded_population, return_lift_multiplier, return_population,
)


def orbit_populations(modulus):
    remaining = {(a, b) for a in range(modulus) for b in range(modulus)}
    counts = Counter()
    while remaining:
        start = next(iter(remaining))
        a, b = start
        length = 0
        while (a, b) in remaining:
            remaining.remove((a, b))
            a, b = b, (a + b) % modulus
            length += 1
        assert (a, b) == start
        counts[length] += length
    return counts


class ReturnPopulationTests(unittest.TestCase):
    def test_against_all_orbits(self):
        for modulus in range(1, 25):
            populations = orbit_populations(modulus)
            for step in range(max(60, max(populations)) + 1):
                with self.subTest(modulus=modulus, step=step):
                    returning = sum(size for period, size in populations.items() if step % period == 0)
                    self.assertEqual(return_population(modulus, step), returning)
                    if step:
                        self.assertEqual(exact_population(modulus, step), populations[step])

    def test_nine_and_large_steps(self):
        self.assertEqual(return_population(38, 9), 76)
        self.assertEqual(exact_population(38, 9), 72)
        populations = orbit_populations(38)
        for step in (10**100, 10**100 + 1, 10**100 + 2, 10**100 + 5):
            expected = sum(size for period, size in populations.items() if step % period == 0)
            self.assertEqual(return_population(38, step), expected)

    def test_arbitrary_exclusions_against_orbits(self):
        for modulus in [*range(1, 16), 44]:
            populations = orbit_populations(modulus)
            for step in (0, 1, 8, 15, 24, 30):
                for cuts in ([], [0], [step], [6, 10, 15], [4, 8, 4], [17, 29]):
                    with self.subTest(modulus=modulus, step=step, cuts=cuts):
                        expected = sum(size for period, size in populations.items()
                                       if step % period == 0 and all(cut % period for cut in cuts))
                        self.assertEqual(excluded_population(modulus, step, cuts), expected)

    def test_lifts_against_orbits(self):
        orbits = {m: orbit_populations(m) for m in range(1, 49)}
        for modulus in range(1, 9):
            for factor in range(1, 7):
                for step in (0, 1, 3, 9, 20, 24, 10**60 + 1):
                    with self.subTest(modulus=modulus, factor=factor, step=step):
                        def fixed(m):
                            return sum(size for p, size in orbits[m].items() if step % p == 0)
                        ratio = return_lift_multiplier(modulus, step, factor)
                        self.assertEqual(fixed(modulus) * ratio, fixed(modulus * factor))

    def test_invalid_inputs(self):
        for modulus, step, factor in ((0, 8, 1), (12, 8, 0), (3, -1, 2)):
            with self.assertRaises(ValueError):
                return_lift_multiplier(modulus, step, factor)
        with self.assertRaises(ValueError):
            excluded_population(12, 8, [0, -1])
        for modulus, step in [(0, 4), (-2, 5), (1, -1)]:
            with self.assertRaises(ValueError):
                return_population(modulus, step)
        for modulus, period in [(2, 0), (2, -1), (0, 1)]:
            with self.assertRaises(ValueError):
                exact_population(modulus, period)
