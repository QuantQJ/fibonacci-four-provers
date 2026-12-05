import unittest
from math import gcd

from library.periods.population_inverse import population_gcd_class
from library.periods.return_population import population_factors


class PopulationInverseTests(unittest.TestCase):
    def test_full_periods_against_recurrence(self):
        # Counting every residue pair here is independent of the gcd formulas.
        for step in range(1, 10):
            small, large = population_factors(step)
            observed = {}
            for d in range(1, 2 * large + 1):
                total = 0
                for a in range(d):
                    for b in range(d):
                        x, y = a, b
                        for _ in range(step):
                            x, y = y, (x + y) % d
                        total += (x, y) == (a, b)
                observed[d] = total
            self.assertEqual(max(observed.values()), small * large)
            for count in range(small * large + 2):
                answer = population_gcd_class(step, count)
                expected = {d for d, result in observed.items() if result == count}
                actual = {d for d in observed if answer and gcd(d, answer[1]) == answer[0]}
                self.assertEqual(actual, expected, (step, count))

    def test_zero_step_and_large_counts(self):
        for count in (0, 2, 15):
            self.assertIsNone(population_gcd_class(0, count))
        self.assertEqual(population_gcd_class(0, 10**80), (10**40, 0))
        small, large = population_factors(101)
        self.assertEqual(population_gcd_class(101, small * large), (large, large))
        self.assertIsNone(population_gcd_class(101, small * large + 1))
        self.assertEqual(population_gcd_class(20, 125), (25, 275))
        for step, count in ((-1, 0), (1, -1)):
            with self.assertRaises(ValueError):
                population_gcd_class(step, count)
