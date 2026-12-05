import unittest

from library.periods.period_tower import period_tower


def direct_period(modulus):
    a, b = 0, 1
    for step in range(1, modulus*modulus + 1):
        a, b = b, (a+b) % modulus
        if (a, b) == (0, 1):
            return step
    raise AssertionError(modulus)


class PeriodTowerTests(unittest.TestCase):
    def test_periods_and_cutoffs_against_orbits(self):
        for t in (2, 3, 5, 7):
            for multiplier in range(1, 13):
                d = t*t*multiplier
                base = direct_period(d)
                for j in range(5):
                    with self.subTest(d=d, t=t, level=j):
                        initial, cutoff, period = period_tower(d, t, j)
                        self.assertEqual(initial, base)
                        self.assertEqual(period, direct_period(d*t**j))
                        self.assertEqual(direct_period(d*t**cutoff), base)
                        self.assertGreater(direct_period(d*t**(cutoff+1)), base)

    def test_delayed_growth_at_large_level(self):
        self.assertEqual(period_tower(12, 2, 0), (24, 2, 24))
        self.assertEqual(period_tower(12, 2, 1000), (24, 2, 24 * 2**998))

    def test_rejects_invalid_hypotheses(self):
        for d, t, j in ((1, 2, 0), (6, 2, 1), (16, 4, 1), (4, 1, 1),
                        (4, 0, 1), (4, 2, -1)):
            with self.subTest(d=d, t=t, j=j), self.assertRaises(ValueError):
                period_tower(d, t, j)
