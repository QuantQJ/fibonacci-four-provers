import unittest
from math import gcd

from library.periods.odd_seeds import odd_period_moduli


def first_period(d, a, b):
    a, b = a % d, b % d
    start = (a, b)
    for step in range(1, d*d + 1):
        a, b = b, (a+b) % d
        if (a, b) == start:
            return step
    raise AssertionError("No return on the finite residue grid")


class OddSeedTests(unittest.TestCase):
    def test_all_primitive_residue_orbits(self):
        targets = range(1, 24, 2)
        computed = {n: odd_period_moduli(n) for n in targets}
        for d in range(1, 51):
            periods = {first_period(d, a, b) for a in range(d) for b in range(d)
                       if gcd(gcd(a, b), d) == 1}
            for n, (seed, moduli) in computed.items():
                with self.subTest(d=d, period=n):
                    self.assertEqual(d in moduli, n in periods)
                    self.assertEqual(first_period(d, *seed) == n, d in moduli)

    def test_witness_at_every_listed_modulus(self):
        for n in range(1, 26, 2):
            seed, moduli = odd_period_moduli(n)
            self.assertEqual(gcd(*seed), 1)
            self.assertEqual(moduli, sorted(set(moduli)))
            for d in moduli:
                self.assertEqual(first_period(d, *seed), n)
        self.assertEqual(odd_period_moduli(1), ((1, 1), [1]))
        self.assertEqual(odd_period_moduli(9), ((44, 1645), [19, 38]))

    def test_invalid_targets(self):
        for n in (-3, 0, 2, 8):
            with self.assertRaises(ValueError):
                odd_period_moduli(n)
