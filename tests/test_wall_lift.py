import unittest

from library.periods.count_moduli import fib_pair
from library.periods.wall_lift import square_period


def direct_period(m):
    a, b = 0, 1
    for step in range(1, m * m + 1):
        a, b = b, (a + b) % m
        if (a, b) == (0, 1):
            return step
    raise AssertionError("Fibonacci pair failed to return")


class PrimeSquarePeriodTests(unittest.TestCase):
    def test_against_direct_orbits(self):
        for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
            q = direct_period(p)
            with self.subTest(p=p, q=q):
                residue, lifted = square_period(p, q)
                self.assertEqual(residue, fib_pair(q)[0] % (p * p))
                self.assertEqual(lifted, direct_period(p * p))

    def test_one_coordinate_at_nonminimal_returns(self):
        for d in (3, 5, 9, 15, 21):
            q = direct_period(d)
            for j in range(4):
                m = d**j
                for n in (0, q, q * d, q * d * d):
                    pair = fib_pair(n, m)
                    self.assertEqual(pair == (0, 1 % m), pair[0] == 0)
        self.assertEqual(fib_pair(24, 9), (0, 1))

    def test_rejects_false_certificates(self):
        for p, q in ((2, 3), (9, 24), (1, 1), (3, 0), (3, 4), (3, 24)):
            with self.subTest(p=p, q=q), self.assertRaises(ValueError):
                square_period(p, q)
