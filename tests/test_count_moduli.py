import unittest
from math import gcd, prod

from library.periods.count_moduli import exact_modulus_count, invert_divisor_product, invert_divisor_sum


def direct_count(a, b, n):
    x, y = a, b
    for _ in range(n):
        x, y = y, x + y
    bound = gcd(abs(x - a), abs(y - b))
    total = 0
    for d in range(1, bound + 1):
        start = a % d, b % d
        x, y = start
        for step in range(1, n + 1):
            x, y = y, (x + y) % d
            if (x, y) == start:
                total += step == n
                break
    return total


class ExactModulusCounts(unittest.TestCase):
    def test_divisor_inversion_recovers_arbitrary_factors(self):
        sums, products = {}, {}
        for n in range(1, 361):
            divisors = [d for d in range(1, n + 1) if n % d == 0]
            sums[n] = sum(d**2 + 3 for d in divisors)
            products[n] = prod(d + 1 for d in divisors)
            self.assertEqual(invert_divisor_sum(n, sums.__getitem__), n**2 + 3)
            self.assertEqual(invert_divisor_product(n, products.__getitem__), n + 1)
            self.assertEqual(invert_divisor_sum(n, lambda i: i),
                             sum(gcd(i, n) == 1 for i in range(1, n + 1)))
        with self.assertRaises(ArithmeticError):
            invert_divisor_product(2, {1: 2, 2: 3}.__getitem__)
        with self.assertRaises(ValueError):
            invert_divisor_product(1, lambda _: 0)
        with self.assertRaises(ValueError):
            invert_divisor_sum(0, lambda i: i)

    def test_matches_first_returns(self):
        for a in range(5):
            for b in range(5):
                if (a, b) == (0, 0):
                    continue
                for n in range(1, 25):
                    with self.subTest(a=a, b=b, n=n):
                        self.assertEqual(exact_modulus_count(a, b, n), direct_count(a, b, n))

    def test_classified_examples(self):
        self.assertEqual(exact_modulus_count(0, 1, 24), 10)
        self.assertEqual(exact_modulus_count(2, 1, 24), 20)
        self.assertEqual(exact_modulus_count(1, 4, 15), 1)
        self.assertEqual(exact_modulus_count(1, 5, 15), 0)
        self.assertEqual(exact_modulus_count(0, 1, 120), 874)
        self.assertEqual(exact_modulus_count(2, 1, 120), 1306)

    def test_zero_and_invalid_inputs(self):
        self.assertIsNone(exact_modulus_count(0, 0, 1))
        self.assertEqual(exact_modulus_count(0, 0, 8), 0)
        for case in [(-1, 0, 1), (1, -1, 1), (1, 1, 0)]:
            with self.assertRaises(ValueError):
                exact_modulus_count(*case)
