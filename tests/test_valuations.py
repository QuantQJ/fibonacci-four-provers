import unittest

from library.sequence.valuations import fibonacci_lucas_orders, prime_power_rank, primitive_divisor_certificate


def direct_order(p, x):
    exponent = 0
    while x % p == 0:
        exponent += 1
        x //= p
    return exponent


class FibonacciLucasValuations(unittest.TestCase):
    def test_matches_integer_recurrence(self):
        for p, rank in ((2, 3), (3, 4), (5, 5), (7, 8), (11, 10), (13, 7), (17, 9), (29, 14)):
            f, g = 1, 1
            for n in range(1, 501):
                lucas = 2 * g - f
                self.assertEqual(fibonacci_lucas_orders(p, rank, n),
                                 (direct_order(p, f), direct_order(p, lucas)), (p, n))
                f, g = g, f + g

    def test_large_indices(self):
        self.assertEqual(fibonacci_lucas_orders(7, 8, 8 * 7**100), (101, 0))
        self.assertEqual(fibonacci_lucas_orders(7, 8, 4 * 7**100), (0, 101))
        self.assertEqual(fibonacci_lucas_orders(2, 3, 3 * 2**100), (102, 1))
        self.assertEqual(fibonacci_lucas_orders(5, 5, 5**125), (125, 0))

    def test_prime_power_ranks_against_first_zero(self):
        for p, r in ((2, 3), (3, 4), (5, 5), (7, 8), (11, 10), (13, 7)):
            for e in range(1, 5):
                modulus = p**e
                f, g = 1, 1
                rank = prime_power_rank(p, r, e)
                for n in range(1, rank):
                    self.assertNotEqual(f, 0, (p, e, n))
                    f, g = g, (f + g) % modulus
                self.assertEqual(f, 0, (p, e, rank))
        self.assertEqual([prime_power_rank(2, 3, e) for e in range(1, 7)], [3, 6, 6, 12, 24, 48])
        for values in ((2, 3, 0), (2, 6, 3), (9, 12, 1)):
            with self.subTest(values=values), self.assertRaises(ValueError):
                prime_power_rank(*values)

    def test_primitive_divisor_certificate(self):
        self.assertEqual(primitive_divisor_certificate(199, 22), [(22, 0), (11, 89), (2, 1)])
        self.assertEqual(primitive_divisor_certificate(17, 9), [(9, 0), (3, 2)])
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
            f, g = 0, 1
            first = None
            for n in range(1, 101):
                f, g = g, (f + g) % p
                if f == 0 and first is None:
                    first = n
                    self.assertEqual(primitive_divisor_certificate(p, n)[0], (n, 0))
                else:
                    with self.assertRaises(ValueError, msg=(p, n)):
                        primitive_divisor_certificate(p, n)

    def test_rejects_invalid_parameters_and_false_ranks(self):
        for values in ((2, 6, 3), (9, 12, 12), (7, 0, 8), (7, 8, 0), (7, 4, 8), (7, 16, 8)):
            with self.subTest(values=values), self.assertRaises(ValueError):
                fibonacci_lucas_orders(*values)
