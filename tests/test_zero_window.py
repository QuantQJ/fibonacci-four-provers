import unittest

from library.periods.zero_window import zero_window


class ZeroWindowTests(unittest.TestCase):
    def test_agrees_with_direct_orbit(self):
        for modulus in range(1, 65):
            initial = (0, 1 % modulus)
            a, b = initial
            zeros = []
            for n in range(1, modulus**2 + 1):
                a, b = b, (a + b) % modulus
                if a == 0:
                    zeros.append(n)
                if (a, b) == initial:
                    break
            self.assertEqual((a, b), initial)
            period, rank = n, zeros[0]
            for start, length in [(0, 0), (0, period), (rank, period), (rank, 1), (1, period - 1)]:
                count = sum(start < z + offset <= start + length
                            for offset in (0, period) for z in zeros)
                for candidate in (None, rank):
                    self.assertEqual(zero_window(modulus, start, length, candidate),
                                     (rank, period, count), (modulus, start, length, candidate))

    def test_large_window_and_untrusted_ranks(self):
        self.assertEqual(zero_window(8, 6, 6 * 10**100, 6), (6, 12, 10**100))
        for params in [(8, 0, 1, 5), (8, 0, 1, 12), (1, 0, 1, 2),
                       (0, 0, 1), (8, -1, 1), (8, 0, -1), (8, 0, 1, 0)]:
            with self.subTest(params=params), self.assertRaises(ValueError):
                zero_window(*params)
