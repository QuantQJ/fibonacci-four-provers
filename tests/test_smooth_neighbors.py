from math import isqrt
import unittest

from library.pell.smooth_neighbors import index_ceiling, smooth_neighbors


class SmoothNeighbors(unittest.TestCase):
    def test_against_direct_integer_square_search(self):
        height = 50000
        primes = (2, 3, 5, 7, 11, 13)
        # Independent support oracle: build numbers by multiplication of primes.
        all_smooth = {}
        for mask in range(1 << len(primes)):
            support = tuple(p for j, p in enumerate(primes) if mask & (1 << j))
            values = {1}
            for p in support:
                for value in tuple(values):
                    while value <= (height + 1) // p:
                        value *= p
                        values.add(value)
            all_smooth[support] = values
        for c in range(1, 31):
            sols = []
            D = c * (c + 1)
            for u in range(1, height + 1):
                q, r = divmod(u * (u + 1), D)
                if r == 0 and isqrt(q)**2 == q:
                    sols.append((len(sols) + 1, u, isqrt(q)))
            for support, values in all_smooth.items():
                expected = [row for row in sols if row[1] in values and row[1] + 1 in values]
                self.assertEqual(list(smooth_neighbors(c, height, support)), expected, (c, support))

    def test_boundaries_and_index_nine(self):
        for c in (1, 2, 11, 50):
            for n in range(15):
                power = (4*c + 1)**n
                h = (power - 1) // 4
                self.assertEqual(index_ceiling(c, h), n)
                if n:
                    self.assertEqual(index_ceiling(c, h - 1), n - 1)
        u = 229568340458699
        support = (2, 3, 5, 11, 37, 47, 71, 179, 181)
        row = (9, u, 19981359294345)
        self.assertIn(row, smooth_neighbors(11, u, support))
        self.assertNotIn(row, smooth_neighbors(11, u - 1, support))
        self.assertNotIn(row, smooth_neighbors(11, u, support[:-1]))
        self.assertEqual(list(smooth_neighbors(1, 1, [2, 2])), [(1, 1, 1)])
        self.assertEqual(list(smooth_neighbors(1, 0, [])), [])
        for args in ((0, 2, []), (1, -1, []), (2, 10, [1]), (1, 10, [9])):
            with self.assertRaises(ValueError):
                list(smooth_neighbors(*args))
