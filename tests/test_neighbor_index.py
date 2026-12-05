from math import isqrt
import subprocess
import sys
import unittest

from library.pell.neighbor_index import neighbor_at_index, neighbor_floor, neighbor_twos


class NeighborIndex(unittest.TestCase):
    def test_binary_evaluation_and_recovery(self):
        for c in range(1, 33):
            u, v = 0, 0
            for n in range(129):
                self.assertEqual(neighbor_at_index(c, n), (u, v))
                self.assertEqual(neighbor_floor(c, u), (n, u, v))
                next_u = (2*c + 1)*u + 2*c*(c+1)*v + c
                next_v = 2*u + 1 + (2*c+1)*v
                self.assertEqual(neighbor_floor(c, next_u - 1), (n, u, v))
                self.assertEqual(neighbor_floor(c, (u + next_u)//2), (n, u, v))
                odd, _ = neighbor_at_index(c, 2*n + 1)
                self.assertEqual(odd, c * (2*u + 1 + 2*(c+1)*v)**2)
                self.assertEqual(odd + 1, (c+1) * (2*u + 1 + 2*c*v)**2)
                u, v = next_u, next_v

    def test_independent_square_search(self):
        for c in range(1, 17):
            D = c*(c+1)
            last = (0, 0, 0)
            for height in range(1, 5001):
                quotient, rem = divmod(height*(height+1), D)
                root = isqrt(quotient)
                if rem == 0 and root**2 == quotient:
                    last = (last[0]+1, height, root)
                self.assertEqual(neighbor_floor(c, height), last)

    def test_dyadic_profiles(self):
        def valuation(n):
            e = 0
            while n % 2 == 0:
                n //= 2
                e += 1
            return e

        for c in range(1, 65):
            u, v = 0, 0
            for n in range(1, 257):
                u, v = (2*c+1)*u + 2*c*(c+1)*v + c, 2*u + 1 + (2*c+1)*v
                self.assertEqual(neighbor_twos(c, n), tuple(map(valuation, (u, u+1, v))))
        self.assertEqual(neighbor_twos(11, 3 << 10000), (20002, 0, 10000))
        for args in ((1, 0), (0, 10), (2, -1)):
            with self.assertRaises(ValueError):
                neighbor_twos(*args)

    def test_dyadic_returns_by_modular_iteration(self):
        for c in range(-8, 25):
            for k in range(11):
                modulus = 1 << k
                u, v = 0, 0
                for n in range(1, 3 * modulus + 1):
                    u, v = (((2*c+1)*u + 2*c*(c+1)*v + c) % modulus,
                            (2*u + 1 + (2*c+1)*v) % modulus)
                    self.assertEqual((u, v) == (0, 0), n % modulus == 0, (c, k, n))

    def test_large_decimal_cli_round_trip(self):
        command = [sys.executable, "-m", "library.pell.neighbor_index", "11"]
        output = subprocess.check_output(command + ["8193", "--at-index"], text=True)
        lower, upper, multiplier = output.strip().split("\t")
        self.assertEqual(len(lower), 13621)
        self.assertTrue(upper.isdecimal() and multiplier.isdecimal())
        self.assertEqual(subprocess.check_output(command + [lower], text=True).strip(), "8193")

    def test_large_index_and_endpoints(self):
        u, v = neighbor_at_index(11, 8193)
        self.assertEqual(u*(u+1), 132*v*v)
        self.assertEqual(neighbor_floor(11, u), (8193, u, v))
        self.assertEqual(neighbor_floor(11, u-1)[0], 8192)
        self.assertEqual(neighbor_floor(11, 229568340458699), (9, 229568340458699, 19981359294345))
        for fn in (neighbor_floor, neighbor_at_index):
            for args in ((0, 1), (1, -1)):
                with self.assertRaises(ValueError):
                    fn(*args)
