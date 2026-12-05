import subprocess
import sys
import unittest
from bisect import bisect_left

from library.pell.dyadic_orbit import (decode_multiplier, index_fiber, lower_from_multiplier,
                                      lower_trace_period, lower_window_fiber, multiplier_fiber, on_dyadic_orbit,
                                      period_parameters, period_precisions)


def recurrence_cycle(c, modulus):
    u, v = 0, 0
    for _ in range(modulus):
        yield u, v
        u, v = (((2*c + 1)*u + 2*c*(c + 1)*v + c) % modulus,
                (2*u + 1 + (2*c + 1)*v) % modulus)


class DyadicOrbitTests(unittest.TestCase):
    def test_decode_complete_cycles(self):
        for c in range(-5, 9):
            for k in range(10):
                modulus = 1 << k
                for n, (u, v) in enumerate(recurrence_cycle(c, modulus)):
                    self.assertEqual(decode_multiplier(c, k, v - modulus), (n, u))
                    self.assertTrue(on_dyadic_orbit(c, k, u, v))

    def test_coordinate_lift_against_recurrence(self):
        for c in range(-8, 9):
            for k in range(11):
                modulus = 1 << k
                for u, y in recurrence_cycle(c, modulus):
                    self.assertEqual(lower_from_multiplier(c, k, y - modulus), u)

    def test_coordinate_lift_at_high_precision(self):
        # Manufacture an exact norm solution by the addition law at index three.
        c = -(1 << 2052) + 123
        t = 2 * c + 1
        y = 4 * t * t - 1
        lower = (4 * t**3 - 3 * t - 1) // 2
        for k in (1, 63, 64, 65, 511, 512, 513, 4095, 4096, 4097):
            self.assertEqual(lower_from_multiplier(c, k, y), lower % (1 << k))
            self.assertEqual(lower_from_multiplier(c, k, -y), lower % (1 << k))

    def test_all_residue_pairs(self):
        for c in range(-5, 9):
            for k in range(7):
                modulus = 1 << k
                orbit = set(recurrence_cycle(c, modulus))
                for x in range(modulus):
                    for y in range(modulus):
                        self.assertEqual(on_dyadic_orbit(c, k, x, y), (x, y) in orbit)

    def test_large_modular_power(self):
        # Independent binary multiplication of (2c+1) + sqrt((2c+1)^2-1).
        c = -(1 << 240) + 57
        k = 257
        modulus = 1 << (k + 1)
        n = (1 << 255) + (1 << 149) + 53
        x, y, a, b = 1, 0, 2*c + 1, 1
        d = (a*a - 1) % modulus
        for i in range(n.bit_length()):
            if n & (1 << i):
                x, y = (a*x + d*b*y) % modulus, (a*y + b*x) % modulus
            a, b = (a*a + d*b*b) % modulus, 2*a*b % modulus
        u = (x - 1) // 2
        self.assertEqual(decode_multiplier(c, k, y), (n, u))
        self.assertTrue(on_dyadic_orbit(c, k, u, y))
        self.assertFalse(on_dyadic_orbit(c, k, -1-u, y))

    def test_fibers_against_complete_cycles(self):
        for c in range(-12, 13):
            for k in range(11):
                modulus = 1 << k
                observed = [set() for _ in range(modulus)]
                for x, y in recurrence_cycle(c, modulus):
                    observed[x].add(y)
                for x, expected in enumerate(observed):
                    fiber = multiplier_fiber(c, k, x - modulus)
                    self.assertEqual(fiber.modulus, modulus)
                    self.assertEqual(modulus % fiber.stride, 0)
                    self.assertLessEqual(len(fiber.residues), 2)
                    self.assertEqual(fiber.count, len(expected))
                    actual = {y for residue in fiber.residues
                              for y in range(residue, modulus, fiber.stride)}
                    self.assertEqual(actual, expected)

    def test_fiber_at_large_moduli(self):
        # The two roots for y=3 are +3 and -3 modulo 2**(k-3) when c=11.
        for k in (15, 64, 255, 256, 257, 4097):
            x = lower_from_multiplier(11, k, 3)
            fiber = multiplier_fiber(11, k, x)
            stride = 1 << (k - 3)
            self.assertEqual((fiber.count, fiber.stride, fiber.residues),
                             (16, stride, (3, stride - 3)))
        # D vanishes at c=0 and c=-1. The parity condition still distinguishes them.
        modulus = 1 << 4097
        self.assertEqual(multiplier_fiber(0, 4097, 0).count, modulus)
        self.assertEqual(multiplier_fiber(0, 4097, 1).count, 0)
        self.assertEqual(multiplier_fiber(-1, 4097, 0).count, modulus // 2)
        self.assertEqual(multiplier_fiber(-1, 4097, -1).residues, (1,))

    def test_index_classes_and_first_hits_against_complete_cycles(self):
        for c in range(-8, 9):
            for k in range(8):
                modulus = 1 << k
                visits = [[] for _ in range(modulus)]
                for n, (x, _) in enumerate(recurrence_cycle(c, modulus)):
                    visits[x].append(n)
                for x, indices in enumerate(visits):
                    fiber = index_fiber(c, k, x - modulus)
                    actual = sorted(n for r in fiber.residues
                                    for n in range(r, modulus, fiber.stride))
                    self.assertEqual(actual, indices)
                    self.assertEqual(fiber.count, len(indices))
                    # Search an independent two-cycle visit list at every starting phase.
                    extended = indices + [modulus + n for n in indices]
                    for start in range(modulus + 1):
                        expected = extended[bisect_left(extended, start)] if indices else None
                        self.assertEqual(fiber.first_at_or_after(start), expected)

    def test_high_precision_index_classes(self):
        # At c=11 the lower coordinate of index three is (T_3(23)-1)/2.
        x = (4 * 23**3 - 3 * 23 - 1) // 2
        start = (1 << 8201) + 4
        for k in (64, 257, 4097):
            stride = 1 << (k - 3)
            fiber = index_fiber(11, k, x)
            self.assertEqual((fiber.stride, fiber.residues), (stride, (3, stride - 3)))
            self.assertEqual(fiber.first_at_or_after(start), start - 4 + stride - 3)
        with self.assertRaises(ValueError):
            index_fiber(11, 8, x).first_at_or_after(-1)
        with self.assertRaises(ValueError):
            index_fiber(11, -1, x)

    def test_consecutive_lower_observations(self):
        for c in range(-8, 9):
            for k in range(7):
                modulus = 1 << k
                lower = [x for x, _ in recurrence_cycle(c, modulus)]
                visits = {}
                for n, window in enumerate(zip(lower, lower[1:] + lower[:1])):
                    visits.setdefault(window, []).append(n)
                period = lower_trace_period(c, k)
                self.assertEqual(period, len(visits))
                for x in range(modulus):
                    for z in range(modulus):
                        found = lower_window_fiber(c, k, x - modulus, z + modulus)
                        self.assertEqual(found.stride, period)
                        actual = [n for r in found.residues for n in range(r, modulus, period)]
                        self.assertEqual(actual, visits.get((x, z), []))

    def test_large_lower_windows(self):
        c = 11
        a = 2 * c + 1
        x = (4*a**3 - 3*a - 1) // 2
        z = (8*a**4 - 8*a*a) // 2
        for k in (64, 257, 4097):
            period = 1 << (k - 3)
            fiber = lower_window_fiber(c, k, x, z)
            self.assertEqual((fiber.stride, fiber.residues, fiber.count), (period, (3,), 8))
            self.assertEqual(fiber.first_at_or_after(4), period + 3)
            self.assertEqual(lower_window_fiber(c, k, x, z + 1).count, 0)
        with self.assertRaises(ValueError):
            lower_trace_period(c, -1)

    def test_period_lifts_against_chebyshev_windows(self):
        def window(c, k, n):
            # T_n(2c+1) = 2*u_n+1. Keep one extra bit before dividing by two.
            modulus = 2 << k
            a = 2*c + 1
            x, y = 1, a % modulus
            for bit in bin(n)[2:]:
                middle = (2*x*y - a) % modulus
                if bit == "0":
                    x, y = (2*x*x - 1) % modulus, middle
                else:
                    x, y = middle, (2*y*y - 1) % modulus
            return (x - 1) // 2, (y - 1) // 2

        # At the least dyadic period the whole window returns. Its half must fail.
        for c in (0, -1, 11, -17, (1 << 70) - 1, -(1 << 70)):
            for k in (0, 1, 2, 7, 69, 70, 71, 72, 73, 257, 1025):
                p = lower_trace_period(c, k)
                q = lower_trace_period(c, k + 1)
                self.assertIn(q, (p, 2*p))
                m = (1 << (k//2)) + 7
                initial = window(c, k, m)
                self.assertEqual(window(c, k, m + p), initial)
                if p > 1:
                    self.assertNotEqual(window(c, k, m + p//2), initial)

    def test_period_query(self):
        query = [sys.executable, "-m", "library.pell.dyadic_orbit", "11", "8"]
        self.assertEqual(subprocess.check_output(query + ["--period"], text=True), "32\n")
        self.assertEqual(subprocess.check_output(query + ["16", "--following", "235",
                                                          "--next-from", "100"], text=True), "130\n")
        for extra in ([], ["16", "--period"], ["--period", "--following", "235"]):
            self.assertEqual(subprocess.run(query + extra, capture_output=True).returncode, 2)

    def test_period_preimages_against_complete_orbits(self):
        for c in range(-18, 19):
            observed = []
            for k in range(10):
                lower = [x for x, _ in recurrence_cycle(c, 1 << k)]
                windows = list(zip(lower, lower[1:] + lower[:1]))
                first_return = (windows[1:] + windows[:1]).index(windows[0]) + 1
                observed.append(first_return)
            for target in (1, 2, 3, 4, 6, 8, 16, 32, 64, 128, 256, 512):
                interval = period_precisions(c, target)
                for k, actual in enumerate(observed):
                    matches = (interval is not None and k >= interval[0] and
                               (interval[1] is None or k <= interval[1]))
                    self.assertEqual(matches, actual == target, (c, k, target))

    def test_period_preimage_boundaries(self):
        self.assertEqual(period_precisions(0, 1), (0, None))
        self.assertIsNone(period_precisions(0, 2))
        self.assertEqual(period_precisions(-1, 1), (0, 0))
        self.assertEqual(period_precisions(-1, 2), (1, None))
        self.assertIsNone(period_precisions(-1, 4))
        c = -(1 << 4097)
        self.assertEqual(period_precisions(c, 1), (0, 4097))
        self.assertEqual(period_precisions(c, 2), (4098, 4099))
        self.assertEqual(period_precisions(c, 1 << 8000), (12098, 12098))
        self.assertEqual(period_precisions((1 << 4097) - 1, 2), (1, 4099))
        self.assertIsNone(period_precisions(c, 6))
        with self.assertRaises(ValueError):
            period_precisions(c, 0)

    def test_precision_query_output(self):
        query = [sys.executable, "-m", "library.pell.dyadic_orbit"]
        for c, target, expected in [(16, 2, "5 <= k <= 6"), (16, 4, "k = 7"),
                                    (-1, 2, "k >= 1"), (11, 3, "No matching precision")]:
            self.assertEqual(subprocess.check_output(query + [str(c), str(target), "--precisions"],
                                                     text=True).strip(), expected)

    def test_parameter_classes_against_direct_orbits(self):
        for k in range(10):
            modulus = 1 << k
            expected = {}
            for c in range(modulus):
                lower = [x for x, _ in recurrence_cycle(c, modulus)]
                windows = list(zip(lower, lower[1:] + lower[:1]))
                first = (windows[1:] + windows[:1]).index(windows[0]) + 1
                expected.setdefault(first, []).append(c)
            for target in {1, 2, 3, 4, 6, 16, modulus + 1} | set(expected):
                fiber = period_parameters(k, target)
                actual = [c for c in range(modulus) if c % fiber.stride in fiber.residues]
                self.assertEqual(actual, expected.get(target, []), (k, target))
                self.assertEqual(fiber.count, len(actual))

    def test_parameter_histogram_and_large_moduli(self):
        counts = {p: period_parameters(8, p).count for p in (1, 2, 4, 8, 16, 32, 64)}
        self.assertEqual(counts, {1: 1, 2: 7, 4: 8, 8: 16, 16: 32, 32: 64, 64: 128})
        k, target = 4097, 1 << 2000
        fiber = period_parameters(k, target)
        self.assertEqual(fiber.stride, 1 << 2097)
        self.assertEqual(fiber.residues, ((1 << 2096) - 1, 1 << 2096))
        self.assertEqual(fiber.count, 2 * target)
        self.assertEqual(period_parameters(k, 2).count, 7)
        for bad in [(-1, 2), (0, 0)]:
            with self.assertRaises(ValueError):
                period_parameters(*bad)

    def test_parameter_query_output(self):
        query = [sys.executable, "-m", "library.pell.dyadic_orbit", "--parameters"]
        self.assertEqual(subprocess.check_output(query + ["8", "16"], text=True),
                         "32 parameters modulo 256\nResidues modulo 16: 7, 8\n")
        self.assertEqual(subprocess.check_output(query + ["0", "2"], text=True),
                         "0 parameters modulo 1\n")
        self.assertEqual(subprocess.run(query + ["8", "16", "1"], capture_output=True).returncode, 2)

    def test_negative_exponent(self):
        with self.assertRaises(ValueError):
            decode_multiplier(1, -1, 0)
        with self.assertRaises(ValueError):
            on_dyadic_orbit(1, -1, 0, 0)
        with self.assertRaises(ValueError):
            lower_from_multiplier(1, -1, 0)
        with self.assertRaises(ValueError):
            multiplier_fiber(1, -1, 0)
