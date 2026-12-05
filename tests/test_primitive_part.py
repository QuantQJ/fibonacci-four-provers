import unittest
from collections import Counter
from unittest.mock import patch
from fractions import Fraction
from math import gcd, lcm, prod

from library.periods.count_moduli import fib_pair, prime_powers
from library.sequence.primitive_part import (
    _strip_common, binet_correction_bounds, cofactor_quotient, count_matching_strides, distinct_stride_parts, least_stride_containing,
    least_stride_matching, least_stride_with_part, lucas_primitive_part,
    moebius_quotient, primitive_part, stride_at_rank, stride_class_rank, stride_class_size,
    stride_class_moment, stride_inclusion_obstruction, stride_match_probability, stride_profile,
)


def direct_stride_parts(limit):
    """Remove factors shared with every earlier sample, without using the cut rule."""
    fibonacci = [0, 1]
    for _ in range(2, limit + 1):
        fibonacci.append(fibonacci[-1] + fibonacci[-2])
    for target in range(1, limit + 1):
        parts = {}
        for stride in range(1, target + 1):
            if target % stride:
                continue
            part = fibonacci[target]
            for index in range(stride, target, stride):
                common = gcd(part, fibonacci[index])
                while common > 1:
                    part //= common
                    common = gcd(part, common)
                if part == 1:
                    break
            parts[stride] = part
        yield target, parts


class PrimitivePart(unittest.TestCase):
    def test_sampled_primitive_part_against_all_earlier_samples(self):
        fibonacci = [0, 1]
        for _ in range(16 * 35):
            fibonacci.append(sum(fibonacci[-2:]))
        exceptions = []
        for stride in range(1, 17):
            earlier = 1
            for position in range(1, 36):
                term = fibonacci[stride * position]
                # A prime dividing an earlier sample occurs to exponent at most
                # term.bit_length() in this term.
                common = gcd(earlier, term)
                expected = term // gcd(term, pow(common, term.bit_length(), term))
                self.assertEqual(primitive_part(position, stride=stride), expected,
                                 (stride, position))
                if expected == 1:
                    exceptions.append((stride, position))
                earlier = lcm(earlier, term)
        self.assertEqual(exceptions, [(1, 1), (1, 2), (1, 6), (1, 12),
                                      (2, 1), (2, 6), (3, 2)])
        for invalid in (0, -1):
            with self.assertRaises(ValueError):
                primitive_part(5, stride=invalid)

    def test_stride_profile_against_every_earlier_term(self):
        fib = [0, 1]
        for _ in range(180):
            fib.append(fib[-1] + fib[-2])
        for target in range(1, 181):
            expected = []
            for stride in range(1, target + 1):
                if target % stride:
                    continue
                earlier = lcm(*(fib[j] for j in range(stride, target, stride)))
                term = fib[target]
                shared = gcd(term, earlier)
                part = term // gcd(term, pow(shared, term.bit_length(), term))
                expected.append((stride, target // stride, part))
            rows = stride_profile(target)
            self.assertEqual(rows, expected, target)
            parts = {position: part for _, position, part in rows}
            for n, left in parts.items():
                for m, right in parts.items():
                    self.assertEqual(gcd(left, right), parts[lcm(n, m)], (target, n, m))
        for invalid in (0, -1):
            with self.assertRaises(ValueError):
                stride_profile(invalid)

    def test_distinct_stride_parts(self):
        for target, parts in direct_stride_parts(1500):
            by_support = {}
            for stride, part in parts.items():
                support = frozenset(p for p, _ in prime_powers(target // stride))
                self.assertEqual(by_support.setdefault(support, part), part)
            multiplicities = Counter(by_support.values())
            self.assertEqual(distinct_stride_parts(target), len(multiplicities), target)
            self.assertLessEqual(max(multiplicities.values()), 2, target)
        for target in (0, -1):
            with self.assertRaises(ValueError):
                distinct_stride_parts(target)
        with patch("library.sequence.primitive_part.fib_pair", side_effect=AssertionError("index-only count")):
            for target, expected in ((1, 1), (7, 1), (4, 1), (14, 2), (18, 3),
                                     (12, 4), (24, 4), (36, 4), (30, 6), (60, 7),
                                     (2**140 * 3**90 * 5**40, 8)):
                self.assertEqual(distinct_stride_parts(target), expected, target)

    def test_inverse_stride(self):
        for target, parts in direct_stride_parts(180):
            values = set(parts.values())
            # Include every integer through F_N+1 at the small targets, and all
            # image values plus small divisors and nondivisors at the others.
            limit = parts[target] + 1 if target <= 20 else 64
            candidates = values | set(range(1, limit + 1))
            for value in candidates:
                multiples = [s for s, part in parts.items() if part % value == 0]
                hits = [s for s, part in parts.items() if part == value]
                base = least_stride_containing(target, value)
                self.assertEqual(base, min(multiples, default=None), (target, value))
                self.assertEqual(least_stride_with_part(target, value), min(hits, default=None))
                if base is not None:
                    self.assertEqual(set(multiples), {s for s in parts if s % base == 0})
                    self.assertTrue(all(parts[s] % parts[base] == 0 for s in multiples))
        self.assertEqual(least_stride_containing(60, 3), 15)
        with patch("library.sequence.primitive_part.primitive_part", wraps=primitive_part) as evaluate:
            self.assertIsNone(least_stride_with_part(60, 7))
            evaluate.assert_not_called()
            self.assertIsNone(least_stride_with_part(60, 3))
            evaluate.assert_called_once_with(4, stride=15)
        self.assertEqual(least_stride_with_part(60, 930249), 15)
        for target, value in ((0, 1), (-1, 1), (10, 0), (1, -2)):
            with self.assertRaises(ValueError):
                least_stride_with_part(target, value)
        target = 3 * 2**150 * 5**35

        def modular_pair(index, modulus):
            self.assertEqual(modulus, 2)
            return fib_pair(index, modulus)

        with patch("library.sequence.primitive_part.fib_pair", side_effect=modular_pair):
            self.assertEqual(least_stride_containing(target, 2), target // 3)

    def test_mixed_stride_requirements(self):
        for target, parts in direct_stride_parts(180):
            # Include units, prime powers, composite divisors and a whole realized part.
            values = (1, 2, 3, 4, 5, 6, 7, 11, 31, parts[1])
            for i, first in enumerate(values):
                for second in values[i:]:
                    for excluded in values:
                        for forbidden in ((excluded,), (excluded, parts[target])):
                            hits = [s for s, part in parts.items() if part % first == part % second == 0
                                    and all(part % divisor != 0 for divisor in forbidden)]
                            self.assertEqual(least_stride_matching(target, (first, second), forbidden),
                                             min(hits, default=None), (target, first, second, forbidden))
        self.assertEqual(least_stride_matching(60), 1)
        self.assertEqual(least_stride_matching(60, (), (2, 3)), 1)
        self.assertEqual(least_stride_matching(60, (3, 3), (2, 5, 7)), 15)
        self.assertIsNone(least_stride_matching(60, (2, 3), (5,)))
        self.assertIsNone(least_stride_matching(60, (7,)))
        self.assertIsNone(least_stride_matching(60, (), (1,)))
        for arguments in ((0, (), ()), (60, (0,), ()), (60, (7,), (-1,))):
            with self.assertRaises(ValueError):
                least_stride_matching(*arguments)

    def test_count_matching_strides(self):
        for target, parts in direct_stride_parts(300):
            for required in ((), (2,), (3, 5), (parts[1],)):
                # All 32 subsets include overlapping, redundant and impossible exclusions.
                values = (2, 3, 5, 6, 31)
                for mask in range(1 << len(values)):
                    forbidden = [d for i, d in enumerate(values) if mask & (1 << i)]
                    expected = sum(all(part % d == 0 for d in required) and
                                   all(part % d != 0 for d in forbidden) for part in parts.values())
                    self.assertEqual(count_matching_strides(target, required, forbidden),
                                     expected, (target, required, forbidden))
        self.assertEqual(count_matching_strides(60, (), (2, 3)), 8)
        self.assertEqual(count_matching_strides(60, (), (2, 3, 6, 3)), 8)
        self.assertEqual(count_matching_strides(3 * 2**150 * 5**35, (2,)), 2)
        target = 60 * prod(p**100 for p in (7, 11, 13, 17, 19))
        # Ordinary ranks 3, 4 and 5 exclude exactly N, N/2, N/3, N/4 and N/5.
        self.assertEqual(count_matching_strides(target, (), (2, 3, 5)), 12 * 101**5 - 5)
        for args in ((0, (), ()), (1, (), (0,)), (4, (-1,), ())):
            with self.assertRaises(ValueError):
                count_matching_strides(*args)

    def test_stride_class_moments(self):
        for target, parts in direct_stride_parts(1800):
            sizes = Counter(parts.values()).values()
            for order in range(7):
                self.assertEqual(stride_class_moment(target, order), sum(w**order for w in sizes),
                                 (target, order))
            pairs = sum(w*w for w in sizes)
            total = len(parts)
            self.assertEqual(stride_match_probability(target), Fraction(pairs, total*total))
            if total > 1:
                different = sum(w*(w-1) for w in sizes)
                self.assertEqual(stride_match_probability(target, without_replacement=True),
                                 Fraction(different, total*(total-1)))
        self.assertEqual(stride_match_probability(60), Fraction(7, 36))
        self.assertEqual(stride_match_probability(60, without_replacement=True), Fraction(4, 33))
        with self.assertRaises(ValueError):
            stride_match_probability(1, without_replacement=True)
        for target, order in ((0, 2), (-1, 0), (1, -1)):
            with self.assertRaises(ValueError):
                stride_class_moment(target, order)
        with patch("library.sequence.primitive_part.fib_pair", side_effect=AssertionError("index-only moments")):
            self.assertEqual(stride_class_moment(2**100 * 3**80, 50), (1 + 100**50)*(1 + 80**50))

    def test_stride_class_index(self):
        for target, parts in direct_stride_parts(1800):
            groups = {}
            for stride, value in parts.items():
                groups.setdefault(value, set()).add(stride)
            for members in groups.values():
                for reference in members:
                    self.assertEqual(stride_class_size(target, reference), len(members))
                    indexed = [stride_at_rank(target, reference, i) for i in range(len(members))]
                    self.assertEqual(set(indexed), members, (target, reference))
                    for i, stride in enumerate(indexed):
                        self.assertEqual(stride_class_rank(target, reference, stride), i)
                with self.assertRaises(ValueError):
                    stride_at_rank(target, reference, len(members))
        self.assertEqual([stride_at_rank(60, 10, i) for i in range(4)], [10, 5, 2, 1])
        with self.assertRaises(ValueError):
            stride_class_rank(60, 10, 30)
        for args in ((0, 1), (7, 0), (10, 7)):
            with self.assertRaises(ValueError):
                stride_class_size(*args)
        with self.assertRaises(ValueError):
            stride_at_rank(60, 10, -1)
        with self.assertRaises(ValueError):
            stride_class_rank(60, 10, 7)
        with patch("library.sequence.primitive_part.fib_pair", side_effect=AssertionError("index-only query")):
            target = 2**150 * 3**120 * 5**90
            size = 150 * 120 * 90
            self.assertEqual(stride_class_size(target, 1), size)
            self.assertEqual(stride_at_rank(target, 1, size - 1), 1)
            self.assertEqual(stride_class_rank(target, 1, 1), size - 1)

    def test_stride_comparison_and_witnesses(self):
        fibonacci = [0, 1]
        for _ in range(180):
            fibonacci.append(fibonacci[-1] + fibonacci[-2])
        for target in range(1, 181):
            parts = {}
            for stride in range(1, target + 1):
                if target % stride == 0:
                    previous = lcm(*(fibonacci[j] for j in range(stride, target, stride)))
                    term = fibonacci[target]
                    parts[stride] = term // gcd(term, pow(gcd(term, previous), term.bit_length(), term))
            for left, source in parts.items():
                for right, destination in parts.items():
                    witness = stride_inclusion_obstruction(target, left, right)
                    self.assertEqual(witness is None, destination % source == 0, (target, left, right))
                    if witness is not None:
                        cut, rank = witness
                        self.assertEqual((target // right) % cut, 0)
                        self.assertEqual((target // cut) % rank, 0)
                        # All primes first seen at rank divide the source and miss the destination.
                        at_rank = primitive_part(rank)
                        self.assertGreater(at_rank, 1)
                        self.assertEqual(source % at_rank, 0)
                        self.assertEqual(gcd(destination, at_rank), 1)
        for args in ((0, 1, 1), (30, 0, 1), (30, 1, -1), (30, 7, 1), (30, 1, 7)):
            with self.assertRaises(ValueError):
                stride_inclusion_obstruction(*args)
        with patch("library.sequence.primitive_part.lcm", side_effect=AssertionError("comparison needs no lcm")):
            self.assertEqual(stride_inclusion_obstruction(105, 105, 35), (3, 35))
            self.assertIsNone(stride_inclusion_obstruction(105, 35, 105))
            for target in (5, 10):
                self.assertIsNone(stride_inclusion_obstruction(target, target, target // 5))
            self.assertEqual(stride_inclusion_obstruction(30, 30, 6), (5, 3))
            self.assertIsNone(stride_inclusion_obstruction(30, 15, 6))
            self.assertEqual(stride_inclusion_obstruction(60, 60, 12), (5, 3))
            self.assertEqual(stride_inclusion_obstruction(60, 30, 12), (5, 4))
            self.assertIsNone(stride_inclusion_obstruction(60, 10, 12))
        target = 6 * 10**100
        with patch("library.sequence.primitive_part.fib_pair", side_effect=AssertionError("index-only comparison")):
            self.assertEqual(stride_inclusion_obstruction(target, target // 2, target // 3),
                             (3, target // 3))

    def test_lucas_primitive_powers_against_earlier_terms(self):
        for include_zero in (True, False):
            earlier = 2 if include_zero else 1
            term, following = 1, 3
            exceptions = []
            for n in range(1, 513):
                # Raising the gcd to this power covers every shared prime's
                # entire multiplicity in the current Lucas term.
                shared = gcd(term, earlier)
                expected = term // gcd(term, pow(shared, term.bit_length(), term))
                actual = lucas_primitive_part(n, include_zero=include_zero)
                self.assertEqual(actual, expected, (n, include_zero))
                if actual == 1:
                    exceptions.append(n)
                earlier = lcm(earlier, term)
                term, following = following, term + following
            self.assertEqual(exceptions, [1, 3, 6] if include_zero else [1, 6])
        with self.assertRaises(ValueError):
            lucas_primitive_part(0)

    def test_binet_bounds_against_exact_golden_power(self):
        fib = [0, 1]
        for _ in range(385):
            fib.append(fib[-1] + fib[-2])
        prefix_lcm = 1
        for n in range(2, 385):
            lower, upper = binet_correction_bounds(n)
            exponent = sum(gcd(i, n) == 1 for i in range(1, n + 1))
            lucas = 2 * fib[exponent + 1] - fib[exponent]
            quotient = fib[n] // gcd(fib[n], prefix_lcm)
            prefix_lcm = lcm(prefix_lcm, fib[n])

            # Twice phi**exponent is L_exponent + F_exponent * sqrt(5).
            # Check each side independently, retaining the sign before squaring.
            left = 2 * quotient * lower.denominator - lower.numerator * lucas
            self.assertGreater(left, 0, n)
            self.assertGreater(left**2, 5 * (lower.numerator * fib[exponent])**2, n)
            right = 2 * quotient * upper.denominator - upper.numerator * lucas
            self.assertTrue(right <= 0 or right**2 < 5 * (upper.numerator * fib[exponent])**2, n)
            self.assertGreaterEqual(lower, Fraction(5**n + 2 * 2**n, 3 * 5**n), n)
        for n in (-1, 0, 1):
            with self.assertRaises(ValueError):
                binet_correction_bounds(n)

    def test_divisor_factorization_and_moebius_inversion(self):
        f, following = 1, 1
        factors = {}
        for n in range(1, 1001):
            factors[n] = moebius_quotient(n)
            self.assertEqual(factors[n], cofactor_quotient(n), n)
            self.assertEqual(prod(q for d, q in factors.items() if n % d == 0), f, n)
            f, following = following, f + following
        with self.assertRaises(ValueError):
            moebius_quotient(0)

    def test_unrestricted_growth_and_primitive_sieve(self):
        # Twice the golden ratio to power k is L_k + sqrt(5) F_k.
        # Compare in integers so rounding cannot decide a near equality.
        fibonacci = [0, 1]
        for _ in range(1024):
            fibonacci.append(fibonacci[-1] + fibonacci[-2])
        for n in range(2, 1025):
            k = sum(gcd(i, n) == 1 for i in range(1, n + 1))
            self.assertLessEqual(n * n, 8 * k**3, n)
            q = cofactor_quotient(n)
            lucas = 2 * fibonacci[k + 1] - fibonacci[k]
            difference = 6 * q - lucas
            self.assertGreaterEqual(difference, 0, n)
            self.assertGreaterEqual(difference**2, 5 * fibonacci[k]**2, n)
            if n > 256:
                self.assertGreaterEqual(k, 20, n)
                self.assertLessEqual(n, k**2, n)
                self.assertLess(6 * n * 2**k, 3**k, n)
                self.assertGreater(q, 2 * n, n)
            self.assertEqual(primitive_part(n) == 1, n in (2, 6, 12), n)

    def test_cofactor_quotient_against_all_earlier_terms(self):
        f, following = 1, 1
        earlier_lcm = 1
        for n in range(1, 257):
            quotient = cofactor_quotient(n)
            self.assertEqual(quotient, f // gcd(f, earlier_lcm), n)
            if (2 * n) % quotient:
                self.assertGreater(primitive_part(n), 1, n)
            earlier_lcm = lcm(earlier_lcm, f)
            f, following = following, f + following
        self.assertEqual(cofactor_quotient(30), 31)
        with self.assertRaises(ValueError):
            cofactor_quotient(0)

    def test_strip_common_divisor_specification(self):
        for value in range(1, 81):
            for earlier in range(31):
                result = _strip_common(value, earlier)
                self.assertGreater(result, 0)
                self.assertEqual(value % result, 0)
                for divisor in range(1, value + 1):
                    self.assertEqual(result % divisor == 0,
                                     value % divisor == 0 and gcd(divisor, earlier) == 1,
                                     (value, earlier, divisor))

    def test_every_prime_power_against_earlier_terms(self):
        f, following = 1, 1
        earlier = []
        for n in range(1, 61):
            value, expected, candidate = f, 1, 2
            while candidate * candidate <= value:
                power = 1
                while value % candidate == 0:
                    value //= candidate
                    power *= candidate
                if power > 1 and all(term % candidate for term in earlier):
                    expected *= power
                candidate += 1
            if value > 1 and all(term % value for term in earlier):
                expected *= value
            self.assertEqual(primitive_part(n), expected, n)
            earlier.append(f)
            f, following = following, f + following

    def test_exception_indices_through_256(self):
        exceptions = [n for n in range(1, 257) if primitive_part(n) == 1]
        self.assertEqual(exceptions, [1, 2, 6, 12])

    def test_prime_power_indices_and_exceptions(self):
        for n, value in ((1, 1), (2, 1), (6, 1), (12, 1), (25, 3001), (27, 5777)):
            self.assertEqual(primitive_part(n), value)
        for n in (-1, 0):
            with self.assertRaises(ValueError):
                primitive_part(n)
