import unittest

from library.golden.lucas_membership import lucas_membership


class LucasMembershipTests(unittest.TestCase):
    def test_membership_against_recurrence(self):
        expected = {}
        lucas, next_lucas = 2, 1
        fib, next_fib = 0, 1
        index = 0
        while lucas <= 10000:
            expected[lucas] = (index, fib)
            lucas, next_lucas = next_lucas, lucas + next_lucas
            fib, next_fib = next_fib, fib + next_fib
            index += 1
        for value in range(-100, 10001):
            self.assertEqual(lucas_membership(value), expected.get(value), value)

    def test_large_even_and_odd_indices(self):
        lucas, next_lucas = 2, 1
        fib, next_fib = 0, 1
        for index in range(4098):
            if index in (4096, 4097):
                self.assertEqual(lucas_membership(lucas), (index, fib))
                self.assertIsNone(lucas_membership(lucas + 1))
            lucas, next_lucas = next_lucas, lucas + next_lucas
            fib, next_fib = next_fib, fib + next_fib

    def test_zero_companion_and_first_duplicate_fibonacci_value(self):
        self.assertEqual(lucas_membership(2), (0, 0))
        self.assertEqual(lucas_membership(1), (1, 1))
        self.assertEqual(lucas_membership(3), (2, 1))
