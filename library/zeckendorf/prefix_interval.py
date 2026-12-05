"""Find all integers whose Zeckendorf representation begins with a given prefix."""
import argparse
from math import comb
from operator import index

from library.periods.count_moduli import fib_pair


def _prefix_digits(prefix):
    digits = tuple(map(index, prefix))
    if not digits:
        raise ValueError("The empty prefix covers every natural number")
    if digits[-1] < 2 or any(a - b < 2 for a, b in zip(digits, digits[1:])):
        raise ValueError("Use decreasing indices at least two with gaps of at least two")
    return digits


def prefix_interval(prefix):
    """Return the inclusive start and exclusive stop for a nonempty index prefix."""
    digits = _prefix_digits(prefix)
    start = sum(fib_pair(i)[0] for i in digits)
    return start, start + fib_pair(digits[-1] - 1)[0]


def _width_count(width, k):
    if k < 0 or 2 * k > width + 1:
        return 0
    return comb(width + 1 - k, k)


def count_with_prefix(prefix, summands):
    """Count representations with this prefix and this total number of summands."""
    digits = _prefix_digits(prefix)
    return _width_count(max(0, digits[-1] - 3), index(summands) - len(digits))


def select_with_prefix(prefix, summands, rank):
    """Return the integer at a zero-based rank in this class, or None if out of range."""
    digits = _prefix_digits(prefix)
    width = max(0, digits[-1] - 3)
    k, rank = index(summands) - len(digits), index(rank)
    if not 0 <= rank < _width_count(width, k):
        return None
    value = sum(fib_pair(i)[0] for i in digits)
    while k:
        # The first width admitting this rank determines the largest suffix index.
        lo, hi = 2 * k - 1, width
        while lo < hi:
            mid = (lo + hi) // 2
            if rank < _width_count(mid, k):
                hi = mid
            else:
                lo = mid + 1
        value += fib_pair(lo + 1)[0]
        rank -= _width_count(lo - 1, k)
        width, k = lo - 2, k - 1
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indices", nargs="+", type=int, help="Fibonacci indices, largest first")
    parser.add_argument("--summands", type=int, help="total summands, including the prefix")
    parser.add_argument("--rank", type=int, help="select this zero-based rank within the class")
    args = parser.parse_args()
    if args.rank is not None and args.summands is None:
        parser.error("--rank requires --summands")
    try:
        if args.rank is not None:
            value = select_with_prefix(args.indices, args.summands, args.rank)
            print("out of range" if value is None else value)
        elif args.summands is not None:
            print(count_with_prefix(args.indices, args.summands))
        else:
            start, stop = prefix_interval(args.indices)
            print(f"{start} <= n < {stop} ({stop - start} representations)")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
