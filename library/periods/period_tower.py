"""Compute the exact Pisano period modulo d*t**j when t is prime and t**2 divides d."""
import argparse

from .count_moduli import fib_pair, prime_powers
from .zero_window import zero_window


def period_tower(d, t, j):
    """Return the base period, last level retaining it, and period at level j."""
    if d <= 1 or j < 0:
        raise ValueError("The base modulus must exceed one and the level must be nonnegative")
    if t < 2 or next(prime_powers(t)) != (t, 1):
        raise ValueError("The multiplier must be prime")
    if d % (t*t):
        raise ValueError("The square of the multiplier must divide the base modulus")
    _, base, _ = zero_window(d, 0, 0)
    cutoff = 0
    modulus = d*t
    # Eventually the modulus exceeds the positive F_base, so this loop terminates.
    while fib_pair(base, modulus) == (0, 1):
        cutoff += 1
        modulus *= t
    return base, cutoff, base * t**max(0, j - cutoff)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, help="base modulus")
    parser.add_argument("t", type=int, help="prime multiplier")
    parser.add_argument("j", type=int, help="level (zero is the base modulus)")
    args = parser.parse_args()
    try:
        base, cutoff, period = period_tower(args.d, args.t, args.j)
    except ValueError as error:
        parser.error(str(error))
    print(f"Base period = {base}")
    print(f"Last level with the base period = {cutoff}")
    print(f"Exact period at level {args.j} = {period}")


if __name__ == "__main__":
    main()
