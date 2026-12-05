"""Find all moduli admitting a coprime seed of a given odd period, with one common witness."""
import argparse
from math import gcd

from .count_moduli import fib_pair, prime_powers, return_factor


def odd_period_moduli(period):
    """Return one coprime seed and the sorted positive moduli where it has this period."""
    if period < 1 or period % 2 == 0:
        raise ValueError("The target period must be positive and odd")
    fib, successor = fib_pair(period)
    gap = successor - 1
    common = gcd(fib, gap)
    maximum = (2 * successor - fib) // common

    # The normalized displacement matrix gives a coprime witness at the maximum.
    u, v = fib // common, gap // common
    a = u + v
    b = maximum * a - v

    divisors = [1]
    for prime, exponent in prime_powers(maximum):
        previous = divisors.copy()
        power = 1
        for _ in range(exponent):
            power *= prime
            divisors.extend(d * power for d in previous)

    # Every candidate returns at the target. Exclude every shorter first return.
    earlier = [return_factor(a, b, period // prime) for prime, _ in prime_powers(period)]
    moduli = sorted(d for d in divisors if all(factor % d for factor in earlier))
    return (a, b), moduli


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("period", type=int, help="positive odd target period")
    args = parser.parse_args()
    try:
        seed, moduli = odd_period_moduli(args.period)
    except ValueError as error:
        parser.error(str(error))
    print(f"Common coprime seed = {seed}")
    print("Moduli of exact period =", *moduli)


if __name__ == "__main__":
    main()
