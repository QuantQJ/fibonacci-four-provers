"""Enumerate bounded smooth pairs u,u+1 with u(u+1) = c(c+1)v²."""
import argparse
from math import isqrt


def index_ceiling(c, height):
    """Largest integer n for which (4c+1)^n <= 4*height+1."""
    if c < 1 or height < 0:
        raise ValueError("Use a positive parameter and a nonnegative height")
    remaining = 4 * height + 1
    base = 4 * c + 1
    n = 0
    while remaining >= base:
        remaining //= base
        n += 1
    return n


def _supported(value, primes):
    """Test a positive integer by removing the allowed prime factors."""
    for p in primes:
        while value % p == 0:
            value //= p
    return value == 1


def smooth_neighbors(c, height, allowed_primes):
    """Yield (index, u, v) for all positive supported solutions with u <= height."""
    ceiling = index_ceiling(c, height)
    primes = sorted(set(allowed_primes))
    for p in primes:
        if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            raise ValueError(f"Expected a prime factor, got {p}")
    if not (_supported(c, primes) and _supported(c + 1, primes)):
        return
    blocked = set()
    u, v = 0, 0
    scale = 2 * c + 1
    twice_product = 2 * c * (c + 1)
    for n in range(1, ceiling + 1):
        u, v = scale * u + twice_product * v + c, 2 * u + 1 + scale * v
        if u > height:
            break
        if n in blocked:
            continue
        if _supported(v, primes):
            yield n, u, v
        else:
            # Every multiple inherits the unsupported prime from this pair.
            blocked.update(range(2 * n, ceiling + 1, n))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("c", type=int)
    parser.add_argument("height", type=int, help="inclusive upper bound for u")
    parser.add_argument("--primes", nargs="*", type=int, required=True,
                        help="allowed prime factors of the two neighbors")
    args = parser.parse_args()
    try:
        for n, u, v in smooth_neighbors(args.c, args.height, args.primes):
            print(n, u, u + 1, v, sep="\t")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
