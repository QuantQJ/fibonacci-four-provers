"""Count residue pairs of each exact Fibonacci recurrence period at a prime modulus."""
import argparse

from .count_moduli import prime_powers
from .zero_window import zero_window


def prime_seed_census(p):
    """Map each realized period to its number of starting pairs modulo p."""
    if p < 2 or next(prime_powers(p)) != (p, 1):
        raise ValueError("The modulus must be prime")
    _, full, _ = zero_window(p, 0, 0)
    counts = {1: 1, full: p*p - 1}
    if p > 2 and p != 5 and full % 4 == 0:
        return counts

    # Each exceptional slope represents p-1 seeds, one per nonzero first coordinate.
    factors = list(prime_powers(full))
    for slope in range(p):
        if (slope*slope - slope - 1) % p:
            continue
        order = full
        for factor, exponent in factors:
            for _ in range(exponent):
                if pow(slope, order // factor, p) != 1:
                    break
                order //= factor
        if order != full:
            counts[order] = counts.get(order, 0) + p - 1
            counts[full] -= p - 1
    return dict(sorted(counts.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime", type=int, help="prime modulus")
    args = parser.parse_args()
    try:
        counts = prime_seed_census(args.prime)
    except ValueError as error:
        parser.error(str(error))
    print("Period  Starting pairs")
    for period, count in counts.items():
        print(f"{period:>6}  {count}")


if __name__ == "__main__":
    main()
