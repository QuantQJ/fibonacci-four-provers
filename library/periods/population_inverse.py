"""Find the moduli attaining a specified fixed-pair count at a Fibonacci step."""
import argparse
from math import gcd, isqrt

from .return_population import population_factors


def population_gcd_class(step, count):
    """Return (e, u) if the solutions are exactly gcd(d, u) = e, else None."""
    if step < 0 or count < 0:
        raise ValueError("Use a nonnegative step and a nonnegative count")
    if count == 0:
        return None
    small, large = population_factors(step)
    square = gcd(count, small * small)
    root = isqrt(square)
    if root * root != square:
        return None
    reduced = count // root
    if large % reduced or reduced * gcd(reduced, small) != count:
        return None
    return reduced, large


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("step", type=int)
    parser.add_argument("count", nargs="?", type=int, help="desired number of returning pairs")
    args = parser.parse_args()
    try:
        if args.count is None:
            small, large = population_factors(args.step)
            if args.step == 0:
                print("Every positive modulus d has d squared returning pairs, so the counts are unbounded.")
            else:
                print(f"The maximum is {small * large} and occurs precisely at multiples of {large}.")
        else:
            result = population_gcd_class(args.step, args.count)
            if result is None:
                print("No positive modulus attains this count.")
            elif args.step == 0:
                print(f"The unique modulus is {result[0]}.")
            else:
                reduced, large = result
                print(f"All positive moduli d with gcd(d, {large}) = {reduced}.")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
