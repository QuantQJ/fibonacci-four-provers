"""Count Fibonacci residue pairs returning at a step, or having that exact period."""
import argparse
from math import gcd

from .count_moduli import fib_pair, prime_powers


def population_factors(step, modulus=None):
    """Compute the displacement factors or representatives modulo a positive integer."""
    if step < 0 or (modulus is not None and modulus < 1):
        raise ValueError("Use a nonnegative step and a positive modulus")
    if step % 2:
        common = 2 if step % 3 == 0 else 1
        # Reduce modulo common * modulus so division by common stays exact.
        ring = None if modulus is None else common * modulus
        fib, successor = fib_pair(step, ring)
        lucas = 2 * successor - fib
        if ring is not None:
            lucas %= ring
        return common, lucas // common
    fib, successor = fib_pair(step // 2, modulus)
    if step % 4 == 0:
        return fib, 5 * fib
    lucas = 2 * successor - fib
    if modulus is not None:
        lucas %= modulus
    return lucas, lucas


def return_population(modulus, step):
    """Count fixed pairs of the step-th iterate on the square of residues."""
    if modulus < 1 or step < 0:
        raise ValueError("Use a positive modulus and a nonnegative step")
    first, second = population_factors(step, modulus)
    return gcd(modulus, first) * gcd(modulus, second)


def return_lift_multiplier(modulus, step, factor):
    """Return the ratio of fixed-pair counts at modulus * factor and modulus."""
    if min(modulus, factor) < 1 or step < 0:
        raise ValueError("Use a positive modulus and lift factor and a nonnegative step")
    first, second = population_factors(step, modulus * factor)
    # Changing a representative by modulus * factor preserves each quotient modulo factor.
    return (gcd(factor, first // gcd(modulus, first)) *
            gcd(factor, second // gcd(modulus, second)))


def excluded_population(modulus, step, excluded_steps):
    """Count pairs returning at step that miss every index in excluded_steps."""
    if modulus < 1 or step < 0:
        raise ValueError("Use a positive modulus and a nonnegative step")
    # Intersecting returns at two indices gives a return at their gcd.
    # Combine equal indices before evaluating the modular Fibonacci formulas.
    weights = {step: 1}
    for cut in excluded_steps:
        if cut < 0:
            raise ValueError("Excluded steps must be nonnegative")
        updated = weights.copy()
        for index, weight in weights.items():
            overlap = gcd(index, cut)
            updated[overlap] = updated.get(overlap, 0) - weight
        weights = {index: weight for index, weight in updated.items() if weight}
    return sum(weight * return_population(modulus, index) for index, weight in weights.items())


def exact_population(modulus, period):
    """Count pairs whose least positive return time is period."""
    if modulus < 1 or period < 1:
        raise ValueError("Use a positive modulus and a positive exact period")
    cuts = (period // prime for prime, _ in prime_powers(period))
    return excluded_population(modulus, period, cuts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modulus", type=int)
    parser.add_argument("step", type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--exact", action="store_true", help="count pairs of this least positive period")
    mode.add_argument("--exclude", type=int, nargs="+", metavar="STEP",
                      help="skip pairs that also return at any of these steps")
    mode.add_argument("--lift-factor", type=int, metavar="T",
                      help="report the multiplier in the return count from this modulus to T times it")
    args = parser.parse_args()
    try:
        if args.exact:
            count = exact_population(args.modulus, args.step)
        elif args.lift_factor is not None:
            count = return_lift_multiplier(args.modulus, args.step, args.lift_factor)
        else:
            count = excluded_population(args.modulus, args.step, args.exclude or ())
        print(count)
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
