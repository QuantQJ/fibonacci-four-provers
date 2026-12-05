"""Compute the product of the primitive prime powers in a Fibonacci or Lucas number."""
import argparse
from decimal import Decimal
from fractions import Fraction
from math import gcd, lcm, prod

from library.periods.count_moduli import fib_pair, invert_divisor_product, prime_powers, signed_prime_cofactors


def _strip_common(value, earlier):
    """Remove every power of every shared prime from a positive value."""
    common = gcd(value, earlier)
    while common > 1:
        value //= common
        common = gcd(value, common)
    return value


def primitive_part(n, *, stride=1):
    """Return the part of F_(stride*n) coprime to all earlier positive samples."""
    if n < 1:
        raise ValueError("Use a positive Fibonacci index")
    if stride < 1:
        raise ValueError("Use a positive Fibonacci stride")
    part, _ = fib_pair(stride * n)
    for q, _ in prime_powers(n):
        # A previously occurring prime has a sampled rank dividing n/q for some q.
        earlier, _ = fib_pair(stride * (n // q))
        part = _strip_common(part, earlier)
        if part == 1:
            break
    return part


def least_stride_containing(target, divisor):
    """Return the least stride whose primitive part is a multiple of divisor, or None."""
    if target < 1 or divisor < 1:
        raise ValueError("Use a positive target index and a positive divisor")
    if divisor == 1:
        return 1
    if fib_pair(target, divisor)[0]:
        return None
    stride = 1
    for prime, exponent in prime_powers(target):
        # A shared prime rules out all positions divisible by this target prime.
        earlier, _ = fib_pair(target // prime, divisor)
        if gcd(divisor, earlier) > 1:
            stride *= prime**exponent
    return stride


def _stride_constraints(target, required, forbidden):
    """Return the required stride and the active exclusion strides, or None if infeasible."""
    required, forbidden = set(required), set(forbidden)
    if target < 1 or any(d < 1 for d in required | forbidden):
        raise ValueError("Use a positive target index and positive divisors")
    base = 1
    for divisor in required:
        need = least_stride_containing(target, divisor)
        if need is None:
            return None
        base = lcm(base, need)
    exclusions = set()
    for divisor in forbidden:
        need = least_stride_containing(target, divisor)
        if need is not None:
            if base % need == 0:
                return None
            exclusions.add(need)
    return base, exclusions


def least_stride_matching(target, required=(), forbidden=()):
    """Least stride whose part contains each required divisor and avoids each forbidden one."""
    constraints = _stride_constraints(target, required, forbidden)
    return None if constraints is None else constraints[0]


def count_matching_strides(target, required=(), forbidden=()):
    """Count divisor strides satisfying the specified primitive-part conditions."""
    constraints = _stride_constraints(target, required, forbidden)
    if constraints is None:
        return 0
    base, exclusions = constraints
    # A coefficient at b counts multiples of b among the divisors of the target.
    coefficients = {base: 1}
    for gate in exclusions:
        updated = coefficients.copy()
        for stride, weight in coefficients.items():
            intersection = lcm(stride, gate)
            updated[intersection] = updated.get(intersection, 0) - weight
        coefficients = {s: w for s, w in updated.items() if w}
    return sum(weight * prod(e + 1 for _, e in prime_powers(target // stride))
               for stride, weight in coefficients.items())


def least_stride_with_part(target, value):
    """Return the least stride whose primitive part equals value, or None."""
    stride = least_stride_containing(target, value)
    if stride is None:
        return None
    return stride if primitive_part(target // stride, stride=stride) == value else None


def stride_profile(target):
    """Return (stride, position, primitive part) for every stride dividing target."""
    if target < 1:
        raise ValueError("Use a positive Fibonacci target index")
    term, _ = fib_pair(target)
    by_position = {1: term}
    for prime, exponent in prime_powers(target):
        earlier, _ = fib_pair(target // prime)
        single_cut = _strip_common(term, earlier)
        additions = {}
        for position, part in by_position.items():
            # All positive exponents of this prime impose the same cofactor cut.
            common = gcd(part, single_cut)
            next_position = position
            for _ in range(exponent):
                next_position *= prime
                additions[next_position] = common
        by_position.update(additions)
    return [(target // position, position, by_position[position])
            for position in sorted(by_position, reverse=True)]


# Each pair gives a required position divisor and the ordinary rank that survives
# when the divisor is missing. Other cofactors always supply their own rank.
_EXCEPTIONAL_CUTS = {1: (), 2: (), 6: ((2, 3),), 12: ((2, 3), (3, 4))}


def stride_class_moment(target, order):
    """Sum class sizes raised to order, using only the prime factorization of the target."""
    if order < 0:
        raise ValueError("Moment order must be nonnegative")
    return _stride_moment(target, order, dict(prime_powers(target)))


def _stride_moment(target, order, exponents):
    weights = {p: e**order for p, e in exponents.items()}
    baseline = prod(1 + weight for weight in weights.values())
    for prime, exponent in exponents.items():
        requirements = _EXCEPTIONAL_CUTS.get(target // prime)
        if requirements is None:
            continue
        required = {p for p, _ in requirements}
        if prime in required:
            return baseline
        # Only supports containing all required primes merge at this coordinate.
        forced = prod(weight if p in required else 1 + weight
                      for p, weight in weights.items() if p != prime)
        correction = (1 + exponent)**order - 1 - weights[prime]
        return baseline + correction * forced
    return baseline


def stride_match_probability(target, *, without_replacement=False):
    """Return the exact probability for two uniformly sampled divisor strides."""
    exponents = dict(prime_powers(target))
    total = prod(e + 1 for e in exponents.values())
    matching = _stride_moment(target, 2, exponents)
    if without_replacement:
        if total < 2:
            raise ValueError("Sampling without replacement requires two different strides")
        return Fraction(matching - total, total * (total - 1))
    return Fraction(matching, total**2)


def distinct_stride_parts(target):
    """Count distinct sampled primitive parts at F_target."""
    return stride_class_moment(target, 0)


def _stride_class_axes(target, stride):
    """Yield the prime, lowest exponent and number of choices at each position digit."""
    if target < 1 or stride < 1 or target % stride:
        raise ValueError("Use a positive target and a stride dividing it")
    position = target // stride
    for prime, exponent in prime_powers(target):
        requirements = _EXCEPTIONAL_CUTS.get(target // prime)
        if requirements is not None and all(
            divisor != prime and position % divisor == 0 for divisor, _ in requirements
        ):
            yield prime, 0, exponent + 1
        elif position % prime == 0:
            yield prime, 1, exponent
        else:
            yield prime, 0, 1


def stride_class_size(target, stride):
    """Count the strides giving the same primitive part as stride at the target."""
    return prod(width for _, _, width in _stride_class_axes(target, stride))


def stride_at_rank(target, reference, rank):
    """Select a stride in the reference class. Small primes vary fastest at the position."""
    if rank < 0:
        raise ValueError("Use a nonnegative rank")
    position = 1
    for prime, low, width in _stride_class_axes(target, reference):
        rank, digit = divmod(rank, width)
        position *= prime ** (low + digit)
    if rank:
        raise ValueError("Rank exceeds the size of the stride class")
    return target // position


def stride_class_rank(target, reference, stride):
    """Recover the zero-based rank of a stride in the reference class."""
    if target < 1 or stride < 1 or target % stride:
        raise ValueError("Use a positive target and a stride dividing it")
    position = target // stride
    rank, place = 0, 1
    for prime, low, width in _stride_class_axes(target, reference):
        exponent = 0
        while position % prime == 0:
            exponent += 1
            position //= prime
        digit = exponent - low
        if not 0 <= digit < width:
            raise ValueError("The two strides give different primitive parts")
        rank += place * digit
        place *= width
    return rank


def stride_inclusion_obstruction(target, left_stride, right_stride):
    """Return a (cut prime, ordinary rank) witnessing failed divisibility, or None."""
    if target < 1:
        raise ValueError("Use a positive Fibonacci target index")
    if any(stride < 1 or target % stride for stride in (left_stride, right_stride)):
        raise ValueError("Both strides must be positive divisors of the target index")
    left_position = target // left_stride
    right_position = target // right_stride
    # Shared cut primes already exclude their earlier Fibonacci terms on the left.
    new_cuts = _strip_common(right_position, left_position)
    for prime, _ in prime_powers(new_cuts):
        cofactor = target // prime
        requirements = _EXCEPTIONAL_CUTS.get(cofactor)
        if requirements is None:
            return prime, cofactor
        for divisor, rank in requirements:
            if left_position % divisor:
                return prime, rank
    return None


def lucas_primitive_part(n, *, include_zero=True):
    """Return the full prime powers first appearing at Lucas index n."""
    if n < 1:
        raise ValueError("Use a positive Lucas index")
    if not include_zero and n == 3:
        return 4  # L_3 = 4 is the first positive-index term divisible by 2.
    return primitive_part(2 * n)


def cofactor_quotient(n):
    """Return F_n divided by the lcm of the Fibonacci terms at the prime cofactors."""
    if n < 1:
        raise ValueError("Use a positive Fibonacci index")
    denominator = 1
    for prime, _ in prime_powers(n):
        term, _ = fib_pair(n // prime)
        denominator = lcm(denominator, term)
    value, _ = fib_pair(n)
    return value // denominator


def moebius_quotient(n):
    """Evaluate the signed Fibonacci product for the lcm factor at index n."""
    return invert_divisor_product(n, lambda index: fib_pair(index)[0])


def binet_correction_bounds(n):
    """Bound Q_n / phi**totient(n) by exact fractions, where phi is the golden ratio."""
    if n < 2:
        raise ValueError("Use an index greater than one for the normalized Binet product")
    lower = upper = Fraction(1)
    for k, sign in signed_prime_cofactors(n):
        term, following = fib_pair(2 * k)
        # These fractions bracket phi**(-2*k), the smaller root of X²-L_(2k)X+1.
        root_lo = Fraction(3, 2 * term + 3 * following)
        root_hi = Fraction(2, term + 2 * following)
        if k % 2:
            lo, hi = 1 + root_lo, 1 + root_hi
        else:
            lo, hi = 1 - root_hi, 1 - root_lo
        if sign > 0:
            lower *= lo
            upper *= hi
        else:
            lower /= hi
            upper /= lo
    return lower, upper


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="positive sequence index")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--compare-strides", nargs=2, type=int, metavar=("LEFT", "RIGHT"),
                       help="compare primitive parts at this index using only the strides and index")
    modes.add_argument("--stride-containing", type=int, metavar="DIVISOR",
                       help="smallest stride whose primitive part is divisible by DIVISOR")
    modes.add_argument("--stride-filter", type=int, nargs="*", metavar="DIVISOR",
                       help="least stride requiring each positive divisor and excluding each negative divisor's magnitude")
    modes.add_argument("--count-stride-filter", type=int, nargs="*", metavar="DIVISOR",
                       help="count strides matching the same signed divisor conditions as --stride-filter")
    modes.add_argument("--stride-giving", type=int, metavar="VALUE",
                       help="smallest stride whose primitive part equals VALUE")
    modes.add_argument("--stride-moment", type=int, metavar="ORDER",
                       help="sum the stride class sizes raised to ORDER, including order zero")
    modes.add_argument("--stride-match-probability", nargs="?", const="with-replacement",
                       choices=("with-replacement", "without-replacement"),
                       help="probability that two uniformly chosen divisor strides give the same part")
    modes.add_argument("--stride-class-size", type=int, metavar="STRIDE",
                       help="count the strides with the same primitive part as STRIDE")
    modes.add_argument("--stride-at-rank", nargs=2, type=int, metavar=("REFERENCE", "RANK"),
                       help="select the stride at zero-based RANK in the reference class")
    modes.add_argument("--stride-class-rank", nargs=2, type=int, metavar=("REFERENCE", "STRIDE"),
                       help="find the zero-based rank of STRIDE in the reference class")
    modes.add_argument("--count-stride-parts", action="store_true",
                       help="count distinct primitive parts at the given target over all strides")
    modes.add_argument("--stride-table", action="store_true",
                       help="list all sampling strides through the given target index")
    modes.add_argument("--stride", type=int, default=1,
                       help="use every s-th Fibonacci term, starting at F_s")
    modes.add_argument("--lucas", action="store_true",
                       help="compute the Lucas primitive part counting L_0 = 2 among earlier terms")
    modes.add_argument("--lucas-positive", action="store_true",
                       help="compute the Lucas primitive part starting the list at L_1 = 1")
    modes.add_argument("--moebius-quotient", action="store_true",
                       help="compute the cofactor quotient by a signed divisor product")
    modes.add_argument("--binet-bounds", action="store_true",
                       help="bound the normalized Binet product between two exact fractions")
    modes.add_argument("--growth-certificate", action="store_true",
                       help="test for a primitive prime using the lcm of the prime-cofactor terms")
    args = parser.parse_args()
    try:
        if args.compare_strides:
            left, right = args.compare_strides
            forward = stride_inclusion_obstruction(args.n, left, right)
            backward = stride_inclusion_obstruction(args.n, right, left)
            if forward is None and backward is None:
                print(f"The primitive parts at strides {left} and {right} are equal.")
            elif forward is None or backward is None:
                smaller, larger = (left, right) if forward is None else (right, left)
                print(f"The stride {smaller} primitive part properly divides the stride {larger} primitive part.")
            else:
                print(f"The primitive parts at strides {left} and {right} are incomparable under divisibility.")
            for source, destination, witness in ((left, right, forward), (right, left, backward)):
                if witness is not None:
                    cut, rank = witness
                    print(f"A prime of ordinary rank {rank} occurs in the stride {source} "
                          f"primitive part. Stride {destination} excludes it at index "
                          f"{args.n // cut} (cut prime {cut}).")
            return
        if args.stride_containing is not None:
            stride = least_stride_containing(args.n, args.stride_containing)
            print(stride if stride is not None else "No stride has a primitive part divisible by this value.")
            return
        if args.stride_filter is not None or args.count_stride_filter is not None:
            conditions = args.stride_filter if args.stride_filter is not None else args.count_stride_filter
            required = [d for d in conditions if d >= 0]
            forbidden = [-d for d in conditions if d < 0]
            if args.count_stride_filter is not None:
                print(count_matching_strides(args.n, required, forbidden))
                return
            stride = least_stride_matching(args.n, required, forbidden)
            print(stride if stride is not None else "No stride satisfies all divisor conditions.")
            return
        if args.stride_giving is not None:
            stride = least_stride_with_part(args.n, args.stride_giving)
            print(stride if stride is not None else "No stride has this primitive part.")
            return
        if args.stride_moment is not None:
            print(Decimal(stride_class_moment(args.n, args.stride_moment)))
            return
        if args.stride_match_probability:
            distinct = args.stride_match_probability == "without-replacement"
            print(stride_match_probability(args.n, without_replacement=distinct))
            return
        if args.stride_class_size is not None:
            print(stride_class_size(args.n, args.stride_class_size))
            return
        if args.stride_at_rank:
            print(stride_at_rank(args.n, *args.stride_at_rank))
            return
        if args.stride_class_rank:
            print(stride_class_rank(args.n, *args.stride_class_rank))
            return
        if args.count_stride_parts:
            print(distinct_stride_parts(args.n))
            return
        if args.stride_table:
            rows = stride_profile(args.n)
            print("stride\tposition\tprimitive_part")
            for stride, position, part in rows:
                print(f"{stride}\t{position}\t{Decimal(part)}")
            return
        if args.binet_bounds:
            lower, upper = binet_correction_bounds(args.n)
            print(f"{Decimal(lower.numerator)}/{Decimal(lower.denominator)}"
                  f" <= Q_n / phi^totient(n) <= "
                  f"{Decimal(upper.numerator)}/{Decimal(upper.denominator)}")
            return
        if args.moebius_quotient:
            print(Decimal(moebius_quotient(args.n)))
            return
        if args.growth_certificate:
            quotient = cofactor_quotient(args.n)
            print(f"Cofactor quotient = {Decimal(quotient)}")
            if (2 * args.n) % quotient:
                print(f"The quotient does not divide {2 * args.n}. A primitive prime divisor exists.")
            else:
                print(f"The quotient divides {2 * args.n}. This certificate is inconclusive.")
            return
        if args.lucas or args.lucas_positive:
            result = lucas_primitive_part(args.n, include_zero=args.lucas)
        else:
            result = primitive_part(args.n, stride=args.stride)
    except ValueError as error:
        parser.error(str(error))
    # Exact decimal output also works above the interpreter’s integer-string digit limit.
    print(Decimal(result))


if __name__ == "__main__":
    main()
