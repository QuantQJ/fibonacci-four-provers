"""Recover Pell observations and classify lower-coordinate periods modulo powers of two."""
import argparse
from dataclasses import dataclass
from math import gcd

from library.pell.neighbor_index import _double


def _mask(k):
    if k < 0:
        raise ValueError("the exponent must be nonnegative")
    return (1 << k) - 1


def decode_multiplier(c, k, y):
    """Return (index, lower coordinate) in [0, 2**k) for multiplier y."""
    mask = _mask(k)
    c &= mask
    y &= mask
    coefficient = (2 * c * (c + 1)) & mask
    n, u, v = 0, 0, 0
    a, b = c, 1 & mask
    for i in range(k):
        stride = 1 << i
        # Adding the stride preserves the lower bits and flips bit i of v.
        if (v ^ y) & stride:
            u, v = (
                (u + a + 2 * u * a + coefficient * v * b) & mask,
                ((2 * u + 1) * b + (2 * a + 1) * v) & mask,
            )
            n += stride
        if i + 1 < k:
            a, b = _double(a, b)
            a &= mask
            b &= mask
    return n, u


def _even_quadratic_root(target, k):
    """Lift the even root of x*(x+1) = target for an even target."""
    root, inverse, bits = 0, 1, 1
    while bits < k:
        bits = min(2 * bits, k)
        keep = (1 << bits) - 1
        residual = root * (root + 1) - (target & keep)
        root = (root - inverse * residual) & keep
        inverse = (inverse * (2 - inverse * (2 * root + 1))) & keep
    return root


def lower_from_multiplier(c, k, y):
    """Recover only the lower coordinate modulo 2**k by precision doubling."""
    mask = _mask(k)
    c, y = c & mask, y & mask
    target = (c * (c + 1) * y * y) & mask
    root = _even_quadratic_root(target, k)
    if (c & 1) and (y & 1):
        return (-1 - root) & mask
    return root


def on_dyadic_orbit(c, k, x, y):
    """Decide membership using the norm congruence and the parity of x."""
    mask = _mask(k)
    c, x, y = c & mask, x & mask, y & mask
    norm_difference = x * (x + 1) - c * (c + 1) * y * y
    return (x - c * y) % 2 == 0 and (norm_difference & mask) == 0


@dataclass(frozen=True)
class ResidueClasses:
    """Disjoint classes modulo stride within a cycle of length modulus."""

    modulus: int
    stride: int
    residues: tuple[int, ...]

    @property
    def count(self):
        return len(self.residues) * (self.modulus // self.stride)


@dataclass(frozen=True)
class MultiplierFiber(ResidueClasses):
    """Multiplier residues for one observed lower coordinate."""


@dataclass(frozen=True)
class IndexFiber(ResidueClasses):
    """Index residues for an observation of the lower coordinate."""

    def first_at_or_after(self, start):
        """Return the least matching natural index >= start, or None for no hits."""
        if start < 0:
            raise ValueError("the starting index must be nonnegative")
        if not self.residues:
            return None
        return start + min((r - start) % self.stride for r in self.residues)


def _square_classes(target, bits):
    """Return disjoint classes solving y*y = target modulo 2**bits."""
    if target == 0:
        return 1 << ((bits + 1) // 2), (0,)

    valuation = (target & -target).bit_length() - 1
    if valuation % 2:
        return 1, ()
    e = valuation // 2
    odd_target = target >> valuation
    odd_bits = bits - valuation
    if odd_target % (1 << min(3, odd_bits)) != 1:
        return 1, ()
    if odd_bits <= 2:
        return 1 << (e + 1), (1 << e,)

    root = 2 * _even_quadratic_root((odd_target - 1) // 4, odd_bits - 2) + 1
    stride = 1 << (odd_bits - 1 + e)
    residue = root << e
    return stride, tuple(sorted((residue, stride - residue)))


def multiplier_fiber(c, k, x):
    """Recover and count all multiplier residues for the observed lower coordinate."""
    mask = _mask(k)
    modulus = mask + 1
    c, x = c & mask, x & mask
    coefficient = (c * (c + 1)) & mask
    target = (x * (x + 1)) & mask
    divisor = gcd(coefficient, modulus)
    if target % divisor or (c % 2 == 0 and x % 2):
        return MultiplierFiber(modulus, 1, ())

    reduced = modulus // divisor
    if reduced == 1:
        if c % 2:
            return MultiplierFiber(modulus, 2, (x % 2,))
        return MultiplierFiber(modulus, 1, (0,))

    odd_inverse = pow(coefficient // divisor, -1, reduced)
    square = (target // divisor * odd_inverse) % reduced
    stride, residues = _square_classes(square, reduced.bit_length() - 1)
    if c % 2:
        residues = tuple(y for y in residues if y % 2 == x % 2)
    return MultiplierFiber(modulus, stride, residues)


def index_fiber(c, k, x):
    """Find the indices giving x, using the multiplier phase at the class stride."""
    fiber = multiplier_fiber(c, k, x)
    if not fiber.residues:
        return IndexFiber(fiber.modulus, fiber.stride, ())

    phase, _ = decode_multiplier(c, fiber.stride.bit_length() - 1, fiber.residues[0])
    if len(fiber.residues) == 1:
        phases = (phase,)
    else:
        # The two multiplier classes are opposites, and phase decoding commutes with negation.
        phases = tuple(sorted((phase, (-phase) % fiber.stride)))
    return IndexFiber(fiber.modulus, fiber.stride, phases)


def lower_trace_period(c, k):
    """Least positive period of the lower Pell coordinate modulo 2**k."""
    modulus = _mask(k) + 1
    c %= modulus
    if c == 0:
        return 1
    return 2 * (modulus // gcd(modulus, 4 * c * (c + 1)))


def period_precisions(c, target):
    """Inclusive exponent interval for an exact period, or None if unattainable.

    A missing upper endpoint means all exponents from the lower endpoint onward.
    """
    if target < 1:
        raise ValueError("the target period must be positive")
    if target & (target - 1):
        return None
    if c == 0:
        return (0, None) if target == 1 else None
    if c == -1:
        if target == 1:
            return (0, 0)
        return (1, None) if target == 2 else None

    seed_order = (c & -c).bit_length() - 1
    if target == 1:
        return 0, seed_order
    neighbor = c + 1
    neighbor_order = (neighbor & -neighbor).bit_length() - 1
    weight_order = 2 + seed_order + neighbor_order
    if target == 2:
        return seed_order + 1, weight_order
    precision = weight_order + target.bit_length() - 2
    return precision, precision


def period_parameters(k, target):
    """Disjoint parameter classes modulo 2**k having the given least period."""
    modulus = _mask(k) + 1
    if target < 1:
        raise ValueError("the target period must be positive")
    if target == 1:
        return ResidueClasses(modulus, modulus, (0,))
    if target == 2:
        if k < 3:
            return ResidueClasses(modulus, modulus, tuple(range(1, modulus)))
        # Each quarter contains its first and last residue. Zero gives period one.
        quarter = modulus // 4
        residues = tuple(x for start in range(0, modulus, quarter)
                         for x in (start, start + quarter - 1) if x != 0)
        return ResidueClasses(modulus, modulus, residues)
    if target & (target - 1) or target > modulus // 4:
        return ResidueClasses(modulus, modulus, ())
    stride = modulus // target
    middle = stride // 2
    return ResidueClasses(modulus, stride, (middle - 1, middle))


def lower_window_fiber(c, k, x, following):
    """Find the index class giving the ordered lower observations (x, following)."""
    modulus = _mask(k) + 1
    c, x, following = c % modulus, x % modulus, following % modulus
    period = lower_trace_period(c, k)
    if period <= 2:
        # The first two phases have lower coordinates 0 and c, including c=0.
        windows = [(0, c), (c, 0)][:period]
        residues = tuple(i for i, pair in enumerate(windows) if pair == (x, following))
        return IndexFiber(modulus, period, residues)

    coefficient = 2 * c * (c + 1)
    divisor = gcd(coefficient, modulus)
    residual = (following - (2 * c + 1) * x - c) % modulus
    if residual % divisor:
        return IndexFiber(modulus, period, ())
    # Here period = modulus / divisor. The one-step recurrence fixes y mod period.
    y = (residual // divisor) * pow(coefficient // divisor, -1, period) % period
    if lower_from_multiplier(c, k, y) != x:
        return IndexFiber(modulus, period, ())
    phase, _ = decode_multiplier(c, period.bit_length() - 1, y)
    return IndexFiber(modulus, period, (phase,))


def _print_classes(fiber, noun):
    print(f"{fiber.count} {noun} modulo {fiber.modulus}")
    if fiber.residues:
        classes = ", ".join(map(str, fiber.residues))
        print(f"Residues modulo {fiber.stride}: {classes}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("c", nargs="?", type=int, help="signed Pell parameter")
    parser.add_argument("k", nargs="?", metavar="exponent-or-target", type=int,
                        help="modulus exponent, or the target period with --precisions")
    parser.add_argument("value", nargs="?", type=int, help="observed multiplier, or lower coordinate for a fiber or next-index query")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--parameters", nargs=2, type=int, metavar=("K", "PERIOD"),
                       help="find the parameter classes modulo 2**K giving this period")
    modes.add_argument("--precisions", action="store_true", help="find all modulus exponents giving the target period")
    modes.add_argument("--period", action="store_true", help="print the least period of the lower coordinate")
    modes.add_argument("--fiber", action="store_true", help="count multipliers for this lower coordinate and print their residue classes")
    modes.add_argument("--indices", action="store_true", help="print all matching index classes for this lower coordinate")
    modes.add_argument("--next-from", type=int, metavar="N", help="find the first matching index at or after N")
    modes.add_argument("--root-only", action="store_true", help="recover just the lower coordinate by precision doubling")
    modes.add_argument("--lower", type=int, help="test this lower coordinate for membership")
    parser.add_argument("--following", type=int, metavar="Z", help="match two successive lower coordinates, value then Z")
    args = parser.parse_args()
    if args.parameters is not None:
        if args.c is not None or args.following is not None:
            parser.error("--parameters takes only K and PERIOD")
    elif args.c is None or args.k is None:
        parser.error("the parameter and an exponent or target period are required")
    elif args.precisions or args.period:
        if args.value is not None or args.following is not None:
            parser.error("a period query takes only the parameter and its exponent or target")
    elif args.value is None:
        parser.error("an observation is required for this query")
    if args.following is not None and (args.fiber or args.root_only or args.lower is not None):
        parser.error("--following requires an index query")
    try:
        if args.parameters is not None:
            fiber = period_parameters(*args.parameters)
            _print_classes(fiber, "parameter" if fiber.count == 1 else "parameters")
            return
        if args.precisions:
            interval = period_precisions(args.c, args.k)
            if interval is None:
                print("No matching precision")
            else:
                first, last = interval
                if last is None:
                    print(f"k >= {first}")
                elif first == last:
                    print(f"k = {first}")
                else:
                    print(f"{first} <= k <= {last}")
            return
        if args.period:
            print(lower_trace_period(args.c, args.k))
            return
        if args.following is not None:
            window = lower_window_fiber(args.c, args.k, args.value, args.following)
        if args.next_from is not None:
            fiber = window if args.following is not None else index_fiber(args.c, args.k, args.value)
            hit = fiber.first_at_or_after(args.next_from)
            print(hit if hit is not None else "No matching index")
        elif args.fiber or args.indices or args.following is not None:
            if args.indices or args.following is not None:
                fiber = window if args.following is not None else index_fiber(args.c, args.k, args.value)
                if args.following is not None:
                    print(f"Lower-coordinate period: {fiber.stride}")
                noun = "index" if fiber.count == 1 else "indices"
            else:
                fiber = multiplier_fiber(args.c, args.k, args.value)
                noun = "multiplier" if fiber.count == 1 else "multipliers"
            _print_classes(fiber, noun)
        elif args.root_only:
            print(lower_from_multiplier(args.c, args.k, args.value))
        elif args.lower is None:
            print(*decode_multiplier(args.c, args.k, args.value), sep="\t")
        else:
            print("yes" if on_dyadic_orbit(args.c, args.k, args.lower, args.value) else "no")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
