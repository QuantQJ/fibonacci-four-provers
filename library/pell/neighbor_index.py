"""Evaluate and invert the Pell sequence u(u+1) = c(c+1)v² by binary composition."""
import argparse
from decimal import Decimal


def _double(u, v):
    return 4 * u * (u + 1), 2 * (2 * u + 1) * v


def neighbor_at_index(c, index):
    """Return (u, v) at a nonnegative index, including (0, 0) at zero."""
    if c < 1 or index < 0:
        raise ValueError("Use a positive parameter and a nonnegative index")
    u, v = 0, 0
    scale = 2 * c + 1
    for bit in bin(index)[2:]:
        u, v = _double(u, v)
        if bit == "1":
            u, v = scale * u + 2 * c * (c + 1) * v + c, 2 * u + 1 + scale * v
    return u, v


def neighbor_floor(c, height):
    """Return (n, u_n, v_n) with u_n <= height < u_(n+1)."""
    if c < 1 or height < 0:
        raise ValueError("Use a positive parameter and a nonnegative height")
    powers = []
    step, a, b = 1, c, 1
    while a <= height:
        powers.append((step, a, b))
        step *= 2
        a, b = _double(a, b)

    index, u, v = 0, 0, 0
    coefficient = 2 * c * (c + 1)
    for step, a, b in reversed(powers):
        candidate = u + a + 2 * u * a + coefficient * v * b
        if candidate <= height:
            v = (2 * u + 1) * b + (2 * a + 1) * v
            u = candidate
            index += step
    return index, u, v


def neighbor_twos(c, index):
    """Return the exact exponents of 2 in u_n, u_n+1 and v_n, in that order."""
    if c < 1 or index < 1:
        raise ValueError("The valuation profile requires a positive parameter and index")

    def exponent(n):
        return (n & -n).bit_length() - 1

    e = exponent(index)
    lower, upper = exponent(c), exponent(c + 1)
    if e == 0:
        return lower, upper, 0
    return lower + upper + 2 * e, 0, e


def _decimal_integer(text):
    digits = text[1:] if text.startswith(("+", "-")) else text
    if not digits.isdecimal():
        raise argparse.ArgumentTypeError("expected a decimal integer")
    return int(Decimal(text))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("c", type=_decimal_integer)
    parser.add_argument("value", type=_decimal_integer, help="candidate lower neighbor, or an index for --at-index or --twos")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--twos", action="store_true", help="print the exponents of 2 in u, u+1 and v at a positive index")
    modes.add_argument("--at-index", action="store_true", help="print u, u+1 and v at this index")
    args = parser.parse_args()
    try:
        if args.twos:
            print(*neighbor_twos(args.c, args.value), sep="\t")
        elif args.at_index:
            u, v = neighbor_at_index(args.c, args.value)
            print(Decimal(u), Decimal(u + 1), Decimal(v), sep="\t")
        else:
            n, u, _ = neighbor_floor(args.c, args.value)
            if u == args.value:
                print(n)
            else:
                print(f"No exact index. The value lies between indices {n} and {n + 1}.")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
