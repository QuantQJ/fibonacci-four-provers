"""Compute Fibonacci and Lucas valuations, find a prime-power rank, or certify a primitive divisor."""
import argparse

from library.periods.count_moduli import fib_pair, prime_powers
from library.periods.zero_window import rank_certificate


def positive_order(p, x):
    """Count factors of p in a positive integer."""
    if p < 2 or x < 1:
        raise ValueError("Use a base of at least two and a positive integer")
    order = 0
    while x % p == 0:
        x //= p
        order += 1
    return order


def primitive_divisor_certificate(p, r):
    """Verify that p first divides F_r and return (index, residue) for every required test."""
    if p < 2 or next(prime_powers(p)) != (p, 1):
        raise ValueError("p must be prime")
    _, checks = rank_certificate(p, r)
    return checks


def _rank_order(p, r):
    """Compute the valuation at a verified rank using only modular Fibonacci pairs."""
    # F_r is positive. Probe successive powers so an exceptional base
    # valuation is retained without materializing F_r.
    order = 1
    modulus = p * p
    while fib_pair(r, modulus)[0] == 0:
        order += 1
        modulus *= p
    return order


def prime_power_rank(p, r, exponent):
    """Return the first positive index whose Fibonacci number is divisible by p**exponent."""
    if exponent < 1:
        raise ValueError("The exponent must be positive")
    primitive_divisor_certificate(p, r)
    if p == 2:
        return 3 if exponent == 1 else 6 * 2**max(0, exponent - 3)
    return r * p**max(0, exponent - _rank_order(p, r))


def fibonacci_lucas_orders(p, r, n):
    """Return (v_p(F_n), v_p(L_n)) for a positive index and a verified rank."""
    if n < 1:
        raise ValueError("The index must be positive")
    primitive_divisor_certificate(p, r)
    if p == 2:
        if n % 6 == 0:
            return positive_order(2, n) + 2, 1
        return (1, 2) if n % 3 == 0 else (0, 0)
    if (2 * n) % r:
        return 0, 0
    order = _rank_order(p, r)
    if n % r == 0:
        return order + positive_order(p, n // r), 0
    return 0, order + positive_order(p, 2 * n // r)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, help="prime")
    parser.add_argument("r", type=int, help="candidate first positive index with p dividing F_r")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("n", type=int, nargs="?", help="positive sequence index")
    mode.add_argument("--power", type=int, metavar="E", help="find the first Fibonacci zero modulo p^E")
    mode.add_argument("--certificate", action="store_true", help="show the residues proving that p first divides F_r")
    args = parser.parse_args()
    try:
        if args.certificate:
            for index, residue in primitive_divisor_certificate(args.p, args.r):
                print(f"F_{index} mod {args.p} = {residue}")
            print(f"{args.p} is a primitive prime divisor of F_{args.r}")
            return
        if args.power is not None:
            rank = prime_power_rank(args.p, args.r, args.power)
            print(f"First positive Fibonacci zero modulo {args.p}^{args.power} is at index {rank}")
            return
        fib_order, lucas_order = fibonacci_lucas_orders(args.p, args.r, args.n)
    except ValueError as error:
        parser.error(str(error))
    print(f"v_{args.p}(F_{args.n}) = {fib_order}")
    print(f"v_{args.p}(L_{args.n}) = {lucas_order}")


if __name__ == "__main__":
    main()
