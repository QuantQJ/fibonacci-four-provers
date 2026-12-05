"""Determine the Fibonacci period modulo p squared from a certified period modulo p."""
import argparse

from .count_moduli import fib_pair, prime_powers


def square_period(p, q):
    """Return (F_q modulo p squared, exact period modulo p squared)."""
    if p <= 2 or next(prime_powers(p)) != (p, 1):
        raise ValueError("p must be an odd prime")
    if q < 1 or fib_pair(q, p) != (0, 1):
        raise ValueError("q must return the Fibonacci pair modulo p")
    for factor, _ in prime_powers(q):
        if fib_pair(q // factor, p) == (0, 1):
            raise ValueError("q is a return but is not the exact period modulo p")

    residue, _ = fib_pair(q, p * p)
    return residue, q if residue == 0 else p * q


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, help="odd prime")
    parser.add_argument("q", type=int, help="candidate exact period modulo p")
    args = parser.parse_args()
    try:
        residue, period = square_period(args.p, args.q)
    except ValueError as error:
        parser.error(str(error))
    modulus = args.p**2
    print(f"F_{args.q} mod {modulus} = {residue}")
    print(f"Exact Fibonacci period modulo {modulus} = {period}")


if __name__ == "__main__":
    main()
