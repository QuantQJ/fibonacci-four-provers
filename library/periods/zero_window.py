"""Count Fibonacci zeros in an index interval and find the exact Pisano period."""
import argparse

from .count_moduli import fib_pair, prime_powers


def rank_certificate(modulus, rank):
    """Return F_(rank+1) modulo modulus and the residues certifying the first zero."""
    if modulus < 1:
        raise ValueError("The modulus must be positive")
    if rank < 1:
        raise ValueError("The rank must be positive")
    residue, next_residue = fib_pair(rank, modulus)
    if residue:
        raise ValueError(f"F_{rank} is {residue} modulo {modulus}")
    checks = [(rank, residue)]
    for prime, _ in prime_powers(rank):
        index = rank // prime
        residue = fib_pair(index, modulus)[0]
        if residue == 0:
            raise ValueError(f"{modulus} already divides F_{index}")
        checks.append((index, residue))
    return next_residue, checks


def zero_window(modulus, start, length, rank=None):
    """Return (rank, period, number of zero terms at start+1 through start+length)."""
    if modulus < 1 or min(start, length) < 0:
        raise ValueError("Use a positive modulus and a nonnegative start and length")
    if rank is None:
        rank = 1
        residue = next_residue = 1 % modulus
        while residue:
            residue, next_residue = next_residue, (residue + next_residue) % modulus
            rank += 1
    else:
        next_residue, _ = rank_certificate(modulus, rank)

    if modulus > 2 and rank % 2:
        period = 4 * rank
    elif next_residue == 1 % modulus:
        period = rank
    else:
        period = 2 * rank
    count = (start + length) // rank - start // rank
    return rank, period, count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modulus", type=int)
    parser.add_argument("start", type=int, help="excluded left endpoint")
    parser.add_argument("length", type=int, help="number of consecutive indices")
    parser.add_argument("--rank", type=int, help="certify a candidate first zero using prime cofactors")
    args = parser.parse_args()
    try:
        rank, period, count = zero_window(args.modulus, args.start, args.length, args.rank)
    except ValueError as error:
        parser.error(str(error))
    print(f"First positive zero index = {rank}")
    print(f"Exact Pisano period = {period}")
    print(f"Zeros in ({args.start}, {args.start + args.length}] = {count}")


if __name__ == "__main__":
    main()
