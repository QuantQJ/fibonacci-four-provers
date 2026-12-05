"""Recognize a Lucas number and recover its index and the Fibonacci number at that index."""
import argparse
from math import isqrt


def lucas_membership(value):
    """Return (n, F_n) when value = L_n, or None when it is outside the sequence."""
    if value < 0:
        return None
    quotient, residue = divmod(value * value, 5)
    if residue not in (1, 4):
        return None
    candidate = quotient + (residue == 1)
    fibonacci = isqrt(candidate)
    if fibonacci * fibonacci != candidate:
        return None

    # The pair represents a + b*phi with trace value and b = F_n.
    a, b = (value - fibonacci) // 2, fibonacci
    index = 0
    while b:
        a, b = b - a, a
        index += 1
    return index, fibonacci


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("value", type=int)
    args = parser.parse_args()
    match = lucas_membership(args.value)
    if match is None:
        print(f"{args.value} is not a Lucas number")
    else:
        index, fibonacci = match
        print(f"L_{index} = {args.value}")
        print(f"F_{index} = {fibonacci}")


if __name__ == "__main__":
    main()
