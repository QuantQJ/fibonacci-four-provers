"""Reduce or compare least common multiples of Fibonacci numbers by index."""
import argparse


def reduced_indices(indices):
    """Return the sorted divisibility-maximal nonunit indices. Zero absorbs all."""
    unique = set(indices)
    if any(n < 0 for n in unique):
        raise ValueError("Fibonacci indices must be nonnegative")
    if 0 in unique:
        return (0,)
    maxima = []
    for n in sorted(unique - {1, 2}, reverse=True):
        if all(m % n for m in maxima):
            maxima.append(n)
    return tuple(reversed(maxima))


def lcm_divides(left, right):
    """Test divisibility of the represented lcms without computing Fibonacci values."""
    xs, ys = reduced_indices(left), reduced_indices(right)
    if ys == (0,):
        return True
    if xs == (0,):
        return False
    return all(any(m % n == 0 for m in ys) for n in xs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indices", type=int, nargs="*", help="Fibonacci indices to reduce")
    parser.add_argument("--divides", metavar="INDEX", type=int, nargs="*",
                        help="test whether the left lcm divides this list's lcm")
    args = parser.parse_args()
    try:
        if args.divides is None:
            print(list(reduced_indices(args.indices)))
        else:
            print("yes" if lcm_divides(args.indices, args.divides) else "no")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
