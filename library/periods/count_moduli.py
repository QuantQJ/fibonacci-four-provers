"""Count the positive moduli giving a Fibonacci recurrence seed a specified exact period."""
import argparse
from math import gcd, prod
from operator import index as integer_index


def prime_powers(n):
    """Yield (prime, exponent) pairs for a positive integer."""
    if n < 1:
        raise ValueError("Factorization requires a positive integer")
    divisor = 2
    while divisor * divisor <= n:
        exponent = 0
        while n % divisor == 0:
            n //= divisor
            exponent += 1
        if exponent:
            yield divisor, exponent
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        yield n, 1


def fib_pair(n, modulus=None):
    """Compute consecutive Fibonacci numbers by fast doubling, optionally modulo m."""
    if n < 0 or (modulus is not None and modulus < 1):
        raise ValueError("Use a nonnegative index and a positive modulus")
    f, g = 0, 1
    for bit in bin(n)[2:]:
        even = f * (2 * g - f)
        odd = f * f + g * g
        f, g = (even, odd) if bit == "0" else (odd, even + odd)
        if modulus is not None:
            f, g = f % modulus, g % modulus
    return f, g


def return_factor(a, b, n):
    f, next_f = fib_pair(n)
    c = next_f - 1
    return gcd(a * f + b * c, b * f + (a + b) * c)


def signed_prime_cofactors(n):
    """Return the pairs (n/s, mu(s)) for squarefree divisors s of n."""
    terms = [(n, 1)]
    for prime, _ in prime_powers(n):
        terms += [(index // prime, -sign) for index, sign in terms]
    return terms


def invert_divisor_sum(n, value_at):
    """Recover f(n) from integer totals value_at(m) = sum(f(d) for d dividing m)."""
    return sum(sign * integer_index(value_at(m)) for m, sign in signed_prime_cofactors(n))


def invert_divisor_product(n, value_at):
    """Recover a positive integer factor from products over index divisors."""
    numerator = denominator = 1
    for m, sign in signed_prime_cofactors(n):
        value = integer_index(value_at(m))
        if value < 1:
            raise ValueError("Divisor products must be positive integers")
        if sign == 1:
            numerator *= value
        else:
            denominator *= value
    quotient, remainder = divmod(numerator, denominator)
    if remainder:
        raise ArithmeticError("The signed divisor product is not an integer")
    return quotient


def exact_modulus_count(a, b, n):
    """Return the finite count, or None for the zero seed at period one."""
    if min(a, b) < 0 or n < 1:
        raise ValueError("Use nonnegative seed coordinates and a positive period")
    if a == b == 0:
        return None if n == 1 else 0

    def count_returns(step):
        factor = return_factor(a, b, step)
        return prod(exponent + 1 for _, exponent in prime_powers(factor))

    return invert_divisor_sum(n, count_returns)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, help="first seed coordinate")
    parser.add_argument("b", type=int, help="second seed coordinate")
    parser.add_argument("n", type=int, help="positive target period")
    args = parser.parse_args()
    try:
        count = exact_modulus_count(args.a, args.b, args.n)
    except ValueError as error:
        parser.error(str(error))
    print("infinitely many" if count is None else count)
