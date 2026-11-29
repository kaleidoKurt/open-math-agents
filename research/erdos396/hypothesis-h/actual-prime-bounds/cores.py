"""Exact, standard-library checks for SignedCores.md."""

from fractions import Fraction
from functools import cache
from math import comb, isqrt


def trim(coefficients):
    coefficients = list(coefficients)
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def multiply(left, right):
    if not left or not right:
        return []
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return trim(result)


def monic_division(dividend, divisor):
    assert divisor[-1] == 1
    remainder = trim(dividend)
    quotient = [0] * max(0, len(remainder) - len(divisor) + 1)
    while len(remainder) >= len(divisor):
        offset = len(remainder) - len(divisor)
        coefficient = remainder[-1]
        quotient[offset] = coefficient
        for i, value in enumerate(divisor):
            remainder[offset + i] -= coefficient * value
        remainder = trim(remainder)
    # Check independently that the original polynomial is reconstructed.
    rebuilt = multiply(divisor, quotient)
    rebuilt.extend([0] * max(0, len(remainder) - len(rebuilt)))
    for i, value in enumerate(remainder):
        rebuilt[i] += value
    assert trim(rebuilt) == trim(dividend)
    return trim(quotient), remainder


def power_plus_one(n):
    return [1] + [0] * (n - 1) + [1]


@cache
def cyclotomic_twice(s):
    assert s % 2 == 1
    result = power_plus_one(s)
    for divisor in range(1, s):
        if s % divisor == 0:
            result, remainder = monic_division(result, cyclotomic_twice(divisor))
            assert not remainder
    return tuple(result)


def verify_core(core):
    rows = []
    for s in range(1, core + 1):
        if core % s:
            continue
        H = cyclotomic_twice(s)
        quotient, remainder = monic_division(power_plus_one(s), H)
        assert not remainder
        if s < core:
            assert len(quotient) < len(H)
            _, digit = monic_division(multiply(quotient, quotient), H)
            assert digit[-1] > 0
            k = 3
        else:
            _, digit = monic_division(quotient, H)
            assert digit[-1] < 0
            k = 2
        d = len(H) - 1
        rows.append((s, d, len(digit) - 1, digit[-1], Fraction(d + 1 - len(digit), k * d)))
    return rows


def symmetric_certificate(s):
    H = cyclotomic_twice(s)
    quotient, remainder = monic_division(power_plus_one(s), H)
    assert not remainder
    # The kth coefficient vector multiplies binomial(m,k). Reading the
    # top polynomial degree first is essential before comparing powers of m.
    powers = [[1]]
    for j in range(1, 21):
        powers.append(multiply(powers[-1], quotient))
        terms = {}
        for k in range(1, j + 1):
            source = powers[k]
            for _ in range(j - k):
                source, _ = monic_division(source, H)
            _, row = monic_division(source, H)
            if row:
                terms[k] = [(-1)**(k + 1) * value for value in row]
        if not terms:
            continue
        degree = max(len(row) - 1 for row in terms.values())
        top_slice = {k: row[-1] for k, row in terms.items()
                     if len(row) == degree + 1}
        if degree % 2 and top_slice[max(top_slice)] < 0:
            return j, degree, top_slice
    raise AssertionError(f"no negative odd leading term through level 20 for s={s}")


def exp_bounds(x, degree):
    term = Fraction(1)
    partial = term
    for k in range(1, degree + 1):
        term *= x / k
        partial += term
    next_term = term * x / (degree + 1)
    ratio = x / (degree + 2)
    assert 0 < ratio < 1
    return partial, partial + next_term / (1 - ratio)


def verify_size_limits():
    h2000 = sum((Fraction(1, k) for k in range(1, 2001)), Fraction(0))
    assert h2000 < Fraction(81784, 10000)
    assert exp_bounds(Fraction(81784, 10000), 60)[1] < 2000 * Fraction(1782, 1000)
    assert exp_bounds(Fraction(2303, 1000), 20)[0] > 10
    for largest_digit_bound, extra in ((170_000, Fraction(3, 2)), (255_000, 1)):
        log_upper = largest_digit_bound * Fraction(2303, 1000) + 1
        assert extra * Fraction(1782, 2000) * log_upper < 2**19


def carry_count(n, p):
    total = 0
    incoming = 0
    while n:
        n, digit = divmod(n, p)
        incoming = (2 * digit + incoming) // p
        total += incoming
    return total


if __name__ == "__main__":
    # Directly check the example in Sample165.lean at every claimed input.
    # Phi_22(14) = (14^11 + 1)/(14 + 1).
    sample_prime = 11737870057
    assert all(sample_prime % d for d in range(2, isqrt(sample_prime) + 1))
    assert 14**11 + 1 == 15 * 23 * sample_prime
    assert all(carry_count(14**165 + 1 + j, sample_prime) >= 1 for j in range(-14, 15))
    print("Verified all 29 inputs of the exponent-165 prime-divisor example.")
    rows = verify_core(165)
    assert min(r[-1] for r in rows) == Fraction(1, 160)
    for s, d, digit_degree, leading, margin in rows:
        print(f"s={s:3} d={d:2}: residue degree {digit_degree:2}, "
              f"leading coefficient {leading:2}, cofactor exponent {margin}")
    for s, j, degree, leading in [(3, 2, 1, -3), (5, 4, 3, -5), (11, 10, 9, -11),
                                  (15, 2, 7, -18), (33, 2, 15, -3), (55, 4, 39, -1905),
                                  (165, 1, 79, -1)]:
        certificate = symmetric_certificate(s)
        assert certificate == (j, degree, {j: leading})
        print("symmetric certificate", s, certificate)
    H105 = cyclotomic_twice(105)
    current = power_plus_one(105)
    signatures = []
    while current:
        current, digit = monic_division(current, H105)
        if digit:
            signatures.append((len(digit) - 1, digit[-1]))
    assert signatures == [(47, 3), (9, 1)]
    gamma = 165
    z = 1 + 2**gamma
    midpoint = z**gamma
    population = sum(comb(gamma, i).bit_count() for i in range(1, gamma + 1))
    assert [(midpoint + h).bit_count() for h in (-2, -1, 1)] == [
        gamma + population - 1, population, population + 1]
    assert population >= gamma + 3
    assert all((midpoint - 1) * (midpoint + 1) % p for p in (3, 5, 11))
    verify_size_limits()
    print("Verified the 170000 and 255000 decimal-digit obstructions.")
    p, q = 47, 59
    assert all(n % d for n in (p, q) for d in range(2, isqrt(n) + 1))
    center = (p * q)**3
    for shift in range(-5, 6):
        for prime in (p, q):
            assert carry_count(center + shift, prime) >= 3 * (1 + (shift < 0))
    print("Both actual parameter primes pass at all eleven shifts of (47*59)^3.")
    for D in (1, 3, 5):
        prime = 2 * max(comb(D, j) for j in range(D + 1)) + 1
        while any(prime % d == 0 for d in range(2, prime)):
            prime += 2
        assert carry_count((prime + 1)**D - 1, prime) == 0
    print("Verified concrete missing-prime examples at the negative unit row.")
