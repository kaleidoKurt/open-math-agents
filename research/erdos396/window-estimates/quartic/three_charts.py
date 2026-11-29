"""Exact signed-prime counts for primitive quadratic three-position families."""
from fractions import Fraction
from functools import lru_cache
from math import gcd
import sys


def prime_powers(number):
    powers = []
    candidate = 2
    while candidate * candidate <= number:
        power = 1
        while number % candidate == 0:
            power *= candidate
            number //= candidate
        if power > 1:
            powers.append((candidate, power))
        candidate += 1 if candidate == 2 else 2
    if number > 1:
        powers.append((number, number))
    return powers


@lru_cache(None)
def totient(modulus):
    value = modulus
    for prime, _ in prime_powers(modulus):
        value = value // prime * (prime - 1)
    return value


def square_roots_of_one(modulus):
    result, period = [0], 1
    for prime, power in prime_powers(modulus):
        roots = {1 % power, -1 % power}
        if prime == 2 and power >= 8:
            roots.update((power // 2 - 1, power // 2 + 1))
        inverse = pow(period, -1, power)
        result = [a + period * ((b - a) * inverse % power)
                  for a in result for b in roots]
        period *= power
    return result


@lru_cache(None)
def lower_half_count(modulus, numerator):
    if modulus % 16 == 0:
        # Multiplication by a square shifts an odd residue by modulus/2.
        return totient(modulus) // 2
    return sum(1 for unit in range(1, modulus)
               if gcd(unit, modulus) == 1 and
               2 * (numerator * unit * unit % modulus) < modulus)


def adverse_count(modulus, residue, signed_root):
    divisor = gcd(residue + signed_root, modulus)
    common = gcd(divisor**2, modulus)
    reduced = modulus // common
    if reduced == 1:
        return totient(modulus) * (signed_root < 0)
    if reduced == 2:
        return totient(modulus) * (signed_root > 0)
    numerator = divisor**2 // common % reduced
    return totient(modulus) // totient(reduced) * lower_half_count(reduced, numerator)


def triples(limit):
    r = 2
    while 4 * r * (r*r - 1) <= limit:
        for s in range(1, r):
            if (r-s) % 2 == 0 or gcd(r, s) != 1:
                continue
            u, v = r*r - s*s, 2*r*s
            step = 2*u*v
            if step <= limit:
                yield step, (abs(u-v), r*r+s*s, u+v)
        r += 1


def optimum(step, roots):
    least, best = 6 * totient(step) + 1, None
    for unity in square_roots_of_one(step):
        residue = roots[1] * unity % step
        score = sum(adverse_count(step, residue, sign * root)
                    for root in roots for sign in (1, -1))
        if (score, residue) < (least, best if best is not None else step):
            least, best = score, residue
    return Fraction(least, totient(step)), best


def log_interval(x, terms=18):
    w = (x - 1) / (x + 1)
    lower = sum(2*w**(2*i+1)/(2*i+1) for i in range(terms))
    return lower, lower + 2*w**(2*terms+1)/((2*terms+1)*(1-w*w))


def union_threshold():
    log_three = log_interval(Fraction(3))
    series_lo = series_hi = Fraction(0)
    cutoff = 25
    for j in range(4, cutoff):
        lo, hi = log_interval(Fraction(j+1, j))
        series_lo += lo / 2**(j-1)
        series_hi += hi / 2**(j-1)
    series_hi += Fraction(1, cutoff * 2**(cutoff-2))
    return (2 * (1 - 6*series_hi) / log_three[1],
            2 * (1 - 6*series_lo) / log_three[0])


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    low, high = union_threshold()
    assert Fraction(12976269, 10000000) < low < high < Fraction(12976270, 10000000)
    for residue in (391, 811):
        signed = [adverse_count(840, residue, c) for c in (1, -1, 29, -29, 41, -41)]
        assert signed == [0, 64, 0, 64, 32, 0] and totient(840) == 192
    tested = 0
    for step, roots in sorted(triples(limit)):
        budget, residue = optimum(step, roots)
        tested += 1
        if low <= budget <= high:
            raise ValueError("more logarithm precision required")
        if budget < low:
            print(step, roots, residue, budget, flush=True)
    print("primitive triples tested:", tested, "through step", limit)
