"""Rational constants and a direct trial-division Kummer check for FourthSite.md."""

from collections import Counter
from fractions import Fraction as F


def log_bounds(value, terms=20):
    z = (value - 1) / (value + 1)
    lower = sum(2 * z ** (2*k+1) / (2*k+1) for k in range(terms))
    return lower, lower + 2 * z ** (2*terms+1) / ((2*terms+1) * (1-z*z))


def upper_cost(c, stop=40):
    value = F(0)
    for j in range(1, stop):
        ratio = min(F(j+1, j), (j+1)*c)
        if ratio > 1:
            value += F(1, 2**(j-1)) * log_bounds(ratio)[1]
    return value + F(1, stop * 2**(stop-2))


def factors(n):
    result = Counter()
    divisor = 2
    while divisor**2 <= n:
        while n % divisor == 0:
            result[divisor] += 1
            n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        result[n] += 1
    return result


def supply(base, p):
    def factorial_exponent(n):
        total = 0
        while n:
            n //= p
            total += n
        return total
    return factorial_exponent(2*base) - 2*factorial_exponent(base)


def square_deficits(base, width):
    demand = Counter()
    for offset in range(1, width + 1):
        demand.update(factors(base + offset))
    return {p: 2*v - supply(base, p) for p, v in demand.items() if 2*v > supply(base, p)}


if __name__ == '__main__':
    triple_lower = 1 - F(5,12)*log_bounds(F(3))[1] - 6*upper_cost(F(1,4))
    assert triple_lower > F(25503932, 10**8)
    for beta, k, target in [(F(4,5), 1, F(44090,10**6)),
                            (F(81,100), 1, F(37879,10**6)),
                            (F(873,1000), 1, F(428,10**6)),
                            (F(2,3), 2, F(15463,10**6)),
                            (F(677,1000), 2, F(81,10**6))]:
        assert triple_lower - k*upper_cost(beta/2) > target
        print(f'{k} flank(s), beta={beta}, lower proportion > {target}')
    m = 840*56 + 391
    a = (m*m-2521)//840
    assert (m, a) == (47431, 2678211)
    assert square_deficits(a,3) == {}
    for flank in (a, a+4):
        fs = factors(flank)
        assert max(fs)**5 <= m**4
        print(flank, dict(sorted(fs.items())), dict((p, supply(flank,p)) for p in sorted(fs)))
    assert square_deficits(a-1,4) == {3:1, 7:1, 353:1}
    assert square_deficits(a,4) == {197:1, 2719:1}
    print('Verified the full triple and the exact deficiencies on both extensions.')
