"""Certify split-cubic exclusions by rational 2-isogeny descent on three discriminants."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt


@lru_cache(maxsize=None)
def prime_divisors(n):
    result = []
    n = abs(n)
    p = 2
    while p*p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result.append(n)
    return tuple(result)


@lru_cache(maxsize=None)
def modular_data(q):
    return ({x*x % q for x in range(q)}, tuple((x*x % q, pow(x, 4, q)) for x in range(q)))


def locally_possible(d, a, b, q):
    # For primitive U,V one is a unit modulo the prime power q.
    squares, powers = modular_data(q)
    e = (b // d) % q
    d, a = d % q, a % q
    return any((d*x4 + a*x2 + e) % q in squares or
               (e*x4 + a*x2 + d) % q in squares for x2, x4 in powers)


def image_candidates(a, b):
    possible = [1]
    for p in prime_divisors(b):
        possible += [p*u for u in possible]
    if not (b > 0 and (a <= 0 or a*a < 4*b)):
        possible += [-u for u in possible]
    bad = set(prime_divisors(b)) | set(prime_divisors(a*a-4*b)) | {2}
    moduli = [8, 16, 32, 64, 128, 256]
    for p in sorted(bad - {2}):
        power = p
        while power <= 1000:
            moduli.append(power)
            power *= p
    return tuple(d for d in possible if all(locally_possible(d, a, b, q) for q in sorted(set(moduli))))


def torsion_bound(d, e):
    primes = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    data = []
    for p in primes:
        if (d*e*(e-d)) % p == 0:
            continue
        squares = {(y*y) % p for y in range(1, p)}
        count = 1
        for x in range(p):
            rhs = x*(x-d)*(x-e) % p
            count += 1 if rhs == 0 else 2*int(rhs in squares)
        data.append((p, count))
    if len(data) < 2:
        return None
    p0, n0 = data[0]
    n1 = data[1][1]
    bound = n0
    while n1 % p0 == 0:
        n1 //= p0
        bound *= p0
    for p, count in data:
        enlarged = count
        while (bound // gcd(bound, enlarged)) % p == 0:
            enlarged *= p
        bound = gcd(bound, enlarged)
    return bound


@lru_cache(maxsize=None)
def rank_zero(d, e):
    """Certify rank zero for y^2=x(x-d)(x-e) via any of its three isogenies."""
    assert 0 < d < e
    # Scale away a common square from both differences.
    common = gcd(d, e)
    scale = 1
    for p in prime_divisors(common):
        while common % (p*p) == 0:
            scale *= p
            common //= p*p
    if scale > 1:
        return rank_zero(d//(scale*scale), e//(scale*scale))
    for r, s, t in ((0, d, e), (d, 0, e), (e, 0, d)):
        a, b = 2*r-s-t, (r-s)*(r-t)
        direct = image_candidates(a, b)
        dual = image_candidates(-2*a, a*a-4*b)
        if len(direct)*len(dual) <= 4:
            assert len(direct)*len(dual) == 4
            return True
    return False


def excludes(d, e):
    if torsion_bound(d, e) != 4 or not rank_zero(d, e):
        return False
    # Only x=e could have all three differences nonnegative and a zero ordinate.
    return isqrt(e)**2 != e or isqrt(e-d)**2 != e-d


def check_shape(h):
    a, b = h.numerator, h.denominator
    levels = [a+i*b for i in range(4)]
    magnitudes = {abs(x) for x in levels}
    if any(x and 3*x in magnitudes for x in magnitudes):
        return "ratio three"
    constants = sorted({3*x*x for x in levels})
    for left, mid, right in combinations(constants, 3):
        if excludes(mid-left, right-left):
            return "discriminants"
    return "undecided"


if __name__ == "__main__":
    assert image_candidates(-15, 36) == (1, 3)
    assert set(image_candidates(30, 81)) == {1, -3}
    assert excludes(3, 12)
    assert torsion_bound(2, 4) == 4 and rank_zero(2, 4)
    # h and -3-h describe reflected progressions. Use h >= -3/2.
    counts = {}
    unresolved = []
    for b in range(1, 9):
        for a in range(-(3*b//2), 8*b+1):
            if gcd(a, b) != 1:
                continue
            h = Fraction(a, b)
            result = check_shape(h)
            counts[result] = counts.get(result, 0) + 1
            if result == "undecided":
                unresolved.append(h)
    print(counts)
    print("Undecided shapes:", ", ".join(map(str, unresolved)))
