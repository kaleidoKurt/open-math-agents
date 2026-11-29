"""Exact residue weights for three consecutive split levels of a centered cubic."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, log
from cubic_shapes import prime_divisors


@lru_cache(maxsize=None)
def cosets(modulus):
    units = {i for i in range(1, modulus) if gcd(i, modulus) == 1}
    squares = {i*i % modulus for i in units}
    fractions = {}
    while units:
        representative = next(iter(units))
        values = {representative*i % modulus for i in squares}
        weight = Fraction(sum(2*i < modulus for i in values), len(values))
        fractions.update((i, weight) for i in values)
        units.difference_update(values)
    return fractions


def failed_second(numerator, denominator, sign):
    g = gcd(numerator, denominator)
    modulus = denominator//g
    if modulus == 1:
        return int(sign > 0)
    if modulus == 2:
        return int(sign < 0)
    return cosets(modulus)[(numerator//g) % modulus]


def failed_third(numerator, denominator, sign):
    if numerator % denominator == 0:
        return int(sign > 0)
    if (2*numerator) % denominator == 0:
        return int(sign < 0)
    # Opposite units have the same second residue and complementary third residues.
    return Fraction(1, 2)


def weights(a, D, roots, b):
    w1 = w23 = 0
    for c in roots:
        assert c and (3*c*c-a*a) != 0
        first = failed_second((b-c)**2*(b+2*c), D, 3*c*c-a*a)
        third = failed_third((b-c)**3, D, c)
        w1 += first
        w23 += first*third
    zero1 = failed_second(b**3, D, -a*a)
    zero3 = failed_third(b**3, D, -a*a)
    return w1, w23, zero3, zero1*zero3


def root_classes(a, D):
    mod = 1
    roots = [0]
    for p in prime_divisors(D):
        q = p
        while D % (q*p) == 0:
            q *= p
        local = [x for x in range(q) if (x*(x-a)*(x+a)) % q == 0]
        inv = pow(mod, -1, q)
        roots = [r+mod*((v-r)*inv % q) for r in roots for v in local]
        mod *= q
    assert mod == D
    return sorted(roots)


I0 = sum(2**(1-j)*log(1+1/j) for j in range(6, 120))
J = sum(2**(1-j)*log(1+1/j) for j in range(9, 120))
I1 = log(6/5)/8 + log(10/9)/4
I2 = log(2)/2


def mean(w):
    w1, w23, z3, z23 = w
    return 8*I0 + I1*w1 + I2*w23 + J + 2*z3*(I0-J) + z23*(2*I1+I2)


def log_upper(num, den):
    z = Fraction(num-den, num+den)
    assert 0 < z < 1
    terms = 14
    partial = 2*sum(z**(2*i+1)/(2*i+1) for i in range(terms))
    return partial + 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))


def verified_example():
    roots = [-8,-7,-5,-3,0,3,5,7,8]
    b, D = 83, 120
    assert {c**3-49*c for c in roots} == {-120,0,120}
    expected = [(16,16,8),(0,0,0),(0,16,0),(0,16,0),(0,16,0),
                (0,16,0),(16,16,8),(0,16,0),(0,16,0)]
    def fails(v, sign):
        return 0 < 2*v < D or (v == 0 and sign > 0) or (2*v == D and sign < 0)
    for c, row in zip(roots, expected):
        indicators = []
        for p in range(1, D):
            if gcd(p, D) != 1:
                continue
            k = (b-c)*pow(p,-1,D) % D
            second = fails(k*k*(b+2*c) % D, 3*c*c-49)
            third = fails(k**3 % D, 3*c if c else -49)
            indicators.append((second, third, second and third))
        assert tuple(map(sum, zip(*indicators))) == row
    assert weights(7,D,[r for r in roots if r],b) == (1,Fraction(1,2),Fraction(1,2),0)
    s = sum(Fraction(1, 2**(j-1))*log_upper(j+1, j) for j in range(6,41))
    s += Fraction(1, 41*2**39)
    total = 9*s + log_upper(6,5)/8 + log_upper(10,9)/4 + log_upper(2,1)/4
    assert total < Fraction(299634, 1000000)


def search(limit):
    for x in range(1, isqrt(limit)+1):
        for y in range(x+1, isqrt(limit//x)+1):
            D = x*y*(x+y)
            if D > limit:
                break
            n = x*x+x*y+y*y
            a = isqrt(n)
            if a*a != n or gcd(x, y) != 1:
                continue
            roots = [s*r for r in (x,y,x+y,a) for s in (1,-1)]
            best = min((mean(w), b, w) for b in root_classes(a,D)
                       for w in [weights(a,D,roots,b)])
            print((x,y,a),D,best,flush=True)


if __name__ == "__main__":
    import sys
    verified_example()
    search(int(sys.argv[1]) if len(sys.argv)>1 else 10000)
