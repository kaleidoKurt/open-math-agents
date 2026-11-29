"""Exact arithmetic for the 73 pullback, independent of third-party libraries."""
from fractions import Fraction as F
from math import gcd, isqrt, prod


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return p


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return trim(out)


def minus_constant(p, c):
    return [p[0]-c, *p[1:]]


def rem(p, q):
    p = trim(p)
    while len(p) >= len(q):
        i = len(p)-len(q)
        coeff = F(p[-1], q[-1])
        for j, v in enumerate(q):
            p[i+j] -= coeff*v
        p = trim(p)
    return p


def derivative(p):
    return [i*x for i, x in enumerate(p) if i]


def at(p, t):
    return sum(c*t**j for j, c in enumerate(p))


def ord_fact(n, p):
    result = 0
    while n:
        n //= p
        result += n
    return result


def kappa(n, p):
    phase = n
    count = incoming = 0
    while phase:
        phase, d = divmod(phase, p)
        incoming = (2*d+incoming)//p
        count += incoming
    assert count == ord_fact(2*n, p)-2*ord_fact(n, p)
    return count


def setup(t):
    a, ra = divmod(73*t*t-7093, 180)
    m, rm = divmod(a*a-109, 12)
    n, rn = divmod(m*m-73, 24)
    assert ra == rm == rn == 0 and a%288 == 23
    return a, m, n


def main():
    A = [-7093, 0, 73]
    residual = [[5813, -1314, 73], [5813, 1314, 73],
                [-8027, -146, 73], [-8027, 146, 73]]
    for sign, pair in ((1, residual[:2]), (-1, residual[2:])):
        c = minus_constant(A, -sign*6*180)
        assert minus_constant(mul(c,c), 73*180**2) == mul(*pair)
    classes = [t for t in range(51840) if (73*t*t-11233)%51840 == 0]
    contents = {t: [gcd(*(at(p,t+51840*u) for u in range(3))) for p in residual]
                for t in classes}
    good = [t for t in classes if min(contents[t]) >= 800]
    assert good == [12709, 13211, 38629, 39131]
    print("Classes and fixed divisors", [(t, contents[t]) for t in good])
    square = mul(A, A)
    quartics = [minus_constant(square, k*180**2) for k in (97,193)]
    for f in quartics:
        assert f[0] > 0 and isqrt(f[0])**2 != f[0]
    simple = [minus_constant(A,180*r) for r in (5,-5,7,-7,11,-11,13,-13)]
    for c,b,a in simple+residual:
        disc = b*b-4*a*c
        assert disc > 0 and isqrt(disc)**2 != disc
    sub = minus_constant(square,109*180**2)
    site_poly = mul(sub,sub)
    for f in simple + quartics + residual:
        marks = []
        derivative_poly = site_poly
        for j in range(2,9):
            derivative_poly = derivative(derivative_poly)
            if len(rem(derivative_poly, f)) >= 2:
                marks.append(j)
        assert marks == ([2,4,6,8] if f in simple else list(range(2,9)))
    # For x>0, log(1+x) < x - x^2/2 + x^3/3.
    I = F(0)
    for h in range(8,41):
        x = F(1,h)
        I += (x-x**2/2+x**3/3) / 2**(h-8)
    I += F(1,41*2**32)
    bound = 1-(F(8,16)+F(6,128))*I
    print("Certified lower probability exceeds", str((bound*10**6).__floor__()/10**6))
    assert bound > F(882641,1000000)
    assert 1-(F(16,16)+F(16,128))*I > F(3,4)
    a, m, n = setup(13211)
    assert n == 7262936709022044604651069048
    rows = [
        {2:3, 23:1, 67:1, 839:1, 1097:1, 9199:1, 15923489:1, 4369907:1},
        {7:2, 11:1, 17:1, 31:1, 79:1, 227:1, 257:1, 1019:1, 2909:1, 1871582183:1},
        {2:1, 3:1, 5:2, 13:1, 340297:1, 655387:1, 2359393:1, 7078177:1},
        {61:1, 163:1, 631:1, 2069:1, 3929:1, 36187:1, 56087:1, 70163:1},
    ]
    for i, fs in enumerate(rows):
        assert prod(p**e for p,e in fs.items()) == n+i
        for p,e in fs.items():
            assert p >= 2 and all(p%q for q in range(2,isqrt(p)+1))
            assert kappa(n+i,p) >= e
    for p in set().union(*rows):
        v = sum(fs.get(p,0) for fs in rows)
        assert kappa(n+3,p) >= v and kappa(n-1,p) >= 2*v
    print("Four self sites, descending product, and squared rising product pass at", n)
    a, m, n = setup(12709)
    for i, p in ((0,14740889),(2,10917461)):
        assert 12709 < p < a and (n+i)%p == 0 and kappa(n+i,p) == 0
        assert all(p%q for q in range(2,isqrt(p)+1))
    print("Two actual remaining middle-range failures at T=12709")


if __name__ == "__main__":
    main()
