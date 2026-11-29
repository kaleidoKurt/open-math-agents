"""CRT-defined finite sample and exact row factorizations for the 193 pullback."""
from math import gcd

D, K = 72502724, 1177191677
PERIOD = 51840*D
PRIME_POWERS = (512,81,5,7,73,79,449)
CLASSES = (12709,13211,38629,39131)


def roots(r):
    residues, modulus = [0], 1
    for q in PRIME_POWERS:
        local = [i for i in range(q) if (193*i*i-K-D*r)%q == 0]
        residues = [j + modulus*((i-j)*pow(modulus,-1,q)%q)
                    for j in residues for i in local]
        modulus *= q
    assert modulus == PERIOD
    return sorted(residues)


def sample():
    return sorted({min(v, PERIOD-v) for r in CLASSES for v in roots(r)})


def make(v):
    t, rem = divmod(193*v*v-K,D)
    assert rem == 0 and t%51840 in CLASSES
    a, rem = divmod(73*t*t-7093,180)
    assert rem == 0
    m, rem = divmod(a*a-109,12)
    assert rem == 0
    n, rem = divmod(m*m-73,24)
    assert rem == 0
    return t,a,m,n


def H(v):
    return (((37249*v-123592182)*v-249356557384)*v+1105557453055734)*v-856293297149965113


def row_parts(v):
    t, a, m, n = make(v)
    raw = (
        [73*t*t+s*1314*t+5813 for s in (1,-1)] +
        [73*t*t+s*146*t-8027 for s in (1,-1)],
        [H(v),H(-v),a-5,a+5],
        [a-13,a+13,a-7,a+7],
        [a-11,a+11,m+1],
    )
    for j, parts in enumerate(raw):
        left = n+j
        row = []
        for piece in parts:
            divisor = gcd(left,piece)
            left //= divisor
            row.append(divisor)
        assert left == 1
        yield row


def carries(n,p):
    power = p
    marks = []
    while power <= 2*n:
        marks.append(int(2*(n%power) >= power))
        power *= p
    return marks


def valuation(n,p):
    e = 0
    while n%p == 0:
        e += 1
        n //= p
    return e
