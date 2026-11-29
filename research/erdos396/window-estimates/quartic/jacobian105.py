"""Exact 2-descent bound and point counts for the genus-two curve at 105.

Run with Python 3.8+ using python3 -I -S -B jacobian105.py.
The local witnesses and the global S-unit list are justified in Jacobian105.md.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod


ONE = (1, 0)
ALPHA = (18, -4)                 # 18 - 4 sqrt(-6)
ROOTS = (0, 4, -69)
BAD = (2, 3, 5, 7, 23, 73)
Q_GENERATORS = (-1, *BAD)
K_GENERATORS = ((-1, 0), (2, 0), (0, 1), (2, 1), (2, -1),
                (1, 1), (1, -1), (7, 2), (7, -2), (23, 0))
SPLIT = {p: tuple(r for r in range(p) if (r*r + 6) % p == 0)
         for p in (5, 7, 73)}
WITNESSES = {
    2: (0, 4, F(-4, 3), F(-3, 4), "gaussian"),
    3: (0, -69, -1),
    5: (0, 4, -69, -2),
    7: (0, 4, -69, -1),
    23: (0, 1, F(-1, 2)),
    73: (4, -69, -1, F(-5, 2)),
}


def add(z, w):
    return (z[0] + w[0], z[1] + w[1])


def mul(z, w, radicand=-6):
    return (z[0]*w[0] + radicand*z[1]*w[1], z[0]*w[1] + z[1]*w[0])


def poly(x):
    return x*(x-4)*(x+69)*(x*x-36*x+420)


def poly_in_extension(x, radicand):
    a = mul(mul(x, add(x, (-4, 0)), radicand), add(x, (69, 0)), radicand)
    b = add(mul(x, add(x, (-36, 0)), radicand), (420, 0))
    return mul(a, b, radicand)


def valuation(x, p):
    assert x
    n, d = F(x).as_integer_ratio()
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def residue(x, modulus):
    n, d = F(x).as_integer_ratio()
    return n * pow(d, -1, modulus) % modulus


def qclass(p, x):
    v = valuation(x, p)
    u = F(x) / F(p)**v
    if p == 2:
        return 4*(v % 2) + residue(u, 8)//2
    return 2*(v % 2) + int(pow(residue(u, p), (p-1)//2, p) != 1)


@lru_cache(None)
def dyadic_unit_coordinates():
    def modulo(z):
        return tuple(c % 8 for c in z)
    units = set(product(range(1, 8, 2), range(8)))
    squares = {modulo(mul(u, u)) for u in units}
    canonical = {v: min(modulo(mul(v, s)) for s in squares) for v in units}
    coords = {ONE: 0}
    for g in sorted(set(canonical.values())):
        if g in coords:
            continue
        bit = len(coords)
        coords.update({canonical[modulo(mul(u, g))]: v ^ bit
                       for u, v in list(coords.items())})
    assert len(coords) == 8
    return {u: coords[canonical[u]] for u in units}


def kclass(p, z, root=None):
    # Clearing both rational denominators by a rational square preserves class.
    a, b = map(F, z)
    scale = (a.denominator*b.denominator)**2
    a, b = int(a*scale), int(b*scale)
    assert a or b
    if root is not None:
        # Hensel lift until just beyond the valuation of a+b*sqrt(-6).
        modulus = p
        lift = root
        v = 0
        while (a+b*lift) % modulus == 0:
            lift += modulus * ((-(lift*lift+6)//modulus)*pow(2*lift, -1, p) % p)
            v += 1
            modulus *= p
        unit = ((a+b*lift) % modulus) // p**v
        return 2*(v % 2) + int(pow(unit, (p-1)//2, p) != 1)
    norm = a*a + 6*b*b
    if p == 23:
        v = min(valuation(c, p) for c in (a, b) if c)
        unit_norm = norm // p**(2*v)
        return 2*(v % 2) + int(pow(unit_norm, (p-1)//2, p) != 1)
    assert p in (2, 3)
    v = valuation(norm, p)
    for _ in range(v):
        a, b = b, -F(a, 6)           # divide by the uniformizer sqrt(-6)
    if p == 3:
        return 2*(v % 2) + int(residue(a, 3) != 1)
    unit = (residue(a, 8), residue(b, 8))
    return 8*(v % 2) + dyadic_unit_coordinates()[unit]


def localization(p, values):
    # Reserve 3 bits per Q component and 4 per quadratic-field component.
    a, b, c, z = values
    result = qclass(p, a) | (qclass(p, b) << 3) | (qclass(p, c) << 6)
    if p in SPLIT:
        u, v = SPLIT[p]
        return result | (kclass(p, z, u) << 9) | (kclass(p, z, v) << 13)
    return result | (kclass(p, z) << 9)


def gaussian_divisor():
    # The conjugate pair over Q_2(i) is rational as a divisor over Q_2.
    x = (-20, 2)
    value = poly_in_extension(x, -1)
    factor = ONE
    for _ in range(10):
        factor = mul(factor, (1, 1), -1)
    unit = (-272905, -1112040)
    assert value == mul(factor, unit, -1)
    assert tuple(c % 8 for c in unit) == (7, 0)       # i^2 mod 8
    real = [(x[0]-r)**2 + x[1]**2 for r in ROOTS]
    a = (x[0]-ALPHA[0], -ALPHA[1])
    last = add(mul(a, a), (x[1]**2, 0))
    assert (*real, last) == (404, 580, 2405, (1352, -304))
    return (*real, last)


def witness(p, x):
    if x == "gaussian":
        assert p == 2
        return localization(p, gaussian_divisor())
    real = [x-r for r in ROOTS]
    if x in ROOTS:
        # At a branch point the vanishing component is replaced by f'(x).
        real[ROOTS.index(x)] = (x*x-36*x+420)*prod(x-r for r in ROOTS if r != x)
    else:
        assert qclass(p, poly(x)) == 0, (p, x)
    return localization(p, (*real, (x-ALPHA[0], -ALPHA[1])))


def remainder(vector, pivots):
    for bit in sorted(pivots, reverse=True):
        if vector & (1 << bit):
            vector ^= pivots[bit]
    return vector


def local_image(p):
    # Each witness lies in the image; known order gives equality.
    pivots = {}
    for x in WITNESSES[p]:
        v = remainder(witness(p, x), pivots)
        assert v, (p, x)
        pivots[v.bit_length()-1] = v
    expected = (4 if p in SPLIT else 3) + (2 if p == 2 else 0)
    assert len(pivots) == expected
    return pivots


def combine(columns, v):
    out = 0
    for i, c in enumerate(columns):
        if v & (1 << i):
            out ^= c
    return out


def restrict(space, columns):
    # Keep the global preimage alongside each pivot of the local quotient map.
    pivots = {}
    kernel = []
    for v in space:
        w = combine(columns, v)
        while w:
            bit = w.bit_length()-1
            if bit not in pivots:
                pivots[bit] = (w, v)
                break
            w0, v0 = pivots[bit]
            w ^= w0
            v ^= v0
        else:
            kernel.append(v)
    return kernel


def rank_certificate():
    basis = ([(q, 1, q, ONE) for q in Q_GENERATORS]
             + [(1, q, q, ONE) for q in Q_GENERATORS]
             + [(1, 1, a*a+6*b*b, (a, b)) for a, b in K_GENERATORS])
    assert len(basis) == 24
    space = [1 << j for j in range(len(basis))]
    for p, expected in zip(BAD, (19, 16, 12, 8, 5, 3)):
        loc = local_image(p)
        columns = [remainder(localization(p, g), loc) for g in basis]
        space = restrict(space, columns)
        assert len(space) == expected, (p, space)
        print(f"p={p:2}  local dimension {len(loc)}  global dimension {len(space)}")


def curve_counts(p):
    field = list(product(range(p), repeat=2))
    d = next(a for a in range(2, p) if pow(a, (p-1)//2, p) != 1)
    squares = {tuple(c % p for c in mul(x, x, d)) for x in field}
    n2 = 1
    for x in field:
        y2 = tuple(c % p for c in poly_in_extension(x, d))
        n2 += 1 if y2 == (0, 0) else 2*int(y2 in squares)
    n1 = 1
    base_squares = {x*x % p for x in range(p)}
    for x in range(p):
        y2 = poly(x) % p
        n1 += 1 if y2 == 0 else 2*int(y2 in base_squares)
    return n1, n2, (n1*n1+n2)//2 - p


if __name__ == "__main__":
    rank_certificate()
    for p, values in [(17, (18, 270, 280)), (19, (8, 358, 192))]:
        actual = curve_counts(p)
        assert actual == values
        print(f"p={p}  #C(Fp), #C(Fp^2), #J(Fp) = {actual}")
