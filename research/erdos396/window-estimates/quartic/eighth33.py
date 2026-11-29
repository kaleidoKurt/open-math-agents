"""Exact certificate for the translated width-19 factors. Standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd

ONE = (1, 0)
ROOTS = ((0, 0), (-69, 0), (-18, 8))
GEN = ((-1, 0), (2, 1), (1, 1), (0, 1), (1, 2), (1, -2),
       (2, 3), (2, -3), (10, 3), (10, -3))
# Each named T_i is the two-torsion point with the i-th root as abscissa.
LOCAL = (
    ((0, 1), ("T1",), 19), ((0, -1), ("T1",), 18),
    ((2, 0), ("T0", "T1", (-1, -2), (-1, 2)), 14),
    ((3, 0), ("T0", "T1"), 12),
    ((11, 5), ("T0", "T1"), 10), ((11, 6), ("T1", (0, -1)), 8),
    ((23, 7), ("T0", "T1"), 6), ((23, 16), ("T0", (-1, 0)), 4),
    ((73, 21), ("T1", (-1, 0)), 2), ((73, 52), ("T0", "T1"), 2),
)


def mul(z, w):
    a, b = z
    c, d = w
    return a*c + 3*b*d, a*d + b*c


def sub(z, w):
    return z[0]-w[0], z[1]-w[1]


def val(a, p):
    assert a
    n, d = F(a).as_integer_ratio()
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def red(a, q):
    n, d = F(a).as_integer_ratio()
    return n*pow(d, -1, q) % q


@lru_cache(None)
def units2():
    md = lambda z: tuple(c % 8 for c in z)
    units = [v for v in product(range(8), repeat=2) if (v[0]+v[1]) % 2]
    squares = {md(mul(v, v)) for v in units}
    canonical = {v: min(md(mul(v, q)) for q in squares) for v in units}
    coords = {ONE: 0}
    for g in sorted(set(canonical.values())):
        if g in coords:
            continue
        bit = len(coords)
        coords.update({canonical[md(mul(g, z))]: value ^ bit
                       for z, value in list(coords.items())})
    assert len(coords) == 8
    return {z: coords[canonical[z]] for z in units}


def squareclass(place, z):
    p, r = place
    a, b = z
    assert a or b
    if p == 0:
        return int((a if a*a > 3*b*b else r*b) < 0)
    if p not in (2, 3):
        assert (r*r-3) % p == 0
        v, q = 0, p
        while (a+b*r) % q == 0:
            r += q*(((3-r*r)//q)*pow(2*r, -1, p) % p)
            v += 1
            q *= p
        u = (a+b*r) % q // p**v
        return 2*(v % 2) + int(pow(u, (p-1)//2, p) != 1)
    v = val(a*a-3*b*b, p)
    invpi = (F(-1, 2), F(1, 2)) if p == 2 else (0, F(1, 3))
    for _ in range(v):
        a, b = mul((a, b), invpi)
    if p == 3:
        return 2*(v % 2) + int(red(a, 3) != 1)
    return 8*(v % 2) + units2()[(red(a, 8), red(b, 8))]


def remainder(v, basis):
    for pivot in sorted(basis, reverse=True):
        if v & (1 << pivot):
            v ^= basis[pivot]
    return v


def local_image(pl, witnesses):
    out = {}
    for t in witnesses:
        if isinstance(t, str):
            i = int(t[1])
            ds = [sub(ROOTS[i], e) for e in ROOTS]
            ds[i] = mul(ds[(i+1) % 3], ds[(i+2) % 3])
        else:
            ds = [sub(t, e) for e in ROOTS]
        a, b, c = [squareclass(pl, z) for z in ds]
        assert a ^ b ^ c == 0
        v = remainder(a | (b << 4), out)
        assert v
        out[v.bit_length()-1] = v
    assert len(out) == (1 if pl[0] == 0 else 4 if pl[0] == 2 else 2)
    return out


def restrict(space, columns):
    pivots, kernel = {}, []
    for v in space:
        w = 0
        for i, col in enumerate(columns):
            if v & (1 << i):
                w ^= col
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


def rank_zero():
    gen = [(g, ONE) for g in GEN] + [(ONE, g) for g in GEN]
    space = [1 << i for i in range(len(gen))]
    for pl, witnesses, dimension in LOCAL:
        loc = local_image(pl, witnesses)
        columns = [remainder(squareclass(pl, a) | (squareclass(pl, b) << 4), loc)
                   for a, b in gen]
        space = restrict(space, columns)
        assert len(space) == dimension
        print(pl, "local dimension", len(loc), "global dimension", len(space))
    for p, r, order in [(13, 4, 16), (37, 15, 36)]:
        roots = [(a+b*r) % p for a, b in ROOTS]
        assert (r*r-3) % p == 0 and len(set(roots)) == 3
        a, b, c = roots
        count = 1 + sum((y*y-(x-a)*(x-b)*(x-c)) % p == 0
                        for x, y in product(range(p), repeat=2))
        assert count == order
        print("good reduction", p, r, count)
    sq = {x*x % 13 for x in range(13)}
    assert [t for t in range(13) if all(u % 13 in sq for u in (t,t-4,t+69))] == [0]
    assert 132 % 13 not in sq and 2 not in sq


def one_translate():
    for m in (8, 5, 29):
        units = [s for s in range(m) if gcd(s, m) == 1]
        for h in units:
            common = set(range(m))
            for d, offset in [(33, 0), (129, 0), (73, 4)]:
                common &= {(s*s + d*(h*pow(s,-1,m))**2-offset*h) % m for s in units}
            assert not common
    w = F(1731828358, 275292321)
    B = -(129+w*w)/(2*w)
    assert B.denominator % 5
    squares = {z*z % 5 for z in range(5)}
    assert not any(all(z % 5 in squares for z in (x*x-33, x*x-129, (x+2)**2-73))
                   for x in range(5))
    print("a single translated splitting requires 290 to divide the denominator of 2B")


def single_rank_lower_bound():
    # The two rational branch-pair classes and the class from x=19/3.
    ds = (33, 129, 73)
    offsets = (0, 0, -2)
    lifts = (878481, 129089, 921757)
    x = F(19, 3)
    assert (x*x-33)*(x*x-129)*((x+2)**2-73) == F(1280, 27)**2
    values = [[(q, 0)]*3 for q in (-1, 2, 5)]
    for i in (0, 1):
        line = []
        for j, d in enumerate(ds):
            hs = [((offsets[j]-e)**2+d-dk, 2*(offsets[j]-e))
                  for dk, e in zip(ds, offsets)]
            if i == j:
                a, b = hs[(i+1) % 3]
                c, e = hs[(i+2) % 3]
                line.append((-a*c-d*b*e, -a*e-b*c))
            else:
                line.append(hs[i])
        values.append(line)
    values.append([(x-e, -1) for e in offsets])
    pivots = {}
    for row in values:
        vector = []
        for (a, b), d, r in zip(row, ds, lifts):
            assert (r*r-d) % 2**21 == 0 and r % 4 == 1
            for s in (r, -r):
                z = a+b*s
                v = val(z, 2)
                assert not b or v+3 <= 20+val(b, 2)
                vector.append(4*(v % 2) + red(z/F(2)**v, 8)//2)
        w = remainder(sum(c << (3*j) for j,c in enumerate(vector)), pivots)
        assert w
        pivots[w.bit_length()-1] = w
    print("single-translate sextic: three independent point classes modulo diagonal scalars")


if __name__ == "__main__":
    rank_zero()
    one_translate()
    single_rank_lower_bound()
