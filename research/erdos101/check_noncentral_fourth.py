"""Enumerate the four-carrier shear configuration over Q and Q(sqrt(2))."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def scale(t, x):
    return (t*x[0], t*x[1])


def div(x, y):
    a, b = y
    numerator = mul(x, (a, -b))
    denominator = a*a - 2*b*b
    return tuple(Fraction(v, denominator) for v in numerator)


def point(s, t):
    return (scale(-1, add(s, t)), add(add(mul(s, s), mul(s, t)), mul(t, t)))


def line(p, q):
    x, y = p
    u, v = q
    coeffs = (sub(y, v), sub(u, x), sub(mul(x, v), mul(u, y)))
    a, b = next(z for z in coeffs if z != (0, 0))
    entries = [c for z in coeffs for c in mul(z, (a, -b))]
    divisor = gcd(*entries)
    if next(c for c in entries if c) < 0:
        divisor = -divisor
    return tuple(c//divisor for c in entries)


def shear(a, b):
    h = sub(a, b)
    def apply(q):
        x, y = q
        return (add(x, h), add(y, mul(h, sub(x, b))))
    return apply


def parabola(s, t, ds, dt):
    origin = point(s, t)
    dx = scale(-1, add(ds, dt))
    dy = add(mul(add(scale(2, s), t), ds), mul(add(s, scale(2, t)), dt))
    ddy = point(ds, dt)[1]
    return origin, dx, dy, ddy


def parameter_map(before, after):
    (x0, y0), dx, dy, ddy = before
    (u0, v0), du, dv, ddv = after
    def apply(q):
        t = div(sub(q[0], x0), dx)
        s = div(sub(sub(q[1], y0), mul(dy, t)), ddy)
        return (add(u0, mul(du, t)), add(add(v0, mul(dv, t)), mul(ddv, s)))
    return apply


def check(m, rational):
    if rational:
        r = 2*m + 1
        denominator = r*r + r + 1
        alpha, beta, gamma = (r*(r+1), 0), (r+1, 0), (-r, 0)
        field = "Q"
    else:
        denominator = 7
        alpha, beta, gamma = (4, 1), (1, 2), (2, -3)
        field = "Q(sqrt(2))"
    guards = (17, 263, 5449)
    coeffs = (alpha, beta, gamma)
    inputs = [
        [add((denominator**2*g, 0), scale(denominator*i, c))
         for i in range(1, m + 1)]
        for g, c in zip(guards, coeffs)
    ]

    def rotated(row, values):
        products = [mul(c, z) for c, z in zip(row, values)]
        a, b = add(add(products[0], products[1]), products[2])
        assert a % denominator == b % denominator == 0
        return (a//denominator, b//denominator)

    classes = [set() for _ in range(4)]
    expected = set()
    moves = defaultdict(dict)
    transformations = {}
    da, db, dc = (scale(denominator, z) for z in coeffs)
    for a, b, c in product(*inputs):
        triple = (a, b, c)
        v = rotated((beta, gamma, alpha), triple)
        w = rotated((gamma, alpha, beta), triple)
        f = rotated(coeffs, triple)
        assert add(add(v, w), f) == add(add(a, b), c)
        pts = (point(a, b), point(a, c), point(b, c), point(v, w))
        for group, p in zip(classes, pts):
            group.add(p)
        assert len(set(pts)) == 4
        assert all(line(pts[0], p) == line(pts[0], pts[1]) for p in pts[1:])
        expected.add(frozenset(pts))
        ab, ac, bc, vw = pts
        moves[ab][ac] = bc
        moves[ac][ab] = bc
        moves[bc][ab] = ac
        moves[vw][ab] = ac
        transformations[ab] = shear(a, b)
        transformations[ac] = shear(a, c)
        transformations[bc] = shear(b, c)
        if vw not in transformations:
            transformations[vw] = parameter_map(
                parabola(a, b, da, db), parabola(a, c, da, dc)
            )
    assert [len(s) for s in classes] == [m*m]*3 + [3*m*m - 3*m + 1]
    points = set.union(*classes)
    assert len(points) == 6*m*m - 3*m + 1
    assert len(expected) == m**3
    assert set(transformations) == points

    traces = defaultdict(set)
    for p, q in combinations(points, 2):
        traces[line(p, q)].update((p, q))
    counts = Counter(len(t) for t in traces.values())
    assert max(counts) == 4
    assert {frozenset(t) for t in traces.values() if len(t) == 4} == expected
    assert counts[3] == 0

    aligned = 0
    for center, apply in transformations.items():
        assert apply(center) != center
        actual = {}
        for carrier in expected:
            if center not in carrier:
                continue
            for q in carrier - {center}:
                image = apply(q)
                if image in carrier and image not in (q, center):
                    actual[q] = image
        assert moves[center] == actual
        aligned += len(actual)
    assert aligned == 4*m**3
    print(f"{field}, m={m}, points={len(points)}, class sizes={[len(s) for s in classes]}, "
          f"L2={counts[2]}, L3={counts[3]}, L4={counts[4]}, "
          f"aligned four-line moves at all centers={aligned}")


if __name__ == "__main__":
    for size in (3, 4):
        for use_rational in (False, True):
            check(size, use_rational)
