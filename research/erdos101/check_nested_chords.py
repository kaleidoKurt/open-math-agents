"""Exact checks for the three nested-polygon constructions. Run with Python 3."""

from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def turn(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull(points):
    ordered = sorted(set(points))

    def chain(vertices):
        result = []
        for point in vertices:
            while len(result) > 1 and turn(result[-2], result[-1], point) <= 0:
                result.pop()
            result.append(point)
        return result

    return chain(ordered)[:-1] + chain(reversed(ordered))[:-1]


def nested(outer, inner):
    outer_boundary, inner_boundary = hull(outer), hull(inner)
    assert len(outer_boundary) == len(set(outer))
    assert len(inner_boundary) == len(set(inner))
    for a, b in zip(outer_boundary, outer_boundary[1:] + outer_boundary[:1]):
        assert all(turn(a, b, p) > 0 for p in inner)


def line(a, b):
    aa, bb = a[1] - b[1], b[0] - a[0]
    cc = -(aa * a[0] + bb * a[1])
    if all(isinstance(x, int) for x in (aa, bb, cc)):
        divisor = gcd(gcd(aa, bb), cc)
        if aa < 0 or aa == 0 and bb < 0:
            divisor = -divisor
        return (aa // divisor, bb // divisor, cc // divisor)
    divisor = aa or bb
    return F(aa, divisor), F(bb, divisor), F(cc, divisor)


def smooth(x, primes):
    for prime in primes:
        while x % prime == 0:
            x //= prime
    return x == 1


def prime_box():
    primes = (2, 3, 5)
    side = 6
    scalars = {2**a * 3**b * 5**c for a, b, c in product(range(side), repeat=3)}
    outer = {(8 * s, 8 * s * s) for s in scalars} | {(0, -2), (-8, 16)}
    inner = {(x // 2, y // 2) for x, y in outer}
    nested(outer, inner)
    template_ratios = {
        F(p, q)
        for q in range(5, 181)
        for p in range(1, 6)
        if 4 * p < q and all(smooth(q + i * p, primes) for i in range(3))
    }
    records = []
    seen = set()
    for z in sorted(template_ratios):
        u, v = 1 + z, 1 + 1 / (2 * z)
        t = 2 * u * v
        for g in scalars:
            if not all(g * factor in scalars for factor in (t, 2 * u, 2 * v)):
                continue
            h, i, j = (int(g * factor) for factor in (t, 2 * u, 2 * v))
            a, b = (8 * g, 8 * g**2), (8 * h, 8 * h**2)
            x, y = (4 * i, 4 * i**2), (4 * j, 4 * j**2)
            assert a in outer and b in outer and x in inner and y in inner
            assert len({a, b, x, y}) == 4 and turn(a, b, x) == turn(a, b, y) == 0
            support = line(a, b)
            assert support not in seen
            seen.add(support)
            records.append((g, h, i, j))
    common = {line(*pair) for pair in combinations(outer, 2)} & {
        line(*pair) for pair in combinations(inner, 2)
    }
    assert seen and seen <= common
    print(f"homothety: {len(outer)}+{len(inner)} vertices, {len(template_ratios)} templates, "
          f"{len(seen)} designated and {len(common)} total exact four-lines")
    return scalars, records


def patched(scalars, records):
    blocks = 3
    scale = F(1, 100 * max(scalars))
    outer = {(-(blocks + 2), (blocks + 2)**2), (blocks + 2, (blocks + 2)**2)}
    inner, designated = set(), set()
    for i in range(1, blocks + 1):
        curvature = 3 + F(1, i + 1)

        def image(x, y):
            return i + scale*x, i*i + 2*i*scale*x + curvature*scale**2*y

        outer_indices = scalars | {F(s, 2) for s in scalars}
        outer.update(image(x, x*x) for x in outer_indices)
        inner.update(image(F(s, 2), F(s*s, 2)) for s in scalars)
        for g, h, j, k in records:
            a, b = image(g, g*g), image(h, h*h)
            x, y = image(F(j, 2), F(j*j, 2)), image(F(k, 2), F(k*k, 2))
            assert x in inner and y in inner and a in outer and b in outer
            assert turn(a, b, x) == turn(a, b, y) == 0
            designated.add(line(a, b))
    # The hull-order check plus the vertical upper/lower witnesses is faster than
    # checking every pair of inner vertex and outer edge in the larger example.
    assert len(hull(outer)) == len(outer) and len(hull(inner)) == len(inner)
    lowest = {}
    for x, y in outer:
        lowest[x] = min(lowest.get(x, y), y)
    assert all(lowest[x] < y < (blocks+2)**2 for x, y in inner)
    assert len(designated) == blocks * len(records)
    print(f"patched: {len(outer)}+{len(inner)} vertices, {len(designated)} designated four-lines")


def circle(t):
    return (1 - t*t) / (1+t*t), 2*t / (1+t*t)


def center(w, eps):
    return (1-w*w)/(1+w*w), eps*2*w/(1+w*w)


def intersect(a, b, c, d):
    dx, dy = b[0]-a[0], b[1]-a[1]
    ux, uy = d[0]-c[0], d[1]-c[1]
    t = ((c[0]-a[0])*uy - (c[1]-a[1])*ux) / (dx*uy-dy*ux)
    return a[0]+t*dx, a[1]+t*dy


def second_on_ellipse(c, x, eps):
    dx, dy = x[0] - c[0], x[1] - c[1]
    t = -2*(c[0]*dx + c[1]*dy/eps**2) / (dx*dx + dy*dy/eps**2)
    result = c[0]+t*dx, c[1]+t*dy
    assert result != c and result[0]**2 + result[1]**2/eps**2 == 1
    return result


def involutions(rows=8, columns=5):
    eps = F(1, 10**9)
    params = [1+F(i, 10000*(rows+1)) for i in range(1, rows+1)]
    scales = [1+F(j, 4*(columns+1)) for j in range(1, columns+1)]
    anchors = {circle(F(t)) for t in (0, 1, -1, 2, -2, 3, -3)}
    anchors |= {circle(F(t, 2)) for t in (1, -1)} | {(F(-1), F(0))}
    anchors |= {circle(F(t, 3)) for t in (1, -1)}
    outer, inner, spokes = set(anchors), set(), set()
    for t in params:
        x, z = circle(t), circle(4*t)
        outer.update((x, z))
        for w in scales:
            q, p = center(w, eps), center(2*w, eps)
            y = intersect(q, x, p, z)
            outer.add(y)
            for a, b in ((q, x), (p, z)):
                c = second_on_ellipse(a, b, eps)
                inner.update((a, c))
                assert turn(a, b, y) == turn(a, b, c) == 0
                assert len({a, b, y, c}) == 4
                spokes.add(line(a, b))
    nested(outer, inner)
    assert len(spokes) == 2*rows*columns
    assert len(outer) == len(anchors) + rows*(2 + columns)
    print(f"involutions: K_{{{rows},{columns}}}, {len(outer)}+{len(inner)} vertices, "
          f"{len(spokes)} distinct exact four-point spokes")


if __name__ == "__main__":
    scalars, records = prime_box()
    patched(scalars, records)
    involutions()
