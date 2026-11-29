"""Exact finite tests for the ordered-label and signed-inversion arguments."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product


def subset_sums_nonzero(terms):
    assert sum(terms) == 0
    return all(sum(subset) != 0 for size in range(1, len(terms))
               for subset in combinations(terms, size))


def check_order():
    checked = 0
    for a, b, c in product(range(1, 13), repeat=3):
        u, v = F(a + b, b), F(b + c, b)
        x1, x2, x3, x4 = 0, a, a + b, a + b + c
        assert x1 + (u - 1) * x3 == u * x2
        w1, w2, w3 = F(x3, x2), F(x4, x3), F(x4, x2)
        for terms in ((1 / u, 1 / w1, -1), (u*w2, 1, -u, -v),
                      (u*w3, 1, -u, -v, -w3)):
            assert subset_sums_nonzero(terms)
            checked += 1
    return checked


def minus(p, q):
    return p[0] - q[0], p[1] - q[1]


def dot(p, q):
    return p[0]*q[0] + p[1]*q[1]


def collinear(r, u, v):
    a, b = minus(u, r), minus(v, r)
    return a[0]*b[1] == a[1]*b[0]


def invert(center, power, z):
    if z is None:
        return center
    if z == center:
        return None
    dis = minus(z, center)
    scale = power / dot(dis, dis)
    return center[0] + scale*dis[0], center[1] + scale*dis[1]


def check_inversions():
    pts = tuple((F(x), F(y)) for x, y in
                ((2, 0), (F(1, 2), 0), (-1, 0), (4, 0),
                 (0, 1), (0, -1), (0, 3), (0, 4), (2, 1), (3, 2)))
    assert max(sum(collinear(a, b, z) for z in pts)
               for a, b in combinations(pts, 2)) <= 4
    expected = set()
    menu = {r: set() for r in pts}
    for r, u, v in permutations(pts, 3):
        if collinear(r, u, v):
            rho = dot(minus(u, r), minus(v, r))
            menu[r].add(rho)
            expected.add((r, u, v))
    recovered = {(r, u, v) for r, powers in menu.items() for rho in powers
                 for u in pts if u != r and (v := invert(r, rho, u)) in pts
                 and v != u}
    assert recovered == expected

    real, real2, imag, imag2 = pts[0], pts[1], pts[4], pts[5]
    menu[real].add(F(3))
    menu[real2].add(F(-3, 4))
    menu[imag].add(F(2))
    menu[imag2].add(F(2))
    probes = (None, (F(7), F(5)), (F(3), F(-6)))

    def key(r, rho, s, sigma):
        return tuple(invert(r, rho, invert(s, sigma, z)) for z in probes)

    exceptional = key(real, F(3), real2, F(-3, 4))
    assert exceptional == key(imag, F(2), imag2, F(2))
    keys = defaultdict(list)
    for r, s in permutations(pts, 2):
        for rho, sigma in product(menu[r], menu[s]):
            g = key(r, rho, s, sigma)
            a, b = g[0], invert(s, sigma, r)
            assert a is not None and b is not None
            assert collinear(r, s, a) and collinear(r, s, b)
            keys[g].append((r, s))
    for pairs in keys.values():
        assert len(set(pairs)) == len(pairs) <= 24
        lines = {frozenset(z for z in pts if collinear(r, s, z)) for r, s in pairs}
        assert len(lines) <= 2
    return len(expected), len(keys), max(map(len, keys.values()))


def check_projection():
    # Project a source line t -> (1,t) into an affine target chart
    # with weight 2t+19, then recover each source division fraction.
    ts = (-3, -1, 1, 3)
    weight = lambda t: 2*t+19
    chart = lambda t: F(5*t-2, weight(t))
    for a, b, c in permutations(ts, 3):
        original = F(c-a, b-a)
        projected = (chart(c)-chart(a))/(chart(b)-chart(a))
        assert projected == original*weight(b)/weight(c)
    for x, y in product(range(-7, 8), repeat=2):
        p, q, r = x*x+y*y, (x-1)**2+y*y, x*x+(y-1)**2
        assert (q-p-1)**2 + (r-p-1)**2 == 4*p


if __name__ == "__main__":
    print("Ordered nondegenerate unit equations:", check_order())
    print("Signed inversion matches, distinct products, maximum factorizations:",
          *check_inversions())
    check_projection()
    print("Affine chart fractions and three squared-distance equations passed.")
