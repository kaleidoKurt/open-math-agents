"""Exact carrier enumeration and nonabelian differential identities."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from check_free_endpoints import canonical, carriers, cross, lattice_circle, linear, tags, verify_base


def two_batches():
    identity = ((1, 0), (0, 1))
    for a, b in product(range(1, 9), repeat=2):
        result = verify_base((identity, ((1+a*b, a), (b, 1))), (17, 29))
        if result is not None:
            break
    z, base, _ = result
    tor, adj = 1000003, 47
    den, cos_num, sin_num = tor**2+adj**2, tor**2-adj**2, 2*tor*adj
    transforms = (((den, 0), (0, den)), ((cos_num, -sin_num), (sin_num, cos_num)))
    rng = Random(10132)
    projection = [[rng.randrange(1, 100000000) for _ in range(4)] for _ in range(2)]
    plane = {}
    for tag, coords in base.items():
        h, b, c = coords
        for w in lattice_circle(linear(z[tag], z[tag])):
            for j, rotation in enumerate(transforms):
                word_num = tuple(linear(r, w) for r in rotation)
                source = (den*b, den*c, *word_num)
                plane[tag, w, j] = (den*h, *(linear(r, source) for r in projection))
    assert len(plane) == len({canonical(p) for p in plane.values()}) == 400
    units = ((1, 0), (-1, 0), (0, 1), (0, -1))
    frames = tuple((u, v) for u, v in product(units, repeat=2) if linear(u, v) == 0)
    def entry(tag, frame, j):
        u, v = frame
        a, b = z[tag]
        return tag, tuple(a*x+b*y for x, y in zip(u, v)), j
    expected = {frozenset(entry(i, frame, j) for i in c)
                for c, frame, j in product(carriers, frames, range(2))}
    counts = defaultdict(set)
    for p, q in combinations(plane, 2):
        counts[canonical(cross(plane[p], plane[q]))].update((p, q))
    actual = {frozenset(points) for points in counts.values() if len(points) >= 4}
    assert actual == expected and len(actual) == 128
    print("All 79,800 pairs of 400 rational plane marks verified; 128 four-lines, "
          f"with occupancies {dict(sorted(Counter(map(len, counts.values())).items()))}.")


def matrix_sum(*matrices):
    return tuple(tuple(sum(values) for values in zip(*rows)) for rows in zip(*matrices))


def scaled(a, m):
    return tuple(tuple(a*x for x in row) for row in m)


def multiply(*matrices):
    value = matrices[0]
    for m in matrices[1:]:
        value = tuple(tuple(linear(row, col) for col in zip(*m)) for row in value)
    return value


def nonabelian_identity():
    # A and B have noncommuting constant matrices. The commuting logarithmic
    # slopes include a nilpotent Jordan block of order three.
    i3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    jordan = ((0, 1, 0), (0, 0, 1), (0, 0, 0))
    square = multiply(jordan, jordan)
    da = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    db = ((0, 1, 0), (1, 0, 0), (0, 0, 1))
    dc = multiply(da, db)
    def slope(w):
        return matrix_sum(scaled(linear((1, 3, 2, -1), w), jordan),
                          scaled(linear((-3, 1, 2, 4), w), square))
    def exponential(l):
        return matrix_sum(i3, l, scaled(Q(1, 2), multiply(l, l)))
    x, y = (2, 1, 0, 0), (1, 3, 0, 0)
    alpha, beta = 2, -3
    z = tuple(alpha*p+beta*q for p, q in zip(x, y))
    dx, dy = (0, 0, 1, 0), (0, 0, 0, 1)
    def skew(normal, dual):
        return tuple(tuple(a*c-b*d for c, d in zip(dual, normal))
                     for a, b in zip(normal, dual))
    def apply(m, v):
        return tuple(linear(row, v) for row in m)
    k = skew(dx, (Q(3, 5), Q(-1, 5), 0, 0))
    t = skew(dy, (Q(-1, 5), Q(2, 5), 0, 0))
    zero = (0, 0, 0, 0)
    assert apply(k, x) == dx and apply(t, y) == dy
    assert apply(k, y) == apply(t, x) == apply(k, dy) == zero
    assert apply(multiply(k, t), z) == zero
    def left_a(w):
        return scaled(alpha, multiply(db, slope(w), db))
    def right_b(w):
        return scaled(beta, multiply(db, slope(w), db))
    a = multiply(da, exponential(left_a(x)))
    b = multiply(db, exponential(scaled(beta, slope(y))))
    c = multiply(dc, exponential(slope(z)))
    assert multiply(a, b) == c and multiply(b, a) != c
    assert scaled(beta, left_a(dx)) == scaled(alpha, right_b(dx))
    a_der = multiply(a, left_a(dx))
    b_der = multiply(right_b(dy), b)
    assert multiply(a_der, b) == scaled(alpha, multiply(c, slope(dx)))
    assert multiply(a, b_der) == scaled(beta, multiply(c, slope(dy)))
    mixed = scaled(alpha*beta, multiply(c, slope(dx), slope(dy)))
    assert multiply(a_der, b_der) == mixed and any(any(row) for row in mixed)
    def bracket(v, w):
        return v[0]*w[1]-v[1]*w[0]
    assert matrix_sum(scaled(bracket(x, z), left_a(dx)),
                      scaled(bracket(y, z), right_b(dx))) == scaled(0, i3)
    print("Noncommuting 3-by-3 example verified: two first variations, nonzero "
          "mixed variation, and signed elimination of the output slope.")


if __name__ == "__main__":
    two_batches()
    nonabelian_identity()
