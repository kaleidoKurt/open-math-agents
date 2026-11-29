"""Reproduce the integer-plane test for the anchored two-sphere construction."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd


def project(word):
    # Distinct minors have distinct powers of the base in each planar area.
    size = len(word)
    base = 4096
    x = sum(value * base**i for i, value in enumerate(word))
    y = sum(value * base ** (size * i) for i, value in enumerate(word))
    return (x, y)


def line(p, q):
    a = p[1] - q[1]
    b = q[0] - p[0]
    c = p[0] * q[1] - q[0] * p[1]
    divisor = gcd(gcd(a, b), c)
    if a < 0 or (a == 0 and b < 0):
        divisor = -divisor
    return (a // divisor, b // divisor, c // divisor)


def scale(word, multiple):
    return tuple(multiple * value for value in word)


def dot(first, second):
    return sum(a * b for a, b in zip(first, second))


def check_moment_group():
    words = list(product((1, 2), repeat=2))
    groups = defaultdict(list)
    for a, b, c in product(words, repeat=3):
        if a == b == c:
            continue
        key = (sum(a), sum(b), sum(c), dot(a, a), dot(b, b), dot(c, c),
               dot(a, b), dot(b, c), dot(c, a))
        groups[key].append((a, b, c))
    moments, group = max(groups.items(), key=lambda item: (len(item[1]), item[0]))
    size = len(group)
    assert size > 1
    total = sum(moments[:3])
    norm = sum(moments[3:6])
    scalar_product = sum(moments[6:])
    assert norm > scalar_product
    triples = set()
    for first, second, third in product(group, repeat=3):
        x = first[0] + second[1] + third[2]
        y = first[1] + second[2] + third[0]
        z = first[2] + second[0] + third[1]
        triple = (x, y, z)
        assert {sum(w) for w in triple} == {total}
        assert {dot(w, w) for w in triple} == {norm}
        for p, q in permutations(triple, 2):
            assert dot(p, q) == scalar_product
            inner = tuple(2 * a + b for a, b in zip(p, q))
            assert sum(inner) == 3 * total
            assert dot(inner, inner) == 5 * norm + 4 * scalar_product
        triples.add(triple)
    assert len(triples) == size**3
    ordered = {tuple(zip(first, second)) for first, second in product(triples, repeat=2)}
    unordered = {frozenset(triple) for triple in ordered}
    assert len(ordered) == size**6
    assert all(len(triple) == 3 for triple in unordered)
    assert len(ordered) <= 6 * len(unordered)
    print(f"independent moment check: f={size}, ordered in two factors={len(ordered)}, "
          f"unordered={len(unordered)}")


def parameters(first, second, coordinates):
    i = next(i for i in range(len(first)) if first[i] != second[i])
    result = set()
    for w in coordinates:
        t = Fraction(w[i] - first[i], second[i] - first[i])
        if all(value - a == t * (b - a) for a, b, value in zip(first, second, w)):
            result.add(t)
    return frozenset(result)


def main():
    # The nondegenerate moment class for M=2, k=1, (a,b,c)=(1,1,2).
    x_shell = set(permutations((6, 3, 3)))
    y_shell = set(permutations((5, 4, 3)))
    assert x_shell.isdisjoint(y_shell)
    assert {sum(w) for w in x_shell | y_shell} == {12}
    assert {sum(v * v for v in w) for w in x_shell} == {54}
    assert {sum(v * v for v in w) for w in y_shell} == {50}
    coordinates = x_shell | y_shell
    zero = (0, 0, 0)

    # Multiply all six-dimensional coordinates by 2 to clear the denominator.
    def anchors(u, v):
        return (
            project(scale(u, 4) + zero),
            project(zero + scale(v, 4)),
            project(scale(u, 6) + zero),
            project(zero + scale(v, 3)),
        )

    axes = {a for w in coordinates for a in anchors(w, w)}
    core = {}
    raw = set()
    for w in coordinates:
        raw.update((scale(w, 4) + zero, zero + scale(w, 4),
                    scale(w, 6) + zero, zero + scale(w, 3)))
    for u in coordinates:
        for v in coordinates:
            word = scale(u, 2) + scale(v, 2)
            raw.add(word)
            core[project(word)] = (u, v)
    points = set(core) | axes
    assert len(points) == len(raw)
    assert points == {project(w) for w in raw}
    assert max(max(w) for w in raw) <= 36
    assert axes.isdisjoint(core)
    assert len(axes) ** 2 < 16 * len(points)
    supports = defaultdict(set)
    for p, q in combinations(points, 2):
        supports[line(p, q)].update((p, q))
    sizes = Counter(map(len, supports.values()))
    assert max(sizes) == 4

    witnesses = {}
    predicted_ordinary = set()
    for p, (u, v) in core.items():
        a, b, c, d = anchors(u, v)
        witnesses[p] = {a, b, c, d}
        assert len(witnesses[p]) == 4 and witnesses[p] <= axes
        assert line(a, b) != line(c, d)
        assert p in supports[line(a, b)] & supports[line(c, d)]
        for other in coordinates - {u}:
            aa = project(scale(other, 4) + zero)
            key = line(aa, p)
            assert supports[key] == {aa, p}
            predicted_ordinary.add(key)
    assert len(predicted_ordinary) == (len(coordinates) - 1) * len(core)

    clean = {key for key, pts in supports.items()
             if len(pts) == 4 and pts.isdisjoint(axes)
             and all(witnesses[p].isdisjoint(witnesses[q])
                     for p, q in combinations(pts, 2))}
    clean_edges = {frozenset((p, q)): key for key in clean
                   for p, q in combinations(supports[key], 2)}
    types = {(u, v): parameters(u, v, coordinates) for u, v in permutations(coordinates, 2)}
    for p, q in combinations(core, 2):
        u, v = core[p]
        uu, vv = core[q]
        expected = (u != uu and v != vv and len(types[(u, uu)]) == 4
                    and types[(u, uu)] == types[(v, vv)])
        assert expected == (frozenset((p, q)) in clean_edges)

    triangles = set()
    degrees = Counter()
    for triple in combinations(core, 3):
        side_lines = {clean_edges.get(frozenset(pair)) for pair in combinations(triple, 2)}
        if None not in side_lines and len(side_lines) == 3:
            triangles.add(frozenset(triple))
            degrees.update(triple)
    assert sum(degrees.values()) == 3 * len(triangles)
    proved_small_triangles = set()
    rows = sorted(x_shell)
    for column_order in permutations(rows):
        triple = frozenset(project(scale(x, 2) + scale(y, 2))
                           for x, y in zip(rows, column_order))
        assert triple in triangles
        proved_small_triangles.add(triple)
    assert len(proved_small_triangles) == 6
    energy = sum(v * v for v in degrees.values())
    print(f"T={len(points)}, B={len(axes)}, nonanchors={len(core)}")
    print(f"line occupancies={dict(sorted(sizes.items()))}")
    print(f"guaranteed ordinary lines={len(predicted_ordinary)}")
    print(f"exact clean lines={len(clean)}, exact clean triangles={len(triangles)}")
    print(f"outer-shell triangles in the explicit family={len(proved_small_triangles)}")
    print(f"exact clean-triangle second moment={energy}")
    check_moment_group()


if __name__ == "__main__":
    main()
