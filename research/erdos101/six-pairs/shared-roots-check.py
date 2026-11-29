"""Exact finite checks of the three constructions in shared-roots.md."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, lcm


PARAMETERS = ((1, 2), (1, 2), (1, 3), (2, 3))


def tag(role, k=None):
    t = F(k, k + 1) if k is not None else F(1)
    return t, role * t


def equation(a, b):
    p = (a[1] - b[1], b[0] - a[0], a[0] * b[1] - a[1] * b[0])
    scale = lcm(*(v.denominator for v in p))
    a, b, c = (int(scale * v) for v in p)
    divisor = gcd(a, gcd(b, c))
    if (a, b, c) < (0, 0, 0):
        divisor = -divisor
    return a // divisor, b // divisor, c // divisor


def lines(points):
    result = defaultdict(set)
    for p, q in combinations(points, 2):
        result[equation(p, q)].update((p, q))
    return result


def affine_projection(points):
    scale = lcm(*(v.denominator for p in points for v in p))
    vectors = [tuple(int(scale * v) for v in p) for p in points]
    diameter = max(max(col) - min(col) for col in zip(*vectors))
    base = 2 * diameter**2 + 3
    dim = len(vectors[0])
    def project(v):
        return (sum(z * base**i for i, z in enumerate(v)),
                sum(z * base**(dim * i) for i, z in enumerate(v)))
    out = dict(zip(points, map(project, vectors)))
    assert len(set(out.values())) == len(points)
    return out


def check_tags():
    origin = (F(0), F(0))
    base = {tag(i) for i in range(4)}
    stars = [
        {origin, tag(i), *(tag(i, k) for k in PARAMETERS[i])}
        for i in range(4)
    ]
    table = lines(set.union(base, *stars))
    large = {frozenset(v) for v in table.values() if len(v) >= 4}
    assert large == {frozenset(s) for s in [base, *stars]}
    return sorted((size, count) for size, count in Counter(map(len, table.values())).items())


def tagged_system(pairs, roots, interval=None):
    points, carriers, spokes = set(), set(), set()
    for p, q in pairs:
        native = []
        for i in range(4):
            v = tuple((3 - i) * a + i * b for a, b in zip(p, q))
            end = tag(i) + v
            points.add(end)
            native.append(end)
            for x in roots:
                root = (0, 0) + x
                line = [root, end]
                for k in PARAMETERS[i]:
                    y = tuple(F(a + k * b, 1 + k) for a, b in zip(x, v))
                    line.append(tag(i, k) + y)
                spokes.add(frozenset(line))
                points.update(line)
        carriers.add(frozenset(native))
    if interval is not None:
        for i in range(4):
            for k in PARAMETERS[i]:
                for j in range((1 + 3 * k) * (interval - 1) + 1):
                    points.add(tag(i, k) + (F(j, k + 1),))
    projected = affine_projection(sorted(points))
    all_lines = lines(projected.values())
    for line in carriers | spokes:
        actual = frozenset(projected[p] for p in line)
        a, b, *rest = actual
        assert len(actual) == 4 and all_lines[equation(a, b)] == actual
    assert len(carriers) == len(pairs)
    if interval is None:
        assert max(map(len, all_lines.values())) == 4
    else:
        tags = defaultdict(set)
        for p in points:
            tags[p[:2]].add(projected[p])
        assert {frozenset(s) for s in all_lines.values() if len(s) > 4} == {
            frozenset(s) for s in tags.values() if len(s) > 4}
        assert len(points) == 62 * interval - 49
    return len(points), len(carriers), len(roots), len(spokes), Counter(map(len, all_lines.values()))


def ternary_system():
    directions = [(1, i) for i in range(4)]
    roots = set()
    for digits in product(range(3), repeat=4):
        x, y = (sum(a * 1000**(2**i) * v[j] for i, (a, v) in
                    enumerate(zip(digits, directions))) for j in range(2))
        roots.add((F(x, 1+x), F(y, 1+x)))
    ends = {(F(1), F(i)) for i in range(4)}
    table = lines(roots | ends)
    assert len(roots) == 81 and len(roots | ends) == 85
    assert len(table[equation(*sorted(ends)[:2])]) == 4
    assert max(map(len, table.values())) == 4
    for r in roots:
        equations = {equation(r, p) for p in ends}
        assert len(equations) == 4 and all(len(table[l]) == 4 for l in equations)
    return len(roots), len(ends), Counter(map(len, table.values()))


if __name__ == "__main__":
    print("tag line multiplicities", check_tags())
    signs = [(1, a, b, 0, 0) for a, b in product((-1, 1), repeat=2)]
    pairs = [(p, q) for p, q in product(signs, repeat=2)
             if sum(a * b for a, b in zip(p, q)) == 1]
    roots = [(0, 0, 0, a, b) for a, b in [(1, 0), (-1, 0), (0, 1), (0, -1)]]
    print("rational tag example", tagged_system(pairs, roots))
    m = 3
    words = [(i,) for i in range(m)]
    print("pseudoline precursor", tagged_system(list(product(words, repeat=2)), words, interval=m))
    print("ternary projective example", ternary_system())
