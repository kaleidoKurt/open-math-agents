"""Exact small checks for the written product descent. Run with Python 3.9+."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def carriers(points):
    """Group all spanned lines by primitive direction and integral intercepts."""
    lines = defaultdict(set)
    for a, b in combinations(sorted(points), 2):
        direction = tuple(y - x for x, y in zip(a, b))
        scale = gcd(*direction)
        direction = tuple(v // scale for v in direction)
        j = next(i for i, v in enumerate(direction) if v)
        # Lexicographic endpoint order makes the first nonzero component positive.
        intercepts = tuple(direction[j] * x - v * a[j] for x, v in zip(a, direction))
        lines[direction, intercepts].update((a, b))
    assert all(len(line) <= 4 for line in lines.values())
    return {frozenset(line) for line in lines.values() if len(line) == 4}


def neighbors(lines):
    result = defaultdict(set)
    for line in lines:
        for x, y in combinations(line, 2):
            result[x].add(y)
            result[y].add(x)
    return result


def good(lines, adjacency, n, q):
    return {line for line in lines if all(
        q * len((adjacency[x] & adjacency[y]) - line) >= n
        for x, y in combinations(line, 2)
    )}


def check_grid():
    grid = set(product(range(4), repeat=2))
    lines = carriers(grid)
    good_lines = good(lines, neighbors(lines), len(grid), 8)
    diagonals = (
        frozenset((i, i) for i in range(4)),
        frozenset((i, 3 - i) for i in range(4)),
    )
    assert all(line in good_lines for line in diagonals)
    for index in range(2):
        base = {(p[index],) for p in grid}
        base_lines = carriers(base)
        assert len(base_lines) == 1
        assert all(not ((neighbors(base_lines)[x] & neighbors(base_lines)[y]) - line)
                   for line in base_lines for x, y in combinations(line, 2))
    print(f"4 by 4 grid: {len(lines)} carriers, {len(good_lines)} good at q=8, "
          "0 with any external witnesses in either coordinate")


def check_correlated():
    # Each base point is present at height zero. Fibre sizes range from 1 to 4.
    points = {(a, b, h) for a, b, h in product(range(4), repeat=3)
              if h <= (a + 2 * b) % 4}
    n = len(points)
    project = lambda p: p[:2]
    fibres = defaultdict(set)
    for x in points:
        fibres[project(x)].add(x)
    lines = carriers(points)
    base_lines = carriers(fibres)
    adj, base_adj = neighbors(lines), neighbors(base_lines)
    lifts = Counter()
    cross = {}
    for line in lines:
        image = frozenset(map(project, line))
        if len(image) > 1:
            assert len(image) == 4 and image in base_lines
            lifts[image] += 1
            cross[line] = image
    record = {}
    for image in base_lines:
        u, v, w, last = sorted(image, key=lambda p: (len(fibres[p]), p))
        a, e, f, d = [len(fibres[p]) for p in (u, v, w, last)]
        j = next(i for i in range(len(u)) if u[i] != v[i])
        ratio = Fraction(w[j] - u[j], v[j] - u[j])
        mixed_triples = sum(
            tuple((1 - ratio) * xj + ratio * yj for xj, yj in zip(x, y)) in fibres[w]
            for x in fibres[u] for y in fibres[v]
        )
        assert lifts[image] <= mixed_triples <= a * e
        record[image] = (f, d, mixed_triples)

    projected_witnesses = 0
    collapsed_witnesses = 0
    heavy_cross_pairs = 0
    for k in range(1, 5):
        heavy = {x for x in points if len(fibres[project(x)]) > k}
        touching = {line for line in cross if line & heavy}
        heavy_degrees = {x: len(adj[x] & heavy) for x in points - heavy}
        cross_pairs = sum(heavy_degrees.values())
        assert cross_pairs == sum(len(line & heavy) * len(line - heavy) for line in touching)
        assert cross_pairs <= 4 * len(touching)
        heavy_cross_pairs += cross_pairs
        for t in range(1, k + 1):
            # Use the observed mixed-triple ratio on this finite instance.
            eta = max((Fraction(m, f * f) for f, d, m in record.values() if f > t),
                      default=Fraction(0))
            assert len(touching) <= n * n * (eta / 2 + Fraction(t * t, 3 * k))

        for line, image in cross.items():
            if line & heavy:
                continue
            assert lifts[image] <= k * k
            for x, y in combinations(line, 2):
                outside = (adj[x] & adj[y]) - line
                collapsed = {z for z in outside if project(z) in image}
                collapsed_witnesses += len(collapsed)
                assert len(collapsed) <= 4 * k
                surviving = outside - collapsed - heavy
                assert len(surviving) >= len(outside) - heavy_degrees[x] - 4 * k
                distinct = {project(z) for z in surviving}
                assert distinct <= (base_adj[project(x)] & base_adj[project(y)]) - image
                assert len(surviving) <= k * len(distinct)
                projected_witnesses += len(distinct)
    assert projected_witnesses and collapsed_witnesses and heavy_cross_pairs
    print(f"Unequal fibres: {n} points, {len(lines)} carriers, {len(cross)} crossing, "
          f"{len(lifts)} image carriers; checked all pairs for K=1,2,3,4")


if __name__ == "__main__":
    check_grid()
    check_correlated()
