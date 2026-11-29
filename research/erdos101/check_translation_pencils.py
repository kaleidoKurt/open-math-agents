"""Check all spanned lines and all designated tensor spokes with integer arithmetic."""

from collections import Counter
from itertools import combinations, product
from math import comb, gcd, isqrt
from random import Random


def line(p, q):
    a, b = q[1] - p[1], p[0] - q[0]
    c = -a * p[0] - b * p[1]
    scale = gcd(gcd(abs(a), abs(b)), abs(c))
    if a < 0 or (a == 0 and b < 0):
        scale = -scale
    return a // scale, b // scale, c // scale


def sum_coord(u, v, m, n):
    return tuple(m * a + n * b for a, b in zip(u, v))


def check(d, h):
    rng = Random(7093 + d)
    rows = [tuple(rng.randint(-10**7, 10**7) for _ in range(d + 1)) for _ in range(2)]

    def project(x, height):
        return tuple(sum(a * b for a, b in zip(row, (*x, height))) for row in rows)

    alphabet = (0, 1, 3, 4)
    cube = list(product(alphabet, repeat=d))
    supports = list(combinations(range(d), h))
    endpoints = {
        support: project(tuple(6 * (i in support) for i in range(d)), 0)
        for support in supports
    }
    roots = {x: project(x, 1) for x in cube}
    outputs = {
        t: {project(tuple(t * a for a in x), t) for x in cube}
        for t in (2, 3)
    }
    all_points = set(endpoints.values()) | set(roots.values()) | outputs[2] | outputs[3]
    assert len(all_points) == 3 * 4**d + comb(d, h)

    pair_totals = Counter(line(p, q) for p, q in combinations(all_points, 2))
    line_sizes = {}
    for key, total in pair_totals.items():
        size = (1 + isqrt(1 + 8 * total)) // 2
        assert comb(size, 2) == total and size <= 4
        line_sizes[key] = size

    for support, p in endpoints.items():
        counted = 0
        for digits, q in roots.items():
            actual = (
                sum_coord(q, p, 2, -1) in outputs[2]
                and sum_coord(q, p, 3, -2) in outputs[3]
            )
            assert actual == all(digits[i] == 4 for i in support)
            if actual:
                assert line_sizes[line(p, q)] == 4
                counted += 1
        assert counted == 4 ** (d - h)
    print(
        f"d={d} h={h}: {len(all_points)} points, "
        f"{len(line_sizes)} spanned lines (maximum {max(line_sizes.values())}), "
        f"{len(endpoints)} endpoints with {4 ** (d - h)} designated spokes each"
    )


if __name__ == "__main__":
    for dimension, weight in [(2, 1), (3, 1), (3, 2)]:
        check(dimension, weight)
