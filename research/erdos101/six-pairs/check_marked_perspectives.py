"""Check all six projections between any two touching four-point lines."""

from collections import Counter, defaultdict
from itertools import combinations, permutations
from math import gcd

from check_table_capture import shell_points


def normalized(values):
    divisor = gcd(gcd(values[0], values[1]), values[2])
    assert divisor
    if next(x for x in values if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in values)


def cross(p, q):
    return normalized((p[1] * q[2] - p[2] * q[1],
                       p[2] * q[0] - p[0] * q[2],
                       p[0] * q[1] - p[1] * q[0]))


def count_perspectives(affine_points):
    points = {normalized((x, y, 1)) for x, y in affine_points}
    traces = defaultdict(set)
    for p, q in combinations(points, 2):
        traces[cross(p, q)].update((p, q))
    assert max(map(len, traces.values())) == 4
    carriers = [(line, marks) for line, marks in traces.items() if len(marks) == 4]
    centers = Counter()
    participating = defaultdict(set)
    pairs = 0
    matched_pairs = 0
    for (left, lm), (right, rm) in combinations(carriers, 2):
        shared = lm & rm
        if not shared:
            continue
        pairs += 1
        a, b, c = sorted(lm - shared)
        successes = 0
        for x, y, z in permutations(rm - shared):
            o = cross(cross(a, x), cross(b, y))
            if sum(i * j for i, j in zip(o, cross(c, z))) == 0:
                successes += 1
                centers[o] += 1
                participating[o].update((left, right))
        matched_pairs += successes > 0
    marked = sum(count for o, count in centers.items() if o in points)
    ideal = sum(count for o, count in centers.items() if o[2] == 0)
    return (len(points), len(carriers), pairs, matched_pairs, sum(centers.values()),
            len(centers), marked, ideal, max(map(len, participating.values()), default=0))


if __name__ == "__main__":
    expected = [
        ("shell", shell_points(), (117, 84, 480, 480, 480, 33, 0, 408, 52)),
        ("grid", [(x, y) for x in range(4) for y in range(4)],
         (16, 10, 32, 32, 32, 5, 0, 24, 8)),
    ]
    for name, points, counts in expected:
        actual = count_perspectives(points)
        assert actual == counts, (name, actual)
        print(f"{name}: {actual[3]} of {actual[2]} touching pairs match, "
              f"{actual[5]} centers, {actual[6]} matches at marked centers.")
