"""Exact tests for common cuts and paths assembled from three original edges."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_free_endpoints import canonical, cross, linear


def one_switch(signs):
    return sum(a != b for a, b in zip(signs, signs[1:])) <= 1


def signed_score(signs):
    a, b, c, d = signs
    return a * b + c * b + c * d - a * d


def make_fixture():
    dim = 4
    words = [tuple(s if i == j else 0 for j in range(dim))
             for i, s in product(range(dim), (-1, 1))]
    lines = []
    for u, v in product(words, repeat=2):
        if linear(u, v) == 0:
            first = tuple(2 * a - b for a, b in zip(u, v))
            last = tuple(2 * b - a for a, b in zip(u, v))
            lines.append(((-1, first), (0, u), (1, v), (2, last)))
    rng = Random(1014491)
    rows = [[rng.randrange(10**7, 10**8) for _ in range(dim)] for _ in range(2)]
    marks = {p for line in lines for p in line}
    xy = {p: (p[0] * 10**10 + linear(rows[0], p[1]), linear(rows[1], p[1]))
          for p in marks}
    assert len(set(xy.values())) == len(marks)
    assert all(max(x for (i, _), (x, y) in xy.items() if i == j) <
               min(x for (i, _), (x, y) in xy.items() if i == j + 1)
               for j in (-1, 0, 1))
    full = defaultdict(set)
    for p, q in combinations(marks, 2):
        key = canonical(cross((1, *xy[p]), (1, *xy[q])))
        full[key].update((p, q))
    assert max(map(len, full.values())) == 4
    assert {frozenset(s) for s in full.values() if len(s) == 4} == set(map(frozenset, lines))
    return xy, lines, Counter(map(len, full.values()))


def middle_tests(xy, lines, bins):
    by_pin = defaultdict(list)
    for a, b, c, d in lines:
        by_pin[b].append(a)
        by_pin[c].append(d)
    cuts = []
    for pin, neighbors in by_pin.items():
        x0, y0 = xy[pin]
        def slope(q):
            return Fraction(xy[q][1] - y0, xy[q][0] - x0)
        angles = sorted(map(slope, neighbors))
        forbidden = {slope(q) for q in xy if xy[q][0] != x0}
        assert len(angles) == len(set(angles)) == 6
        for i in range(1, bins):
            j = i * len(angles) // bins
            lo, hi = angles[j-1], angles[j]
            divisor = 2
            between = lo + (hi-lo)/divisor
            while between in forbidden:
                divisor += 1
                between = lo + (hi-lo)/divisor
            signs = {p: 1 if y-y0 > between*(x-x0) else -1
                     for p, (x, y) in xy.items()}
            for tie in (-1, 1):
                cuts.append({**signs, pin: tie})
    assert all(one_switch([cut[p] for p in row]) for row in lines for cut in cuts)
    return by_pin, cuts


def main():
    all_bits = tuple(product((-1, 1), repeat=4))
    admissible = [s for s in all_bits if one_switch(s)]
    assert len(admissible) == 8 and all(signed_score(s) == 2 for s in admissible)
    assert all(sum(s[i] for s in admissible) == 0 for i in range(4))
    assert [sum(s[i] * s[j] for s in admissible) for i, j in ((0, 1), (1, 2), (2, 3), (0, 3))] == [4, 4, 4, -4]
    xy, lines, occupancy = make_fixture()
    balanced = {p: 1 if y > 0 else -1 for p, (x, y) in xy.items()}
    assert all(y != 0 for x, y in xy.values())
    signs = [tuple(balanced[p] for p in row) for row in lines]
    assert all(sum(s[i] for s in signs) == 0 for i in range(4))
    assert all(signed_score(s) == 2 for s in signs)
    correlations = [Fraction(sum(s[i]*s[j] for s in signs), len(lines))
                    for i,j in ((0,1), (1,2), (2,3), (0,3))]
    assert max(map(abs, correlations)) >= Fraction(1, 2)
    bins = 3
    by_pin, cuts = middle_tests(xy, lines, bins)
    total = accepted = 0
    for _, b, c, _ in lines:
        at_edge = 0
        for a, d in product(by_pin[b], by_pin[c]):
            total += 1
            if all(one_switch(tuple(cut[p] for p in (a, b, c, d))) for cut in cuts):
                at_edge += 1
        assert 1 <= at_edge <= 4
        accepted += at_edge
    print(f"{len(xy)} rational plane marks, {len(lines)} actual four-lines, occupancies {dict(sorted(occupancy.items()))}.")
    print(f"Balanced-cut correlations {tuple(map(str, correlations))}.")
    print(f"{len(cuts)} shared cuts preserved every original line; {accepted} of {total} recombined paths passed.")


if __name__ == "__main__":
    main()
