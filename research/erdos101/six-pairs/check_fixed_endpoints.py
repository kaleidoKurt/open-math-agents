"""Verify the connected fixed-shape example in exact planar and prime arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from random import Random

from check_high_rank_midpoints import line


def check():
    k = 3
    primes = (3, 5, 7, 11, 13, 17, 19, 23, 29)
    base = [u for u in product(range(2), repeat=4) if sum(u) == 2]
    eligible = [(u, v) for u in base for v in base if sum(a*b for a, b in zip(u, v)) == 1]
    assert len(eligible) == 24
    seen = {(0, base[0])}
    for _ in range(2*len(base)):
        for u, v in eligible:
            if (0, u) in seen or (1, v) in seen:
                seen.update(((0, u), (1, v)))
    assert len(seen) == 2*len(base)
    types = {(i, j): (Fraction(p, p-1), Fraction(2*p, 2*p-1), p)
             for (i, j), p in zip(product(range(k), repeat=2), primes)}
    scale = lcm(*(v.denominator for t, s, _ in types.values() for v in (t, s)))
    rng = Random(4130101)
    projection = [[rng.randrange(1, 10**10) for _ in range(2*k+4)] for _ in range(2)]

    def project(i, j, h, u, v):
        tags = [0] * (2*k)
        tags[i], tags[k+j] = 1-h, h
        coords = tags + [(1-h)*a+h*b for a, b in zip(u, v)]
        scaled = [Fraction(w)*scale for w in coords]
        assert all(w.denominator == 1 for w in scaled)
        return tuple(sum(a*int(w) for a, w in zip(row, scaled)) for row in projection)

    points, expected, labels = set(), {}, [{}, {}, {}]
    for (i, j), (t, s, prime) in types.items():
        alpha, beta = (1-s)/(t-s), (t-1)/(t-s)
        for u, v in eligible:
            a, b, c, d = [project(i, j, h, u, v) for h in (0, 1, t, s)]
            gain = lambda z: Fraction(a[0]-z[0], b[0]-z[0])
            assert (gain(c), gain(d)) == (prime, 2*prime)
            vectors = []
            for role, z, w in zip(labels, (c, d, b), (alpha, beta, 1)):
                vec = tuple(w*coord for coord in (*z, 1))
                assert role.setdefault(z, vec) == vec
                vectors.append(vec)
            assert all(x+y == z for x, y, z in zip(*vectors))
            key = line(a, b)
            assert key not in expected
            expected[key] = (i, j)
            points.update((a, b, c, d))
    assert all(len(role) == len(set(role.values())) for role in labels)
    incidences = Counter(line(p, q) for p, q in combinations(points, 2))
    assert max(incidences.values()) == 6
    assert {key for key, pairs in incidences.items() if pairs == 6} == set(expected)
    assert len(expected) == k*k*len(eligible)

    # Rectangles on (0,0),(i,0),(0,j),(i,j) have a prime unique to (i,j).
    # Check every choice of exterior in one physical word-pair copy.
    for mask in range(1 << (k*k)):
        gains = {(i, j): p * (1 + ((mask >> (i*k+j)) & 1)) for (i, j), (_, _, p) in types.items()}
        boxes = {(i,j): Fraction(gains[0,0]*gains[i,j], gains[0,j]*gains[i,0])
                 for i, j in product(range(1, k), repeat=2)}
        for key, box in boxes.items():
            pivot = types[key][2]
            assert box.numerator % pivot == 0 and box.numerator % (pivot*pivot) != 0
            assert all(v.numerator % pivot and v.denominator % pivot for h, v in boxes.items() if h != key)
    print(f"{len(points)} integer points, {len(expected)} actual four-lines of cross-ratio two. "
          f"All labels injective and all equations pass. Checked {1 << (k*k)} exterior assignments "
          f"with {(k-1)**2} independent four-cycle products in one copy.")


if __name__ == "__main__":
    check()
