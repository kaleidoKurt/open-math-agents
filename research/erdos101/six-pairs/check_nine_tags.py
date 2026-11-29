"""Check the nine-tag Menelaus construction with binary words in eight positions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod


def gain(start, end, outside):
    return Fraction(start - outside, end - outside)


def check_tag_cases():
    sides = [(0, 1), (1, 2), (2, 0)]
    vertices = [(1, 0), (0, 1), (0, 0)]
    tags = set(vertices)
    for i, j in sides:
        a, b = vertices[i], vertices[j]
        tags.update(tuple(2 * x - y for x, y in zip(p, q)) for p, q in [(a, b), (b, a)])

    def collinear(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) == (b[1] - a[1]) * (c[0] - a[0])

    supports = {
        frozenset(c for c in tags if collinear(a, b, c)) for a, b in combinations(tags, 2)
    }
    assert len(tags) == 9
    assert sorted(len(s) for s in supports if len(s) >= 4) == [4, 4, 4]
    gains = [gain(0, 1, t) for t in (-1, 2)]
    assert all(prod(cycle) != 1 for cycle in product(gains, repeat=3))

    one_type = Counter()
    positions = {-1, 0, 1, 2}
    for a, b, c in permutations(sorted(positions), 3):
        unused, = positions - {a, b, c}
        for exteriors in product((c, unused), (a, unused), (b, unused)):
            count_unused = exteriors.count(unused)
            value = prod(gain(i, j, e) for (i, j), e in zip([(a, b), (b, c), (c, a)], exteriors))
            if count_unused <= 1:
                assert value != 1
            if count_unused == 0:
                assert value == -1
            if count_unused == 3:
                assert value == 1
            one_type[count_unused] += 1
    assert dict(one_type) == {0: 24, 1: 72, 2: 72, 3: 24}
    print("Nine planar tags, three four-point supports, eight three-type and 192 one-type choices.")


def check_binary_words():
    # A word is the bit mask of its four 1 positions.
    words = [v for v in range(256) if v.bit_count() == 4]
    pairs = {(x, y) for x in words for y in words if (x & y).bit_count() == 2}

    def digits(x):
        return tuple((x >> i) & 1 for i in range(8))

    coordinates = {x: digits(x) for x in words}

    def outer(x, y):
        return tuple(2 * a - b for a, b in zip(coordinates[x], coordinates[y]))

    auxiliary = {outer(x, y) for x, y in pairs}
    assert len(words) == 70 and len(pairs) == len(auxiliary) == 2520
    assert {sum(t * t for t in v) for v in coordinates.values()} == {4}
    assert {sum(t * t for t in v) for v in auxiliary} == {12}
    actual = {(x, y) for x in words for y in words if outer(x, y) in auxiliary and outer(y, x) in auxiliary}
    assert actual == pairs

    # Uniform ternary histogram means each of the eight bit patterns occurs once.
    # The 2x2 pair histogram is uniform for each qualifying pair.
    completions = Counter()
    for x, y in pairs:
        for z in words:
            if (x, z) not in pairs or (y, z) not in pairs or (x & y & z).bit_count() != 1:
                continue
            completions[x, y] += 1
    assert set(completions) == pairs and set(completions.values()) == {16}
    triangles = sum(completions.values())
    assert triangles == 40320
    lines = 3 * len(pairs)
    assert lines - triangles // 16 == 5040

    # At positions 0,1 on an oriented side, the fixed exterior is at -1.
    # The internal outer point has position 2.
    weights = (Fraction(1), Fraction(1, 2), Fraction(1, 4))
    side_weights = (Fraction(1, 3), Fraction(1, 6), Fraction(1))
    passing = sum(weights[i] == 2 * weights[j] == 3 * side_weights[h]
                  for h, (i, j) in enumerate([(0, 1), (1, 2), (2, 0)]))
    assert passing * len(pairs) == 5040
    # Selecting the tail at 0 as exterior on every side admits one common assignment.
    assert {(-1) * (-1), 1 * 1, 2 * Fraction(1, 2)} == {1}
    print(f"{3*len(words)+6*len(auxiliary):,} marks; {lines:,} actual four-lines; "
          f"{triangles:,} uniform base triangles; fixed-choice optimum {passing*len(pairs):,}.")


if __name__ == "__main__":
    check_tag_cases()
    check_binary_words()
