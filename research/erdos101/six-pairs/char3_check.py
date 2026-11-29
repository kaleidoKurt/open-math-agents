"""Exact finite checks for char3-lifts.md. Uses only the Python standard library."""

from collections import Counter
from itertools import combinations, product


def incidence_table(modulus):
    return {
        (i, j): frozenset(enumerate((i, j, (i + j) % modulus, (i - j) % modulus)))
        for i, j in product(range(modulus), repeat=2)
    }


def check_obstruction():
    blocks = incidence_table(3)
    labels = Counter(label for block in blocks.values() for label in block)
    assert len(blocks) == 9 and len(labels) == 12
    assert set(labels.values()) == {3}
    assert all(len(block) == 4 for block in blocks.values())
    pair_crossings = Counter()
    for first, second in combinations(blocks.values(), 2):
        shared = first & second
        assert len(shared) == 1
        pair_crossings.update(shared)
    assert len(pair_crossings) == 12 and set(pair_crossings.values()) == {3}
    assert not frozenset.intersection(*blocks.values())
    print("Ternary grid: 9 blocks, 12 labels, all 36 block pairs covered once.")


def ray(vector):
    for coordinate in vector:
        if coordinate:
            return tuple(entry * coordinate % 3 for entry in vector)
    raise ValueError("zero has no projective ray")


def dot(first, second):
    return sum(x * y for x, y in zip(first, second)) % 3


def check_projective_quotient():
    vectors = list(product(range(3), repeat=3))
    points = {ray(v) for v in vectors if any(v)}
    lines = [frozenset(p for p in points if dot(p, normal) == 0) for normal in points]
    assert len(points) == len(set(lines)) == 13
    assert all(len(line) == 4 for line in lines)
    assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
    counts = Counter()
    fibers = Counter()
    for first, second in product(vectors, repeat=2):
        images = {p: (dot(first, p), dot(second, p)) for p in points}
        kept = [line for line in lines if all(any(images[p]) for p in line)]
        fibers[len(kept)] += 1
        counts.update(kept)
    assert fibers == {0: 105, 9: 624}
    assert set(counts.values()) == {432} and 432 * 27 == len(vectors) ** 2 * 16
    print("PG(2,3): each of 13 lines survives 432/729 maps; each surjection keeps 9.")


def check_quartic():
    # GF(27) in the basis 1,t,t^2 with t^3=t+1. The cubic has no root in GF(3).
    zero = (0, 0, 0)
    field = list(product(range(3), repeat=3))

    def add(first, second):
        return tuple((a + b) % 3 for a, b in zip(first, second))

    def multiply(first, second):
        coefficients = [0] * 5
        for i, j in product(range(3), repeat=2):
            coefficients[i + j] += first[i] * second[j]
        for power in (4, 3):
            coefficients[power - 2] += coefficients[power]
            coefficients[power - 3] += coefficients[power]
        return tuple(value % 3 for value in coefficients[:3])

    square = {x: multiply(x, x) for x in field}
    fourth = {x: square[square[x]] for x in field}
    squares = {square[x] for x in field if x != zero}
    nonsquares = set(field) - squares - {zero}
    counts = Counter()
    for slope, intercept in product(field, repeat=2):
        roots = {x for x in field if fourth[x] == add(multiply(slope, x), intercept)}
        assert len(roots) <= 4
        if len(roots) == 4:
            assert roots <= squares or roots <= nonsquares
            counts[roots <= squares] += 1
    assert counts == {True: 13, False: 13}
    print("GF(27) quartic: 26 four-lines, 13 in each multiplicative class.")


def check_integer_table():
    m = 24
    blocks = {
        (i, j): frozenset(enumerate((i, j, i + j, i - j)))
        for i, j in product(range(1, m + 1), repeat=2)
    }
    neighbors = {}
    used_pairs = set()
    for block in blocks.values():
        for label in block:
            neighbors.setdefault(label, set()).update(block - {label})
        for pair in combinations(sorted(block), 2):
            assert pair not in used_pairs
            used_pairs.add(pair)
    assert len(neighbors) == 6 * m - 2
    interior = [block for (i, j), block in blocks.items()
                if m <= 3 * i <= 2 * m and m <= 3 * j <= 2 * m]
    minimum = min(
        len((neighbors[x] & neighbors[y]) - block)
        for block in interior for x, y in combinations(block, 2)
    )
    assert minimum >= m // 8
    print(f"Integer table: {len(neighbors)} labels, {len(blocks)} blocks, "
          f"{len(interior)} tested interior blocks, minimum {minimum} external neighbors.")


if __name__ == "__main__":
    check_obstruction()
    check_projective_quotient()
    check_quartic()
    check_integer_table()
