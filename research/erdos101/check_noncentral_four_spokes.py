"""Check the rational sharp example for noncentral moves on four-point lines."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd

Point = tuple[int, int]
Line = tuple[int, int, int]


def pair_point(s: int, t: int) -> Point:
    return -(s + t), s * s + s * t + t * t


def carrier(p: Point, q: Point) -> Line:
    x, y = p
    u, v = q
    a, b, c = y - v, u - x, x * v - u * y
    scale = gcd(a, b, c)
    assert scale
    if a < 0 or (a == 0 and b < 0):
        scale = -scale
    return a // scale, b // scale, c // scale


def affine_signature(support: frozenset[Point], p: Point, q: Point) -> tuple[Fraction, ...]:
    axis = 0 if p[0] != q[0] else 1
    length = q[axis] - p[axis]
    return tuple(sorted(Fraction(z[axis] - p[axis], length) for z in support if z != p and z != q))


def count_square_lines(points: set[Point]) -> int:
    square = [p + q for p, q in product(points, repeat=2)]
    counts = Counter()
    for p, q in combinations(square, 2):
        delta = tuple(v - u for u, v in zip(p, q))
        pivot = next(i for i, value in enumerate(delta) if value)
        divisor = gcd(*delta) * (1 if delta[pivot] > 0 else -1)
        direction = tuple(x // divisor for x in delta)
        offset = tuple(direction[pivot] * p[j] - direction[j] * p[pivot]
                       for j in range(len(p)) if j != pivot)
        counts[direction, offset] += 1
    assert max(counts.values()) == comb(4, 2)
    return sum(c == comb(4, 2) for c in counts.values())


def check(size: int, guard: int) -> dict[str, int]:
    assert size >= 1 and guard >= 2
    r = 4 * size + 1
    den = r * r + r + 1
    row = r * (r + 1), r + 1, -r
    assert sum(row) == den and sum(x * x for x in row) == den * den

    # Each entry has denominator den before rotation. Scaling all parameters
    # by den squared gives integer coordinates for the whole construction.
    entries = [
        [den * g + slope * i for i in range(1, size + 1)]
        for g, slope in zip((guard, guard**4, guard**16), row)
    ]
    classes: list[set[Point]] = [set() for _ in range(4)]
    planted: dict[Line, frozenset[Point]] = {}
    shift, turn, last = row
    for aa, bb, cc in product(*entries):
        a, b, c = den * aa, den * bb, den * cc
        v = turn * aa + last * bb + shift * cc
        w = last * aa + shift * bb + turn * cc
        f = shift * aa + turn * bb + last * cc
        assert a + b + c == v + w + f
        assert a * b + b * c + c * a == v * w + w * f + f * v
        center, source, target, fourth = (
            pair_point(a, b), pair_point(a, c), pair_point(b, c), pair_point(v, w)
        )
        support = frozenset((center, source, target, fourth))
        assert len(support) == 4
        for group, point in zip(classes, (center, source, target, fourth)):
            group.add(point)
        line = carrier(center, source)
        assert carrier(center, target) == line and carrier(center, fourth) == line
        assert line not in planted
        planted[line] = support

        for s, t, before, after in ((a, b, source, target), (a, c, center, target),
                                    (b, c, center, source)):
            h = s - t
            x, y = before
            assert h != 0 and (x + h, y + h * x - h * t) == after

    rotated_count = 3 * size * size - 3 * size + 1
    assert [len(group) for group in classes] == [size * size] * 3 + [rotated_count]
    points = set.union(*classes)
    assert len(points) == 6 * size * size - 3 * size + 1
    pair_counts = Counter(carrier(p, q) for p, q in combinations(points, 2))
    four_lines = {line for line, count in pair_counts.items() if count == comb(4, 2)}
    assert max(pair_counts.values()) == comb(4, 2)
    assert four_lines == planted.keys() and len(four_lines) == size**3
    signatures = Counter(affine_signature(support, p, q) for support in planted.values()
                         for p, q in permutations(support, 2))
    assert len(signatures) == 12 * size**3 and max(signatures.values()) == 1
    result = {"m": size, "n": len(points), "four_lines": len(four_lines),
              "designated_centers": 3 * len(classes[0]), "matches_per_center": size,
              "distinct_affine_signatures": len(signatures)}
    if size == 2:
        result["four_lines_in_cartesian_square"] = count_square_lines(points)
        assert result["four_lines_in_cartesian_square"] == size**3 * (2 * len(points) + 1)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="*", type=int, default=[2, 3, 6, 9])
    parser.add_argument("--guard", type=int, default=19)
    args = parser.parse_args()
    for size in args.sizes:
        print(check(size, args.guard))
