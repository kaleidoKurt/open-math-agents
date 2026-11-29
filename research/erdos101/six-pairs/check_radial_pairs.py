"""Exact positive and negative examples for the radial pair test."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd
from random import Random


def line_key(p, q):
    a, b = p[1] - q[1], q[0] - p[0]
    c = -a * p[0] - b * p[1]
    pivot = a or b
    return (a / pivot, b / pivot, c / pivot)


def four_lines(points):
    incidence = defaultdict(set)
    for p, q in combinations(points, 2):
        incidence[line_key(p, q)].update((p, q))
    assert max(map(len, incidence.values())) == 4
    return {line: marks for line, marks in incidence.items() if len(marks) == 4}


def spectrum(pin, marks):
    other = sorted(marks - {pin})
    dx = other[0][0] - pin[0]
    slope = (other[0][1] - pin[1]) / dx
    return slope, [p[0] - pin[0] for p in other]


def interpolate_crossings():
    origin = (Fraction(0), Fraction(0))
    points = {origin}
    rng = Random(180925)
    for slope in range(1, 9):
        t = Fraction(rng.randrange(50, 5000))
        a = slope + 1
        image = (a * t + 1) / (t - a)
        assert t != image and (a * image + 1) / (image - a) == t
        for x in (t, image, Fraction(rng.randrange(7000, 20000))):
            points.add((x, slope * x))
    carriers = four_lines(points)
    assert len(points) == 25 and len(carriers) == 8
    for marks in carriers.values():
        slope, radii = spectrum(origin, marks)
        assert any(u * v == (slope + 1) * (u + v) + 1
                   for u, v in combinations(radii, 2))
    return len(carriers)


def common_pin_example():
    rng = Random(310511)
    pins = [(Fraction(i), Fraction(rng.randrange(100, 1000000))) for i in range(8)]
    points = set(pins)
    for a, b in combinations(pins, 2):
        for numerator in rng.sample(range(1, 1000000), 2):
            t = Fraction(numerator, 1000001)
            points.add(tuple(x + t * (y - x) for x, y in zip(a, b)))
    carriers = four_lines(points)
    assert len(points) == 64 and len(carriers) == 28
    assert all(len(set(pins) & marks) == 2 for marks in carriers.values())
    assert all(sum(pin in marks for marks in carriers.values()) == 7 for pin in pins)
    return pins, carriers


def residue(q, prime):
    assert gcd(q.denominator, prime) == 1
    return (q.numerator * pow(q.denominator, -1, prime)) % prime


def pair_rows(slope, radii, prime):
    s = residue(slope, prime)
    for u, v in combinations([residue(r, prime) for r in radii], 2):
        yield tuple(z % prime for z in (-(u + v), -(u + v) * s, -1, -s, u * v, u * v * s))


def extend_basis(basis, row, prime):
    row = list(row)
    for col, pivot in basis:
        scale = row[col]
        if scale:
            row = [(x - scale * y) % prime for x, y in zip(row, pivot)]
    col = next((i for i, x in enumerate(row) if x), None)
    if col is None:
        return None
    inverse = pow(row[col], -1, prime)
    normalized = tuple(x * inverse % prime for x in row)
    # Row insertion order suffices. Every new vector vanishes at all earlier pivots.
    return basis + [(col, normalized)]


def independent_choices(options, prime, basis=()):
    if not options:
        return 1
    count = 0
    for row in options[0]:
        larger = extend_basis(list(basis), row, prime)
        if larger is not None:
            count += independent_choices(options[1:], prime, larger)
    return count


def check_shared_pins():
    # The Mersenne prime 2^31-1. Nonzero determinant here implies nonzero over Q.
    prime = 2147483647
    pins, carriers = common_pin_example()
    counts = Counter()
    for pin in pins:
        spokes = [spectrum(pin, m) for m in carriers.values() if pin in m]
        options = [list(pair_rows(s, ts, prime)) for s, ts in spokes]
        for chosen in combinations(options, 6):
            tested = independent_choices(chosen, prime)
            assert tested == 3**6, (pin, tested)
            counts["full_rank"] += tested
    assert counts["full_rank"] == 40824
    return counts["full_rank"]


if __name__ == "__main__":
    print(f"Nonlinear rational involution matched all {interpolate_crossings()} spokes.")
    print(f"Eight shared pins, 64 marks, 28 four-point lines. "
          f"All {check_shared_pins()} six-spoke pair choices have full rank.")
