"""Check the private-prime and two-anchor arguments with exact arithmetic."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import isqrt

from check_table_capture import interpolate, line, shell_points


def fraction_on_line(origin, numerator, denominator):
    axis = next(i for i in (0, 1) if denominator[i] != origin[i])
    value = Fraction(numerator[axis] - origin[axis], denominator[axis] - origin[axis])
    assert interpolate(origin, denominator, value) == numerator
    return value


def private_prime_probe():
    marks = list(product(range(4), repeat=2))
    lines = defaultdict(set)
    for a, b in combinations(marks, 2):
        lines[line(a, b)].update((a, b))
    carriers = [points for points in lines.values() if len(points) == 4]
    assert len(carriers) == 10 and max(map(len, lines.values())) == 4

    linear = {p: 1 + p[0] + 5 * p[1] for p in marks}
    primes = {}
    modulus, residue, candidate = 1, 0, 100
    for p in marks:
        candidate += 1
        while any(candidate % d == 0 for d in range(2, isqrt(candidate) + 1)):
            candidate += 1
        primes[p] = candidate
        square = candidate**2
        local = (candidate - 1) * pow(linear[p], -1, square) % square
        residue += modulus * ((local - residue) * pow(modulus, -1, square) % square)
        modulus *= square
    t = Fraction(residue, 1 + 100 * modulus * max(linear.values()))
    weights = {p: 1 + t * linear[p] for p in marks}
    assert all(1 <= w < Fraction(101, 100) for w in weights.values())
    mapped = {p: tuple(c / weights[p] for c in p) for p in marks}

    def valuation(z, prime):
        def exponent(number):
            count = 0
            while number % prime == 0:
                count += 1
                number //= prime
            return count
        return exponent(abs(z.numerator)) - exponent(z.denominator)

    checked = 0
    for carrier in carriers:
        for x, y, z in permutations(carrier, 3):
            original = fraction_on_line(x, y, z)
            value = fraction_on_line(mapped[x], mapped[y], mapped[z])
            assert value == original * weights[z] / weights[y]
            assert all(valuation(value, prime) == int(p == z) - int(p == y)
                       for p, prime in primes.items())
            checked += 1
    cycle = [((1, 0), (0, 0), (3, 0)),
             ((3, 1), (3, 0), (3, 3)),
             ((1, 1), (3, 3), (0, 0))]
    old, new = Fraction(1), Fraction(1)
    for x, y, z in cycle:
        old *= fraction_on_line(x, y, z)
        new *= fraction_on_line(mapped[x], mapped[y], mapped[z])
    assert old == new == Fraction(-1, 2)
    print(f"{checked} ordered rational ratios checked against all {len(primes)} prime valuations.")


def anchor_probe():
    y, base, x, col = (0, 0), (0, 4), (1, 0), (7, 11)
    z = interpolate(x, y, 2)
    triples = [(x, y, z), (x, base, interpolate(x, base, 2)),
               (interpolate(z, base, 2), base, z),
               (col, base, interpolate(col, base, 2)),
               (col, y, interpolate(col, y, 2))]
    marks = set().union(*map(set, triples))
    fourth = []
    for a, r, b in triples:
        eq = line(a, b)
        assert {p for p in marks if eq[0]*p[0] + eq[1]*p[1] + eq[2] == 0} == {a, r, b}
        others = {line(p, q) for p, q in combinations(marks, 2)} - {eq}
        for k in range(3, 200):
            v = interpolate(a, r, k)
            if v not in marks and all(A*v[0] + B*v[1] + C for A, B, C in others):
                marks.add(v)
                fourth.append(v)
                break
        else:
            raise AssertionError("no fourth mark")
    counts = Counter(line(a, b) for a, b in combinations(marks, 2))
    assert max(counts.values()) == 6
    assert all(counts[line(a, b)] == 6 for a, r, b in triples)

    def gains_and_flags(rows, transform):
        g, adjacency = {}, defaultdict(set)
        for a, r, b in rows:
            s = fraction_on_line(transform(a), transform(r), transform(b))
            assert (r, a) not in g and (r, b) not in g
            g[r, a], g[r, b] = 1 - s, s
            adjacency[r].add(a)
        flags = {}
        for a, r, b in rows:
            for basepoint in adjacency:
                if basepoint == r or (basepoint, a) not in g or (basepoint, b) not in g:
                    continue
                for c in (adjacency[r] & adjacency[basepoint]) - {a}:
                    scale = g[basepoint, c] / g[r, c]
                    u = scale * g[r, a] / g[basepoint, a]
                    v = scale * g[r, b] / g[basepoint, b]
                    va, vb, vr = (transform(p) + (1,) for p in (a, b, r))
                    assert all(u*g[basepoint, a]*va[i] + v*g[basepoint, b]*vb[i] == scale*vr[i]
                               for i in range(3))
                    flags[basepoint, c, r, a, b] = (u, v)
        return flags

    def chart(p):
        w = 1 + Fraction(p[0] + 5 * p[1], 10000)
        return tuple(c / w for c in p)

    pivot = base, col, y, x, z
    old = gains_and_flags(triples, lambda p: p)
    assert old[pivot] == (1, 1) and old == gains_and_flags(triples, chart)
    changed = list(triples)
    changed[3] = col, base, fourth[3]
    new = gains_and_flags(changed, lambda p: p)
    assert new[pivot][0] == new[pivot][1] != 1 and new == gains_and_flags(changed, chart)
    print("Five four-point lines passed both anchor tests, including a changed fourth-mark choice.")


def shell_anchor_probe():
    marks = shell_points()
    traces = defaultdict(set)
    for p, q in combinations(marks, 2):
        traces[line(p, q)].update((p, q))
    assert max(map(len, traces.values())) == 4
    carriers = [frozenset(points) for points in traces.values() if len(points) == 4]
    menus, carrier_of = {}, {}
    neighbors = defaultdict(set)
    for trace in carriers:
        for r, p in permutations(trace, 2):
            carrier_of[r, p] = trace
            menus[r, p] = {fraction_on_line(q, r, p) for q in trace - {r, p}}
            neighbors[r].add(p)
    supports = Counter()
    witnesses = defaultdict(set)
    for trace in carriers:
        for y in trace:
            for x, z in combinations(sorted(trace - {y}), 2):
                s = fraction_on_line(x, y, z)
                for base in (neighbors[x] & neighbors[z]) - trace:
                    left = {g / (1 - s) for g in menus[base, x]}
                    right = {g / s for g in menus[base, z]}
                    for col in (neighbors[y] & neighbors[base]) - trace - {base}:
                        physical = {trace, carrier_of[base, x], carrier_of[base, z],
                                    carrier_of[base, col], carrier_of[y, col]}
                        if len(physical) != 5:
                            continue
                        supports["flags"] += 1
                        row = {g/h for g, h in product(menus[base, col], menus[y, col])}
                        if left & right & row:
                            supports["balanced"] += 1
                            witnesses[base, col].add(trace)
    best = max(map(len, witnesses.values()), default=0)
    covered = len(set().union(*witnesses.values()))
    print(f"Shell with {len(marks)} marks and {len(carriers)} four-lines: "
          f"{supports['flags']} supported flags, {supports['balanced']} balanced, "
          f"{covered} covered lines, at most {best} per anchor pair.")
    return supports, covered, best


if __name__ == "__main__":
    private_prime_probe()
    anchor_probe()
    supports, covered, best = shell_anchor_probe()
    assert (supports["flags"], supports["balanced"], covered, best) == (1440, 288, 54, 2)
