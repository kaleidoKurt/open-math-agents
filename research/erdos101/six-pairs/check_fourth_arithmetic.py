"""Exact finite checks for ordered projective frames, Laurent weights and shells."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def det3(p, q, r):
    return sum(p[i] * det((q[(i+1)%3], q[(i+2)%3]),
                          (r[(i+1)%3], r[(i+2)%3])) for i in range(3))


def standard(entries):
    v = tuple(map(F, entries))
    factor = next(x for x in v if x)
    return tuple(x / factor for x in v)


def matmul(g, h):
    a, b, c, d = g
    e, f, k, l = h
    return standard((a*e+b*k, a*f+b*l, c*e+d*k, c*f+d*l))


def inverse(g):
    a, b, c, d = g
    return standard((d, -b, -c, a))


def act(g, p):
    a, b, c, d = g
    return standard((a*p[0]+b*p[1], c*p[0]+d*p[1]))


def frame(p, q, r):
    a, b = det(r, q), det(p, r)
    assert a and b and det(p, q)
    return standard((a*p[0], b*q[0], a*p[1], b*q[1]))


def circular_order(p):
    return (0, p[0]/p[1]) if p[1] else (1, 0)


def check_frames():
    size = 67
    left_chart, right_chart = ((1, 4, 2, -10), (3, -1, 1, -29))
    x = [act(left_chart, (i, 1)) for i in range(size)]
    y = [act(right_chart, (i, 1)) for i in range(size)]
    xs, ys = sorted(x, key=circular_order), sorted(y, key=circular_order)
    rx, ry = {p: i for i, p in enumerate(xs)}, {p: i for i, p in enumerate(ys)}
    patterns = defaultdict(list)
    total = 0
    signs = set()
    max_gap = 0
    for slope in (-1, 1):
        for offset in range(-12, 13):
            shift = offset + (size-1 if slope == -1 else 0)
            g = matmul(right_chart, matmul((slope, shift, 0, 1), inverse(left_chart)))
            orientation = 1 if det(g[:2], g[2:]) > 0 else -1
            matches = []
            for i, source in enumerate(x):
                j = slope*i+shift
                if 0 <= j < size and (3*i+offset) % 8 not in (0, 1):
                    assert act(g, source) == y[j]
                    matches.append((rx[source], ry[y[j]]))
            matches.sort()
            total += len(matches)
            signs.add(orientation)
            all_two_gaps = [0, 0]
            for i, (u, v) in enumerate(matches):
                a, b = matches[(i+1) % len(matches)]
                c, d = matches[(i+2) % len(matches)]
                du, eu = (a-u) % size, (c-u) % size
                dv, ev = orientation*(b-v) % size, orientation*(d-v) % size
                assert 0 < du < eu and 0 < dv < ev
                all_two_gaps[0] += eu
                all_two_gaps[1] += ev
                max_gap = max(max_gap, eu, ev)
                if max(eu, ev) <= 9:
                    patterns[(orientation, du, eu, dv, ev)].append((g, u, v))
            assert all_two_gaps == [2*size, 2*size]
    verified = 0
    for (sign, du, eu, dv, ev), edges in patterns.items():
        for g, u, v in edges:
            left = frame(xs[u], xs[(u+du) % size], xs[(u+eu) % size])
            right = frame(ys[v], ys[(v+sign*dv) % size], ys[(v+sign*ev) % size])
            assert matmul(g, left) == right
            verified += 1
    assert len(signs) == 2 and verified < total and max_gap > 9
    print("Ordered frames:", verified, "original matches;",
          len(patterns), "patterns; largest pattern", max(map(len, patterns.values())))


def product_of_differences(vals, weights, pair1, pair2):
    terms = defaultdict(F)
    for i, j in product(range(2), repeat=2):
        a, b = pair1[i], pair2[j]
        terms[weights[a]+weights[b]] += (-1)**(i+j)*vals[a]*vals[b]
    return {k: v for k, v in terms.items() if v}


def check_laurent():
    checked = exceptional = 0
    for base in ((F(1), F(-1), F(2), F(1, 2)), (F(1), F(2), F(3), F(6))):
        for vals in permutations(base):
            for weights in product(range(-1, 2), repeat=4):
                num = product_of_differences(vals, weights, (0, 2), (1, 3))
                den = product_of_differences(vals, weights, (0, 3), (1, 2))
                shift = min(num)-min(den)
                factor = num[min(num)]/den[min(den)]
                checked += 1
                if num == {k+shift: factor*v for k, v in den.items()}:
                    assert shift == 0
                    if len(set(weights)) > 1:
                        order = sorted(range(4), key=weights.__getitem__)
                        i, j, k, l = order
                        assert weights[i] < weights[j] == weights[k] < weights[l]
                        assert vals[j] == -vals[k]
                        exceptional += 1
    assert exceptional
    print("Laurent polynomials:", checked, "identities tested;", exceptional,
          "moving constant-ratio tuples, all with opposite middle entries")


def line_key(p, q):
    direction = tuple(b-a for a, b in zip(p, q))
    g = gcd(*direction)
    if next(x for x in direction if x) < 0:
        g = -g
    v = tuple(x//g for x in direction)
    return v, tuple(p[i]*v[j]-p[j]*v[i] for i, j in combinations(range(len(p)), 2))


def check_shells():
    t = 30
    spheres = defaultdict(list)
    for x in product(range(1, 4), repeat=4):
        spheres[sum(a*a for a in x)].append(x)
    X = max(spheres.values(), key=len)
    shells = defaultdict(list)
    for x, y in combinations(X, 2):
        shells[sum((a-b)**2 for a, b in zip(x, y))].append((x, y))
    family = max(shells.values(), key=len)
    points = {tuple(2*a for a in x) for x in X}
    labels = set()
    for x, y in family:
        sample = [tuple(a+b+k*(a-b) for a, b in zip(x, y)) for k in (-t, -1, 1, t)]
        keys = {line_key(p, q) for p, q in combinations(sample, 2)}
        assert len(keys) == 1 and keys.isdisjoint(labels)
        labels.update(keys)
        points.update(sample)
    counts = Counter(line_key(p, q) for p, q in combinations(points, 2))
    assert max(counts.values()) == 6 and all(counts[k] == 6 for k in labels)
    ratio = F((t+1)**2, (t-1)**2)
    for p in (2, 3, 5):
        assert ratio.numerator % p == ratio.denominator % p != 0
    print("Shell:", len(points), "points,", len(labels),
          "designated carriers; exact cap four; bad primes 2, 3, 5")


def check_quadrics():
    grid = [(x, y, 1) for x in range(4) for y in range(3)]
    tests = ((1, 0, 0), (0, 1, 0), (0, 0, 1),
             (1, 1, 0), (1, 0, 1), (0, 1, 1))
    cases = identical = 0
    for u in combinations(grid, 4):
        collinear = all(det3(*triple) == 0 for triple in combinations(u, 3))
        for k in (F(-1), F(2), F(3, 2), F(4, 3)):
            def quad(p):
                a, b, c, d = u
                return det3(p, a, c)*det3(p, b, d)-k*det3(p, a, d)*det3(p, b, c)
            assert all(quad(v) == 0 for v in u)
            if all(quad(p) == 0 for p in tests):
                assert collinear
                identical += 1
            cases += 1
    assert identical
    print("Pencil quadrics:", cases, "prescriptions;", identical,
          "identities, all with collinear sources")


if __name__ == "__main__":
    check_frames()
    check_laurent()
    check_shells()
    check_quadrics()
