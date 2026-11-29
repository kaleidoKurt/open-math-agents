"""Exact checks for three claims used in the notes. Uses the standard library."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd


def grid_check():
    # The two products of carrier-line equations both vanish at this seed.
    crosses = [(0, 1), (1, 2), (2, 0), (0, 2), (1, 0), (2, 1)]

    def triple(i, j):
        return {("A", i), ("B", j), ("C", i + j)}

    def cross(a, b):
        lines = [triple(a + i, b + j) for i, j in crosses]
        assert max(a + 2, b + 2) <= 9
        intersections = [left & right for left in lines[:3] for right in lines[3:]]
        assert all(len(s) == 1 for s in intersections)
        points = set.union(*intersections)
        assert len(points) == 9
        return points

    known = cross(0, 0) | {("B", 3)}

    def force(a, b, expected):
        missing = cross(a, b) - known
        assert missing == {expected}
        known.update(missing)

    force(0, 1, ("C", 4))
    force(1, 0, ("A", 3))
    for j in range(3, 9):
        force(j - 2, 1, ("C", j + 2))
        force(j - 1, 0, ("A", j + 1))
        force(0, j - 1, ("B", j + 1))
    for t in range(11, 18):
        a = min(7, t - 3)
        force(a, t - 3 - a, ("C", t))
    assert known == {("A", i) for i in range(10)} | {("B", j) for j in range(10)} | {
        ("C", t) for t in range(1, 18)}
    diagonal = [triple(j, j) for j in range(1, 6)]
    assert len(set.union(*diagonal)) == 15 and set.union(*diagonal) <= known
    assert triple(0, 1) <= known
    print("10 x 10 seed: 10 rows, 10 columns, 17 interior symbols;",
          "five disjoint collinear triples on the cubic.")


def interpolate(p, q, t):
    return tuple(x + t * (y - x) for x, y in zip(p, q))


def line(p, q):
    x, y = p
    u, v = q
    a, b, c = y - v, u - x, x * v - y * u
    divisor = gcd(gcd(a, b), c)
    assert divisor
    if next(z for z in (a, b, c) if z) < 0:
        divisor = -divisor
    return a // divisor, b // divisor, c // divisor


def has_coherent_lifts(triples):
    # If C=(1-t)A+tB, the unique coefficients for lifted A+B=C obey
    # scale(A)/scale(C)=1-t and scale(B)/scale(C)=t.
    graph = defaultdict(list)
    for a, b, c in triples:
        dim = next(i for i in (0, 1) if a[i] != b[i])
        t = Fraction(c[dim] - a[dim], b[dim] - a[dim])
        assert c == interpolate(a, b, t) and t not in (0, 1)
        for p, ratio in [(a, 1 - t), (b, t)]:
            graph[c].append((p, ratio))
            graph[p].append((c, 1 / ratio))
    scale = {}
    for start in graph:
        if start in scale:
            continue
        scale[start] = Fraction(1)
        queue = deque([start])
        while queue:
            p = queue.popleft()
            for q, ratio in graph[p]:
                want = scale[p] * ratio
                if q in scale:
                    if scale[q] != want:
                        return False
                else:
                    scale[q] = want
                    queue.append(q)
    return True


def quadrangle_check():
    u, v, w = (0, 0), (1, 0), (0, 1)
    points = {u, v, w}
    triples = []
    fourth = []
    completions = []
    specs = [
        ((4, 5), (-7, -3, 3, 2), (3, -5, -3, -5)),
        ((4, 1), (2, -2, 4, -4), (7, -6, 4, 7)),
    ]
    for h, (alpha, beta, gamma, theta), private in specs:
        b = interpolate(h, u, alpha)
        d = interpolate(h, v, beta)
        a = interpolate(b, w, gamma)
        z = interpolate(a, d, theta)
        completions.append(z)
        for (row, col, sym), t in zip([(h, b, u), (h, d, v), (a, b, w), (a, d, z)], private):
            other = interpolate(row, col, t)
            triples.append((row, col, sym))
            fourth.append(other)
            points.update([row, col, sym, other])
    assert len(points) == 21 and len(set(completions)) == 2
    all_lines = defaultdict(set)
    for p, q in combinations(points, 2):
        all_lines[line(p, q)].update([p, q])
    counts = Counter(len(marks) for marks in all_lines.values())
    assert counts == {2: 162, 4: 8}
    assert all(all_lines[line(a, b)] == {a, b, c, x}
               for (a, b, c), x in zip(triples, fourth))
    feasible = Counter()
    for r in range(9):
        feasible[r] = sum(has_coherent_lifts(sub) for sub in combinations(triples, r))
    assert list(feasible.values()) == [1, 8, 28, 56, 66, 40, 6, 0, 0]
    print("21 integer points: 162 ordinary lines, eight four-point lines;",
          "distinct rectangle completions", completions)
    print("Coherent prescribed subfamilies by size 0..8:", list(feasible.values()))


def cubic_control(m):
    rows = range(1, m + 1)
    cols = range(m + 1, 2 * m + 1)
    symbols = {-i - j for i, j in product(rows, cols)}
    assert len(symbols) == 2 * m - 1
    for i, j in product(rows, cols):
        k = -i - j
        # y = x^3. The other roots of x^3 - slope*x - intercept have sum zero.
        assert (j**3 - i**3) * (k - i) == (k**3 - i**3) * (j - i)
    print(f"Cubic control: {4*m-1} integer points, {m*m} distinct designated triples.")


def four_mark_triangle():
    vertices = [(0, 0), (12, 0), (0, 12)]
    sides = []
    points = set(vertices)
    for i, p in enumerate(vertices):
        q = vertices[(i + 1) % 3]
        choices = [interpolate(p, q, t) for t in (Fraction(1, 3), Fraction(1, 4))]
        points.update(choices)
        sides.append([(p, q, z) for z in choices])
    assert len(points) == 9
    carriers = defaultdict(set)
    for p, q in combinations(points, 2):
        # All coordinates are integers for the chosen triangle.
        key = line(tuple(map(int, p)), tuple(map(int, q)))
        carriers[key].update((p, q))
    assert max(map(len, carriers.values())) == 4
    assert sum(len(s) == 4 for s in carriers.values()) == 3
    assert all(not has_coherent_lifts(triples) for triples in product(*sides))
    print("Three four-point sides: all eight choices of an output per side fail one lift per mark.")


def shell_points():
    # The same input as the earlier two-shell integer projection.
    shell = set(permutations((6, 3, 3))) | set(permutations((5, 4, 3)))
    zero = (0, 0, 0)
    def scaled(x, t):
        return tuple(t * u for u in x)
    words = {scaled(u, 2) + scaled(v, 2) for u, v in product(shell, repeat=2)}
    for u in shell:
        words.update([scaled(u, 4) + zero, zero + scaled(u, 4),
                      scaled(u, 6) + zero, zero + scaled(u, 3)])
    def project(w):
        return tuple(sum(x * 4096**(i * stride) for i, x in enumerate(w)) for stride in (1, 6))
    return {project(w) for w in words}


def parallelogram_check(points):
    carriers = defaultdict(set)
    for p, q in combinations(points, 2):
        carriers[line(p, q)].update([p, q])
    rich = [marks for marks in carriers.values() if len(marks) == 4]
    assert max(map(len, carriers.values())) == 4
    counts = Counter()
    for o in points:
        mates = {x: carriers[line(o, x)] - {o, x} for x in points - {o}}
        palette = {}
        for x, choices in mates.items():
            dim = next(i for i in (0, 1) if o[i] != x[i])
            palette[x] = {}
            for p in choices:
                scale = Fraction(p[dim] - o[dim], x[dim] - p[dim])
                palette[x][p] = (scale*x[0], scale*x[1], scale)
        for marks in rich:
            if o in marks:
                continue
            counts["external pairs"] += 1
            if sum(bool(mates[x]) for x in marks) < 3:
                continue
            counts["three available spokes"] += 1
            found = four_directions = False
            for z in marks:
                for x, y in combinations(marks - {z}, 2):
                    t, = marks - {x, y, z}
                    for p, q, r in product(mates[x], mates[y], mates[z]):
                        vector_test = all(i+j == k for i, j, k in
                                          zip(palette[x][p], palette[y][q], palette[z][r]))
                        incidence_test = r in carriers[line(p, y)] and r in carriers[line(q, x)]
                        assert vector_test == incidence_test
                        if vector_test:
                            found = True
                            four_directions |= t in carriers[line(p, q)]
            counts["compatible"] += found
            counts["four compatible directions"] += four_directions
    print(f"Parallelogram test on {len(points)} marks and {len(rich)} four-lines:", dict(counts))
    return len(rich), counts


if __name__ == "__main__":
    grid_check()
    quadrangle_check()
    cubic_control(50)
    four_mark_triangle()
    # A projective image of a square with both side and diagonal directions marked.
    square = {(0, 0), (15, 0), (0, 30), (12, 12), (20, 0), (0, 60), (15, 15), (30, -30)}
    lines, positive = parallelogram_check(square)
    assert lines == 1 and positive["four compatible directions"] == 4
    lines, shell = parallelogram_check(shell_points())
    assert lines == 84 and shell["external pairs"] == 9492
    assert shell["three available spokes"] == 432 and shell["compatible"] == 0
