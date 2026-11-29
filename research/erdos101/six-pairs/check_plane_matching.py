"""Exhaust the fourth-mark choices on six rational spokes through one pin."""

from fractions import Fraction
from itertools import combinations, permutations, product
from collections import Counter, defaultdict

from check_table_capture import line, shell_points


def determinant3(a, b, c):
    return (a[0] * (b[1]*c[2] - b[2]*c[1])
            - a[1] * (b[0]*c[2] - b[2]*c[0])
            + a[2] * (b[0]*c[1] - b[1]*c[0]))


def subtract(a, b):
    return tuple(i-j for i, j in zip(a, b))


def check_products():
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    centers = basis + [(1, 1, 1), (2, 1, 1), (1, 3, 1)]
    axes = [(-2, 0, 0), (0, -2, 0), (0, 0, -2),
            (1, 1, 0), (1, 0, -1), (1, 2, 3), (1, -1, 1)]

    def dot(v, w):
        return sum(a*b for a, b in zip(v, w))

    def shifted_identity(scalar, v, w):
        return [[scalar*int(i == j) + v[i]*w[j] for j in range(3)] for i in range(3)]

    def rank_at_most_one(matrix, shift):
        rows = [[matrix[i][j] - shift*int(i == j) for j in range(3)] for i in range(3)]
        return all(rows[i][a]*rows[j][b] == rows[i][b]*rows[j][a]
                   for i, j in combinations(range(3), 2)
                   for a, b in combinations(range(3), 2))

    counts = [0, 0, 0]
    for r, s in permutations(centers, 2):
        for left, right in product(axes, repeat=2):
            scale = 1 + dot(s, right)
            if not scale or not 1 + dot(r, left):
                continue
            hr = shifted_identity(1, r, left)
            scaled_inverse = shifted_identity(scale, s, tuple(-a for a in right))
            g = [[dot(row, col) for col in zip(*hr)] for row in scaled_inverse]
            # One eigenvalue is scale. A different repeated eigenvalue must
            # equal half the remaining trace.
            other = Fraction(sum(g[i][i] for i in range(3)) - scale, 2)
            if rank_at_most_one(g, scale):
                assert left == right
                counts[0] += 1
            elif rank_at_most_one(g, other):
                assert other != scale and dot(r, right) == dot(s, left) == 0
                counts[1] += 1
            else:
                counts[2] += 1
    assert all(counts)
    print(f"Central-map products: {counts[0]} shared-axis, {counts[1]} other central, "
          f"{counts[2]} noncentral.")


def shell_fourth_ray_check():
    traces = defaultdict(set)
    for p, q in combinations(shell_points(), 2):
        traces[line(p, q)].update((p, q))
    pencils = defaultdict(list)
    for marks in traces.values():
        if len(marks) == 4:
            for r in marks:
                pencils[r].append(sorted(marks - {r}))

    totals = Counter()
    for r, spokes in pencils.items():
        menus = {}
        common = None
        for spoke in spokes:
            offered = set()
            for u in spoke:
                axis = next(i for i in (0, 1) if u[i] != r[i])
                menus[u] = [Fraction(v[axis] - u[axis], r[axis] - v[axis])
                            for v in spoke if v != u]
                offered.update(menus[u])
            common = offered if common is None else common & offered
        assert common
        totals["covered_pins"] += 1
        for carriers in combinations(spokes, 4):
            for points in product(*carriers):
                # Cofactors of the four homogeneous source columns.
                coeffs = []
                for skip in range(4):
                    a, b, c = (p for i, p in enumerate(points) if i != skip)
                    area = (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
                    coeffs.append((-1)**skip * area)
                orders = 6 * sum(bool(c) for c in coeffs)
                if not orders:
                    continue
                totals["supported"] += orders
                terms = [[c * b for b in menus[u]] for c, u in zip(coeffs, points)]
                left = {i+j for i, j in product(*terms[:2])}
                if any(-i-j in left for i, j in product(*terms[2:])):
                    totals["passing"] += orders
    print(f"117-point shell, ordered four-ray tests: {totals['passing']} passing "
          f"out of {totals['supported']} supported.")
    return totals


def main():
    check_products()
    heights = [(124, 4719, 9121), (616, 673, 7442), (3372, 4371, 7801),
               (815, 2117, 9003), (3094, 7640, 9541), (2718, 4452, 7616)]
    rows = [list((t, a, b) for a, b in permutations(ys, 2))
            for t, ys in enumerate(heights, start=1)]
    tested = 0
    for spokes in combinations(rows, 4):
        for p, q, r, s in product(*spokes):
            # All four records (abscissa, source height, target height)
            # could lie on the graph of an affine function only if coplanar.
            assert determinant3(subtract(q, p), subtract(r, p), subtract(s, p)) != 0
            tested += 1
    assert tested == 19440

    # Send the shared vertical point at infinity to (0,1) in a finite chart.
    pin = (Fraction(0), Fraction(1))
    marks = [pin] + [(Fraction(t, a+1), Fraction(a, a+1))
                     for t, ys in enumerate(heights, start=1) for a in ys]
    traces = set()
    for i, j in combinations(range(len(marks)), 2):
        x, y = marks[i]
        dx, dy = subtract(marks[j], marks[i])
        trace = frozenset(k for k, (u, v) in enumerate(marks) if (u-x)*dy == (v-y)*dx)
        traces.add(trace)
    rich = [trace for trace in traces if len(trace) >= 3]
    assert len(rich) == 6 and all(len(trace) == 4 and 0 in trace for trace in rich)
    print(f"{tested} choices across four spokes rejected; 19 finite rational marks, "
          "exactly six four-point lines, all through the same pin.")
    counts = shell_fourth_ray_check()
    assert (counts["passing"], counts["supported"], counts["covered_pins"]) == (58320, 1221480, 117)


if __name__ == "__main__":
    main()
