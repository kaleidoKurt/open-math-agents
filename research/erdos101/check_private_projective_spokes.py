"""Verify a rational example with shared roots and no four successful rays."""

from itertools import combinations, product
from math import gcd
from random import Random


def line(p, q):
    a, b, c = p
    x, y, z = q
    h = (b*z-c*y, c*x-a*z, a*y-b*x)
    common = gcd(*h)
    assert common
    sign = 1 if next(v for v in h if v) > 0 else -1
    return tuple(sign*v // common for v in h)


def det4(rows):
    # Expansion by the first two columns. Row order within each minor is fixed.
    total = 0
    for i, j in combinations(range(4), 2):
        a, b = (x for x in range(4) if x not in (i, j))
        left = rows[i][0]*rows[j][1] - rows[j][0]*rows[i][1]
        right = rows[a][2]*rows[b][3] - rows[b][2]*rows[a][3]
        total += (-1)**(i+j+1)*left*right
    return total


def verify():
    rng = Random(101294)
    centers = [-2, -1]
    roots = [1, 2, 3, 4, 5, 6]
    points = [(v, v*v, 1) for v in centers+roots]
    carriers = {}
    for p in centers:
        rows = []
        for r in roots:
            width, slope = r-p, r+p
            d, e = rng.sample(range(10000, 1000000), 2)
            indices = [centers.index(p), len(centers)+roots.index(r)]
            for den in (d, e):
                indices.append(len(points))
                points.append((den*p+1, den*p*p+slope, den))
            carriers[line(points[indices[0]], points[indices[1]])] = set(indices)
            # u=1/width, d, e. Scale each four-column row by width.
            us = (1, width*d, width*e)
            rows.append([(width, width*slope, u, v) for u in us for v in us if u != v])
        excluded = 0
        for bundle in combinations(rows, 4):
            for matrix in product(*bundle):
                assert det4(matrix) != 0
                excluded += 1
        print(f"Center {p} excludes {excluded:,} four-ray projective prescriptions.")

    spanned = {}
    for i, j in combinations(range(len(points)), 2):
        spanned.setdefault(line(points[i], points[j]), set()).update((i, j))
    assert {l: pts for l, pts in spanned.items() if len(pts) >= 3} == carriers
    print(f"{len(points)} points, {len(carriers)} complete spokes, all other lines ordinary.")


if __name__ == "__main__":
    verify()
