"""Exact plane incidence and normalization checks for the two-endpoint argument."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product


def carrier(p, q):
    if p[0] == q[0]:
        return (None, p[0])
    slope = (q[1] - p[1]) / (q[0] - p[0])
    return (slope, p[1] - slope * p[0])


def incidence_counts(points):
    lines = defaultdict(set)
    for p, q in combinations(points, 2):
        lines[carrier(p, q)].update((p, q))
    return lines


def cubic_point(x):
    return x, x**3


def finish_carriers(points, records):
    # A generic rational point on a prescribed carrier avoids every other
    # secant of the current finite set. Iterate rational choices exactly.
    marks = set(points)
    for a, c, b in records:
        native = carrier(a, c)
        current = incidence_counts(marks)
        assert current[native] == {a, c, b}
        for k in range(2, 10000):
            t = F(k + 1, 3*k + 1)
            d = tuple((1-t)*x + t*y for x, y in zip(a, c))
            if d in marks:
                continue
            if all(carrier(d,p) == native or carrier(d,p) not in current for p in marks):
                marks.add(d)
                break
        else:
            raise AssertionError("No generic fourth mark within search range")
    lines = incidence_counts(marks)
    assert max(map(len, lines.values())) == 4
    assert {key for key, group in lines.items() if len(group) == 4} == {
        carrier(a,c) for a,c,b in records
    }
    return len(marks), len(lines)


def exercise(scale):
    a0, c0 = F(1), F(3)
    b0 = -a0-c0
    rows = [0, 2, 5, 7, 9]
    cols = [0, 1, 3, 5, 7]
    m, offset = carrier(cubic_point(a0), cubic_point(c0))
    def height(point):
        return scale * (point[1] - m*point[0] - offset)
    aset = {i: cubic_point(a0+F(i,scale)) for i in rows}
    cset = {j: cubic_point(c0+F(j,scale)) for j in cols}
    bset = {k: cubic_point(b0-F(k,scale)) for k in set(i+j for i,j in product(rows,cols))}
    records = []
    max_error = 0
    for i,j in product(rows,cols):
        a,c,b = aset[i],cset[j],bset[i+j]
        assert carrier(a,c) == carrier(a,b)
        u,v,w = map(height,(a,c,b))
        lam = (b[0]-a[0]) / (c[0]-a[0])
        lam0 = (b[0]-a0) / (c0-a0)
        assert w == (1-lam)*u+lam*v
        error = w - ((1-lam0)*u+lam0*v)
        assert error == (lam-lam0)*(v-u)
        max_error = max(abs(error),max_error)
        records.append((a,c,b))
    for family in (aset,cset):
        assert min(abs(height(x)-height(y)) for x,y in combinations(family.values(),2)) >= 1
    limiting_lam = (b0-a0)/(c0-a0)
    slopes = [3*x*x-m for x in (a0,c0,b0)]
    for i,j in product(rows,cols):
        u,v,w = slopes[0]*i, slopes[1]*j, -slopes[2]*(i+j)
        assert w == (1-limiting_lam)*u+limiting_lam*v
    count, lines = finish_carriers(set(aset.values()) | set(cset.values()) | set(bset.values()), records)
    return count, lines, max_error


if __name__ == "__main__":
    previous = None
    for scale in (64, 512, 4096):
        count, pairs_of_marks, error = exercise(scale)
        assert error > 0 and error*scale < 6000
        if previous is not None:
            assert error < previous/6
        previous = error
        print(f"Scale {scale}: {count} rational points, {pairs_of_marks} distinct secants, "
              f"all 25 four-lines verified; maximum normalized residual {float(error):.5f}.")
