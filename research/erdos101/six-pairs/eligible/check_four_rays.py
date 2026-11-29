"""Enumerate the four-ray construction with exact integer incidence tests."""
from collections import Counter
from itertools import combinations, product


def run(m):
    parameters = {
        (6*m + 1 - sum(i*s for i, s in enumerate(indices)), 1 + sum(indices))
        for indices in product(range(m), repeat=4)
    }
    fibers = [
        Counter(a + j*b for a, b in parameters)
        for j in range(4)
    ]
    marks = [(j, t) for j, levels in enumerate(fibers) for t in levels]
    n = len(marks)
    assert all(t > 0 for _, t in marks)
    assert len(parameters) >= m*m and n <= 20*m
    assert min(len(fiber) for fiber in fibers) >= m
    degree = min(min(fiber.values()) for fiber in fibers)
    assert degree >= m and 400*len(parameters) >= n*n
    assert all(sum(t == a+j*b for j, t in marks) == 4 for a, b in parameters)

    # Two marks on different rays determine any origin-circle meeting both.
    # Count all incidences, including circles outside the selected family.
    possible = set()
    for (i, t), (j, u) in combinations(marks, 2):
        if i == j:
            continue
        # b = (u-t)/(j-i) and a = t-i*b, using a common denominator.
        den = j-i
        possible.add((t*den-i*(u-t), u-t, den))
    cap = max(sum(t*den == a+j*b for j, t in marks) for a,b,den in possible)
    assert cap == 4
    print(f"m={m} points={n} parameters={len(parameters)} min_degree={degree} max_circle={cap}")


if __name__ == "__main__":
    for size in (1, 2, 4, 7, 12):
        run(size)
