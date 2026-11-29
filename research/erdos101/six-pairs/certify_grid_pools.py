"""Check the sharp disjoint-pool construction and a square-grid comparison."""

from collections import Counter, defaultdict
from itertools import combinations, count, product
from math import gcd


def line(p, q):
    a, b = p[1] - q[1], q[0] - p[0]
    c = p[0] * q[1] - q[0] * p[1]
    divisor = gcd(gcd(a, b), c)
    if a < 0 or (a == 0 and b < 0):
        divisor = -divisor
    return a // divisor, b // divisor, c // divisor


def supports(points):
    result = defaultdict(set)
    for p, q in combinations(points, 2):
        result[line(p, q)].update((p, q))
    return result


def lies_on(p, key):
    a, b, c = key
    return a * p[0] + b * p[1] + c == 0


BASE = frozenset((i, 0) for i in range(4))
GRID = {(i, j-i) for i, j in product(range(4), repeat=2)}
FIVE_LINES = BASE | {(i+j+1, (i+1)*(j+1)) for i, j in combinations(range(4), 2)}


def add_copy(points, seed, start):
    old_lines = list(supports(points))
    for t in count(start):
        block = {(x + t*y, t*t*y) for x, y in seed}
        extra = block - BASE
        if points & extra:
            continue
        if any(lies_on(p, key) for p in extra for key in old_lines):
            continue
        if any(lies_on(p, key) for key in supports(extra) for p in points - BASE):
            continue
        return t, block


def add_isolated(points, amount):
    isolated = set()
    candidates = count(1)
    while len(isolated) < amount:
        x = next(candidates)
        p = (x, x*x)
        current = points | isolated
        if p not in current and all(not lies_on(p, key) for key in supports(current)):
            isolated.add(p)
    return isolated


def check(blocks, witnesses_per_pair, isolated=frozenset()):
    points = set().union(*blocks)
    points.update(isolated)
    k = len(blocks)
    n = len(points)
    expected = k*witnesses_per_pair
    assert n == 6*expected + 4 + len(isolated)
    all_lines = supports(points)
    assert max(map(len, all_lines.values())) == 4
    assert all(any(S <= block for block in blocks) for S in all_lines.values() if len(S) >= 3)
    four = [S for S in all_lines.values() if len(S) == 4]
    per_block = {1: 4, 2: 9}[witnesses_per_pair]
    assert len(four) == per_block*k + 1
    neighbors = {p: set() for p in points}
    for S in four:
        for p in S:
            neighbors[p].update(S - {p})
    pools = [(neighbors[p] & neighbors[q]) - BASE for p, q in combinations(BASE, 2)]
    assert all(len(W) == expected for W in pools)
    assert all(A.isdisjoint(B) for A, B in combinations(pools, 2))
    assert set.union(*pools) == points - BASE - isolated
    assert all(len(neighbors[z] & BASE) == 2 for z in points - BASE - isolated)
    assert all(not neighbors[z] for z in isolated)
    assert all(len(neighbors[z]) <= 9 for z in points - BASE)
    minima = Counter(min(len((neighbors[p] & neighbors[q]) - S) for p, q in combinations(S, 2)) for S in four)
    print(f"copies={k} marks={n} four-lines={len(four)} base-pool={expected} minimum-histogram={dict(sorted(minima.items()))}")


def check_family(seed, witnesses_per_pair):
    points = set(BASE)
    blocks = []
    start = 1
    for k in range(1, 9):
        t, block = add_copy(points, seed, start)
        start = t + 1
        blocks.append(block)
        points.update(block)
        if k in (1, 2, 4, 8):
            check(blocks, witnesses_per_pair)
    if witnesses_per_pair == 1:
        for r in range(1, 6):
            check(blocks, witnesses_per_pair, add_isolated(points, r))


if __name__ == "__main__":
    check_family(FIVE_LINES, 1)
    check_family(GRID, 2)
