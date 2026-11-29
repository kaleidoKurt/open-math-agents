"""Compare paths in finite trees to the valuation formulas on every small quartet."""

from collections import Counter
from itertools import combinations
from math import log2


def node_path(parent, start):
    result = [start]
    while result[-1] in parent:
        result.append(parent[result[-1]])
    return result


def audit(label, clusters, heights, observations=None):
    # clusters[level][leaf] identifies its partition cell, coarse to fine.
    n = len(clusters[0])
    parent = {}
    for point in range(n):
        prev = ("root",)
        for level, partition in enumerate(clusters):
            node = (level, partition[point])
            assert parent.setdefault(node, prev) == prev
            prev = node
        parent[("leaf", point)] = prev
    paths = [node_path(parent, ("leaf", p)) for p in range(n)]
    leaf_pairs = list(combinations(range(n), 2))
    height = {}
    path_nodes = {}
    for p, q in leaf_pairs:
        common = next(node for node in paths[p] if node in paths[q])
        assert common != ("root",)
        height[p, q] = height[q, p] = heights[common[0]]
        path = set(paths[p][:paths[p].index(common) + 1] + paths[q][:paths[q].index(common)])
        path_nodes[p, q] = path_nodes[q, p] = path
        if observations:
            true = -log2(abs(observations[p] - observations[q]))
            assert abs(height[p, q] - true) <= 5

    cases = Counter()
    for marks in combinations(range(n), 4):
        medians = set()
        for p, q, d in combinations(marks, 3):
            median, = path_nodes[p, q] & path_nodes[p, d] & path_nodes[q, d]
            medians.add(median)
        assert len(medians) in (1, 2)
        p, q, r, u = marks
        sums = [height[p, q] + height[r, u], height[p, r] + height[q, u],
                height[p, u] + height[q, r]]
        span = max(sums) - min(sums)
        if observations:
            raw = [-log2(abs((observations[i] - observations[j]) * (observations[k] - observations[l])))
                   for i, j, k, l in ((p, q, r, u), (p, r, q, u), (p, u, q, r))]
            assert abs(span - (max(raw) - min(raw))) <= 20
        for s, t in leaf_pairs:
            if s in marks or t in marks:
                continue
            f = {p: height[p, s] - height[p, t] for p in marks}
            b = {(p, q): height[p, q] + height[s, t] - height[p, t] - height[q, t]
                 for p, q in combinations(marks, 2)}
            on_path = medians <= path_nodes[s, t]
            assert on_path == all(v == min(f[p], f[q]) for (p, q), v in b.items())
            cases[len(medians), on_path] += 1
            if not on_path:
                continue
            _, a, middle, _ = sorted(f.values())
            assert middle - a == span
            correction = {p: min(v - a, 0) for p, v in f.items()}
            for (p, q), v in b.items():
                assert v - correction[p] - correction[q] in {a, middle}
    assert cases[2, True] and cases[2, False]
    print(label, sorted(cases.items()))
    return cases


if __name__ == "__main__":
    digits = list(range(14))
    three_adic = [[x % (3 ** level) for x in digits] for level in range(4)]
    prime_cases = audit("3-adic", three_adic, list(range(4)))
    positions = [complex(x, (x*x + 3*x) % 11) for x in digits]
    scales = list(range(5, -1, -1))
    squares = [[(int((z.real + 5) // 2**k), int((z.imag + 9) // 2**k)) for z in positions]
               for k in scales]
    grid_cases = audit("translated square grid", squares, [-k for k in scales], positions)
    assert sum(c[1, True] for c in (prime_cases, grid_cases)) > 0
