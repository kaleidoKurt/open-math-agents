"""Check every nonempty subsystem of the four-role example up to m = 4."""

from itertools import combinations, product


def check(m):
    labels = [
        (("A", i), ("B", j), ("C", i + j), ("D", i + 2 * j))
        for i, j in product(range(1, m + 1), repeat=2)
    ]
    universe = sorted({v for edge in labels for v in edge})
    assert len(universe) == 7 * m - 3
    index = {v: i for i, v in enumerate(universe)}
    edges = [tuple(index[v] for v in edge) for edge in labels]
    assert len({pair for edge in edges for pair in combinations(edge, 2)}) == 6 * len(edges)
    times = [edge[0][1] - edge[1][1] for edge in labels]
    supports = [sum(1 << v for v in edge) for edge in edges]
    minimum_checks = 0
    for subset in range(1, 1 << len(edges)):
        selected = [e for e in range(len(edges)) if subset >> e & 1]
        neighbors = [0] * len(universe)
        for e in selected:
            for v in edges[e]:
                neighbors[v] |= supports[e] ^ (1 << v)
        minimum = min(times[e] for e in selected)
        for e in selected:
            if times[e] == minimum:
                a, b, c, d = edges[e]
                assert neighbors[a] & neighbors[b] == (1 << c) | (1 << d)
                minimum_checks += 1
    return len(universe), len(edges), (1 << len(edges)) - 1, minimum_checks


if __name__ == "__main__":
    for size in range(1, 5):
        print(size, *check(size))
