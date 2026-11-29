"""Finite checks for incidence-group-extraction and abelian-incidence-threshold."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, perm
from random import Random


def check_linearity(blocks):
    used = set()
    for block in blocks:
        for (i, a), (j, b) in combinations(enumerate(block), 2):
            pair = (i, a, j, b)
            assert pair not in used
            used.add(pair)


def vertex_link(blocks, word):
    graph = defaultdict(set)
    for block in blocks:
        for (i, sign_i), (j, sign_j) in zip(word, word[1:] + word[:1]):
            a, b = (i, block[i], -sign_i), (j, block[j], sign_j)
            assert a != b and b not in graph[a]
            graph[a].add(b)
            graph[b].add(a)
    return graph


def girth(graph):
    best = float("inf")
    for v in graph:
        dist, parent = {v: 0}, {v: None}
        queue = deque([v])
        while queue:
            x = queue.popleft()
            for y in graph[x]:
                if y not in dist:
                    dist[y], parent[y] = dist[x] + 1, x
                    queue.append(y)
                elif y != parent[x] and x != parent[y]:
                    best = min(best, 1 + dist[x] + dist[y])
    return best


def four_cycles(blocks):
    for i, j in ((0, 1), (1, 2), (2, 0)):
        cell = {(b[i], b[j]): index for index, b in enumerate(blocks)}
        assert len(cell) == len(blocks)
        neighbors = defaultdict(set)
        for row, col in cell:
            neighbors[row].add(col)
        for a, b in combinations(neighbors, 2):
            for x, y in combinations(neighbors[a] & neighbors[b], 2):
                yield (cell[a, x], cell[a, y], cell[b, x], cell[b, y])


def check_links(blocks, rng):
    square = [(0, 1), (1, 1), (3, -1), (2, -1)]
    triangle = [(0, 1), (1, 1), (2, -1)]
    assert girth(vertex_link(blocks, square)) >= 4
    sample = [b for b in blocks if rng.randrange(4) == 0]
    cycles = list(four_cycles(sample))
    conflicts = {tuple(sorted(c)) for c in cycles}
    assert all(len(set(c)) == 4 for c in conflicts)
    pair_degrees = Counter(p for c in conflicts for p in combinations(c, 2))
    triple_degrees = Counter(p for c in conflicts for p in combinations(c, 3))
    pool_bound = max(len({b[i] for b in blocks}) for i in range(3))
    assert max(pair_degrees.values(), default=0) <= 3 * pool_bound
    assert max(triple_degrees.values(), default=0) <= 3
    removed = {min(c) for c in cycles}
    good = [b for i, b in enumerate(sample) if i not in removed]
    assert len(good) >= len(sample) - len(cycles)
    assert not list(four_cycles(good))
    assert girth(vertex_link(good, triangle)) >= 6
    return len(sample), len(cycles), len(good)


def cyclic_matches(blocks, q, rng):
    modulus = 4 * q
    x = rng.sample(range(modulus), q)
    y = rng.sample(range(modulus), q)
    cells = defaultdict(list)
    for index, (i, j, s, _) in enumerate(blocks):
        cells[s, (x[i] + y[j]) % modulus].append(index)
    graph = defaultdict(list)
    for (s, b), hits in cells.items():
        if len(hits) >= 2:
            graph[s].append(b)
    symbol_for = {}

    def augment(s, seen):
        for b in graph[s]:
            if b in seen:
                continue
            seen.add(b)
            if b not in symbol_for or augment(symbol_for[b], seen):
                symbol_for[b] = s
                return True
        return False

    for s in graph:
        augment(s, set())
    labels = {s: b for b, s in symbol_for.items()}
    assert len(labels) == len(symbol_for)
    retained = {index for s, b in labels.items() for index in cells[s, b]}
    for index in retained:
        i, j, s, _ = blocks[index]
        assert (x[i] + y[j]) % modulus == labels[s]
    assert len(retained) >= 2 * len(labels)
    return len(retained), len(labels)


def joint_probabilities():
    # In one column of the symbol-label graph we sample a single full matching.
    n, d = 8, 2
    col_counts = Counter()
    for y in permutations(range(n)):
        a = int(y[0] == 0) + int(y[1] == 1)
        separate = int(y[2] == 2) + int(y[3] == 3)
        crossed = int(y[0] == 1) + int(y[1] == 0)
        for t in (1, 2):
            col_counts[t, "marginal"] += a >= t
            col_counts[t, "separate"] += a >= t and separate >= t
            col_counts[t, "crossed"] += a >= t and crossed >= t
    # In one row of that graph two different sums compete for each physical cell.
    row_counts = Counter()
    for x in permutations(range(n), d):
        for y in permutations(range(n), d):
            res = [(a + b) % n for a, b in zip(x, y)]
            for t in (1, 2):
                row_counts[t] += res.count(0) >= t and res.count(1) >= t
    for t in (1, 2):
        mu = Fraction(comb(d, t), perm(n, t))
        k = Fraction(perm(n, t)**2, perm(n, 2*t))
        marginal = Fraction(col_counts[t, "marginal"], perm(n, n))
        assert Fraction(3, 4) * mu <= marginal <= mu
        for kind in ("separate", "crossed"):
            assert Fraction(col_counts[t, kind], perm(n, n)) <= k * mu**2
        assert Fraction(row_counts[t], perm(n, d)**2) <= k * mu**2
    return perm(n, n), perm(n, d)**2


def random_linear_system(q, rng):
    pools = [set() for _ in range(6)]
    retained = []
    for _ in range(q*q*20):
        block = tuple(rng.randrange(q) for _ in range(4))
        pairs = tuple(combinations(block, 2))
        if any(pair in pool for pool, pair in zip(pools, pairs)):
            continue
        retained.append(block)
        for pool, pair in zip(pools, pairs):
            pool.add(pair)
    return retained


def nonabelian_table():
    perms = list(permutations(range(3)))

    def mul(p, q):
        return tuple(p[i] for i in q)

    blocks = [(p, q, mul(p, q), (p, q)) for p in perms for q in perms]
    check_linearity(blocks)
    assert any(mul(p, q) != mul(q, p) for p in perms for q in perms)
    assert all(mul(p, q) == s for p, q, s, _ in blocks)
    # The within-role injective abelian case is ruled out by full_table_commutes.
    return len(blocks)


def circle_frames():
    # Reflection in a chord direction on a regular polygon is x -> 2a+180-x.
    n = 360
    directions = (0, 20, 60, 40)
    endpoints = []
    for start in range(n):
        x = start
        orbit = []
        for angle in directions:
            orbit.append(x)
            x = (2*angle + 180 - x) % n
        assert x == start
        if len(set(orbit)) == 4:
            endpoints.append(tuple(orbit))
    # The excluded vertex of a test orbit is the only intersection of its
    # specified two chords, which have different directions.
    retained = set()
    disjoint = []
    for orbit in endpoints:
        if retained.isdisjoint(orbit):
            disjoint.append(orbit)
            retained.update(orbit)
    assert len(disjoint) >= 10
    return len(disjoint)


def main():
    q = 19
    rng = Random(101)
    affine = [(i, j, (i+j) % q, (i+2*j) % q) for i in range(q) for j in range(q)]
    assert len(affine) == q*q and all((i+j) % q == s for i, j, s, _ in affine)
    for name, blocks in (("affine", affine), ("greedy", random_linear_system(q, rng))):
        check_linearity(blocks)
        sample, cycles, good = check_links(blocks, rng)
        hits, matched = max(cyclic_matches(blocks, q, rng) for _ in range(24))
        assert matched >= 4 and good > 0
        print(f"{name}: {len(blocks)} original blocks; {cycles} four-cycles in "
              f"{sample} sampled blocks; {good} pass the triangle-link test; "
              f"{hits} original blocks with {matched} distinct heavy cyclic labels")
    full, partial = joint_probabilities()
    print(f"Exact probability checks over {full} full and {partial} paired partial permutations")
    print(f"Noncommutative S3 control: {nonabelian_table()} original blocks")
    print(f"Four chord involutions: 360 exact fixed starts; {circle_frames()} disjoint test cycles")


if __name__ == "__main__":
    main()
