"""Finite checks of the matching, prefix and entropy identities in the arc proof."""

from collections import Counter, defaultdict
from itertools import combinations
from math import comb, isclose, log


def probability(counts):
    total = sum(counts.values())
    return {key: count / total for key, count in counts.items()}


def divergence(actual, reference):
    return sum(p * log(p / reference[key]) for key, p in actual.items())


def first_split(left, right):
    return next(i for i, (x, y) in enumerate(zip(left, right)) if x != y)


def compatible(row):
    return all(first_split(a, aa) == first_split(c, cc)
               for (a, c), (aa, cc) in combinations(row, 2))


def child_law(leaves, prefix):
    level = len(prefix)
    return probability(Counter(x[level] for x in leaves if x[:level] == prefix))


def verify_chain(source, target, rows):
    size = sum(map(len, rows))
    assert len({pair for row in rows for pair in row}) == size
    depth = len(source[0])
    joint_cost = row_cost_a = row_cost_c = 0.0
    for level in range(depth):
        boxes = defaultdict(list)
        for index, row in enumerate(rows):
            forward, backward = {}, {}
            for a, c in row:
                s, t = a[:level], c[:level]
                assert forward.setdefault(s, t) == t
                assert backward.setdefault(t, s) == s
                boxes[s, t].append((a[level], c[level], index))
        for (s, t), records in boxes.items():
            p, q = child_law(source, s), child_law(target, t)
            product = {(i, j): u * v for i, u in p.items() for j, v in q.items()}
            native = probability(Counter((i, j) for i, j, _ in records))
            joint_cost += len(records) / size * divergence(native, product)
            for index in {b for _, _, b in records}:
                pairs = [(i, j) for i, j, b in records if b == index]
                marginal_a = probability(Counter(i for i, _ in pairs))
                marginal_c = probability(Counter(j for _, j in pairs))
                assert sorted(marginal_a.values()) == sorted(marginal_c.values())
                weight = len(pairs) / size
                row_cost_a += weight * divergence(marginal_a, p)
                row_cost_c += weight * divergence(marginal_c, q)
    exact_a = sum(len(row) / size * log(len(source) / len(row)) for row in rows)
    exact_c = sum(len(row) / size * log(len(target) / len(row)) for row in rows)
    assert isclose(joint_cost, log(len(source) * len(target) / size), abs_tol=1e-12)
    assert isclose(row_cost_a, exact_a, abs_tol=1e-12)
    assert isclose(row_cost_c, exact_c, abs_tol=1e-12)
    return size


def exercise(source, target):
    good, visited, used = [], 0, set()
    # Every increasing partial bijection is specified by its two ordered subsets.
    for k in range(min(len(source), len(target)), 0, -1):
        for left in combinations(source, k):
            for right in combinations(target, k):
                visited += 1
                row = tuple(zip(left, right))
                if not compatible(row):
                    continue
                for step in (1, 2, 3):
                    boxes = {(source.index(a) // step, target.index(c) // step)
                             for a, c in row}
                    assert len(boxes) <= (len(source) - 1) // step + (len(target) - 1) // step + 1
                # Disjoint rows give a test table with the same pair uniqueness
                # as physical point-line records.
                if len(good) < max(len(source), len(target)) and used.isdisjoint(row):
                    good.append(row)
                    used.update(row)
    assert visited == comb(len(source) + len(target), len(source)) - 1
    assert len(good) >= 4 and len({len(r) for r in good}) >= 2
    records = verify_chain(source, target, good)
    print(f"{visited:,} ordered matchings enumerated, {len(good)} disjoint rows, "
          f"{records} records, all three entropy identities passed")


if __name__ == "__main__":
    binary = [tuple(map(int, f"{i:03b}")) for i in range(8)]
    exercise(binary, binary)
    unequal = [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0),
               (0, 2, 0), (0, 2, 1), (1, 0, 0)]
    exercise(binary, unequal)
