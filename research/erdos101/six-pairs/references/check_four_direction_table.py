"""Exact finite index certificate for the real five-by-five cubic obstruction."""
from itertools import combinations, product


def block(i, j):
    return frozenset((("A", i), ("B", j), ("C", i+j), ("D", i+4-j)))


def reflect(site):
    tag, k = site
    if tag == "B":
        return ("B", 4-k)
    return ({"A": "A", "C": "D", "D": "C"}[tag], k)


def verified_grids(blocks):
    triples = list(combinations(range(5), 3))
    result = []
    for I, J in product(triples, repeat=2):
        if len({j-i for i, j in zip(I, J)}) != 1:
            continue
        rows = [(I[z], J[(z+1) % 3]) for z in range(3)]
        cols = [(I[z], J[(z-1) % 3]) for z in range(3)]
        assert len(set(rows+cols)) == 6
        cells = [blocks[r] & blocks[c] for r, c in product(rows, cols)]
        assert all(len(cell) == 1 for cell in cells)
        sites = frozenset.union(*cells)
        expected = {("A", i) for i in I} | {("B", j) for j in J}
        expected |= {("C", I[u]+J[v]) for u, v in combinations(range(3), 2)}
        assert sites == expected and len(sites) == 9
        result.append((I, J, sites))
    return result


def close(known, grids):
    known = set(known)
    trace = []
    while True:
        for I, J, sites in grids:
            missing = sites-known
            if len(missing) == 1:
                assert len(sites & known) == 8
                new = next(iter(missing))
                trace.append((new, I, J))
                known.add(new)
                break
        else:
            return known, trace


def main():
    blocks = {(i, j): block(i, j) for i, j in product(range(5), repeat=2)}
    assert len(blocks) == len(set(blocks.values())) == 25
    assert all(len(u) == 4 for u in blocks.values())
    assert all(len(u | v) >= 5 for u, v in combinations(blocks.values(), 2))
    grids = verified_grids(blocks)
    assert len(grids) == 20
    anchors = {("A", i) for i in range(4)} | {("B", i) for i in range(3)} | {("C", 1), ("C", 2)}
    expected = {("A", i) for i in range(5)} | {("B", i) for i in range(5)} | {("C", i) for i in range(1, 8)}
    assert len(anchors) == 9
    known, trace = close(anchors, grids)
    assert known == expected
    active = [{("A", i), ("B", j), ("C", i+j)} for i, j in blocks if 1 <= i+j <= 7]
    assert len(active) == 23 and all(v <= known for v in active)
    one = max(sum(x in v for v in active) for x in known)
    four = max(sum(not v.isdisjoint(s) for v in active) for s in combinations(known, 4))
    assert one == 5 and four == 19 and len(active) > 4*one+2
    for i, j in blocks:
        assert {reflect(z) for z in blocks[i, j]} == blocks[i, 4-j]
    reflected, _ = close({reflect(z) for z in anchors},
                         [(I, J, {reflect(z) for z in sites}) for I, J, sites in grids])
    assert reflected == {reflect(z) for z in known}
    shared = known & reflected
    assert shared == {z for z in known if z[0] in ("A", "B")} and len(shared) == 10
    assert blocks[2, 2] <= known | reflected and len(blocks[2, 2]) == 4
    print("25 distinct carriers; 20 verified nine-point translated grids; 9 initial anchors")
    for (t, k), I, J in trace:
        print(f"{t}{k}  I={I}, J={J}")
    print("17 labels on each cubic; 10 labels in both closures")
    print(f"23 active carriers; one designated label hits at most {one}; any four hit at most {four}")
    print("Reflected indexing and the final four distinct labels at (2,2) verified")


if __name__ == "__main__":
    main()
