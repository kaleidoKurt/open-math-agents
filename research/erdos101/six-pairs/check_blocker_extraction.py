"""Exhaustive partial-grid checks and an actual four-role rational rectangle."""

from collections import Counter, defaultdict
from itertools import combinations, product

from check_free_endpoints import canonical, cross


def comparable(p, q):
    return ((p[0] <= q[0] and p[1] <= q[1]) or
            (q[0] <= p[0] and q[1] <= p[1]))


def partial_arrays(s, t, proper):
    cells = list(product(range(s), range(t)))
    values = {}
    def extend(idx, ncolors):
        if idx == len(cells):
            yield dict(values)
            return
        p = cells[idx]
        values[p] = -1
        yield from extend(idx+1, ncolors)
        for color in range(ncolors+1):
            if proper and any(c == color and comparable(p, q)
                              for q, c in values.items() if q != p):
                continue
            values[p] = color
            yield from extend(idx+1, max(ncolors, color+1))
        del values[p]
    yield from extend(0, 0)


def matching_weight(weights):
    options = defaultdict(list)
    for (color, rank), w in weights.items():
        options[color].append((1 << rank, w))
    best = {0: 0}
    for choices in options.values():
        update = dict(best)
        for mask, score in best.items():
            for bit, weight in choices:
                if not mask & bit:
                    update[mask | bit] = max(update.get(mask | bit, 0), score+weight)
        best = update
    return max(best.values())


def verify_array(s, t, values):
    depth = {}
    for p, color in sorted(values.items()):
        depth[p] = 1+max((h for q,h in depth.items()
                          if values[q] == color and comparable(p, q)), default=0)
    full = {p: (color, depth[p]) for p, color in values.items()}
    height = s+t-1
    surplus = len(set(full.values()))-height
    assert surplus >= 0
    defects = Counter()
    for i, j in product(range(s-1), range(t-1)):
        if full[i+1,j] != full[i,j+1]:
            defects[i-j] += 1
    assert max(defects.values(), default=0) <= surplus
    weights = Counter((color, i+j) for (i,j), color in values.items() if color >= 0)
    bound = height + surplus*(height-2)
    assert len(weights) <= bound
    nused = sum(weights.values())
    # The physical colors in a linear incidence table are matchings.
    if all(len({p[0] for p, c in values.items() if c == color}) == count ==
           len({p[1] for p, c in values.items() if c == color})
           for color, count in Counter(c for c in values.values() if c >= 0).items()):
        assert matching_weight(weights)*min(s,t)*bound >= nused**2


def actual_rectangle():
    a = [(0, 6*i) for i in range(2)]
    b = [(2, 2*k) for k in range(4)]
    c = [(3, 3*j) for j in range(3)]
    d = {k: (6, 6*k) for k in range(-1, 3)}
    marks = a+b+c+list(d.values())
    traces = defaultdict(set)
    for p, q in combinations(marks, 2):
        line = canonical(cross((1,*p), (1,*q)))
        traces[line].update((p,q))
    occ = Counter(map(len, traces.values()))
    assert max(occ) == 4
    for i, j in product(range(2), range(3)):
        line = canonical(cross((1,*a[i]), (1,*c[j])))
        assert traces[line] == {a[i], b[i+j], c[j], d[j-i]}
    assert occ[4] == 8 and len(marks) == 13
    print(f"{len(marks)} integer plane marks, {occ[4]} actual four-lines; both integer label laws on every one of the six grid carriers.")


def main():
    for s,t,proper in ((2,3,False), (3,3,True)):
        count = 0
        for values in partial_arrays(s, t, proper):
            verify_array(s, t, values)
            count += 1
        print(f"Exhausted {count} partial {s}-by-{t} arrays (antichain colors required: {proper}).")
    actual_rectangle()


if __name__ == "__main__":
    main()
