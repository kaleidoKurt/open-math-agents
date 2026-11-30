"""Finite checks of group compression, ordered shifts and the two cubic seeds."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import lcm


def group_rectangles():
    group = list(permutations(range(3)))
    def mul(p, q):
        return tuple(p[q[i]] for i in range(3))
    def inv(p):
        return tuple(p.index(i) for i in range(3))
    completions = defaultdict(set)
    checked = 0
    for a, ap in permutations(group, 2):
        for b, bp in permutations(group, 2):
            u, v, w, z = mul(a,b), mul(a,bp), mul(ap,b), mul(ap,bp)
            assert z == mul(mul(w,inv(u)),v)
            completions[u,v,w].add(z)
            checked += 1
    assert all(len(values) == 1 for values in completions.values())
    print(f"{checked} rectangles in the noncommutative group S3; {len(completions)} three-corner patterns, each with a unique completion.")

    checked_splits = 0
    for size in range(1, len(group)):
        for first in combinations(group, size):
            occurrences = set()
            for j in first:
                for k in set(group).difference(first):
                    quotient = mul(inv(j), k)
                    for a in group:
                        s, t = mul(a,j), mul(a,k)
                        assert mul(inv(s),t) == quotient
                        assert mul(s,quotient) == t
                        for column, symbol in ((j,s), (k,t)):
                            key = (quotient,a,column,symbol)
                            assert key not in occurrences
                            occurrences.add(key)
            checked_splits += 1
    print(f"Verified that each equation occurs at most once per quotient in all {checked_splits} nontrivial column splits.")


def shifts():
    side, tiles = 3, 2
    indices = [2*side*u+i for u,i in product(range(tiles), range(side))]
    counts = Counter()
    trials = 0
    for state in product(range(side), repeat=tiles**2):
        blocks = {}
        seen_pairs = set()
        for i,j in product(indices, repeat=2):
            shift = state[(i//(2*side))*tiles + j//(2*side)]
            b, d = i+j+shift, i-2*j-shift
            assert b+d == 2*i-j
            marks = (('A',i), ('C',j), ('B',b), ('D',d))
            for pair in combinations(marks, 2):
                assert pair not in seen_pairs
                seen_pairs.add(pair)
            counts.update(permutations(marks, 3))
            blocks[i,j] = (b,d)
        for i in indices:
            for j,k in zip(indices, indices[1:]):
                assert blocks[i,j][0] < blocks[i,k][0] and blocks[i,j][1] > blocks[i,k][1]
                assert blocks[j,i][0] < blocks[k,i][0] and blocks[j,i][1] < blocks[k,i][1]
        trials += 1
    assert len(counts) == 24*len(indices)**2*side
    assert set(counts.values()) == {trials//side}
    print(f"All {trials} shifted tables checked; each of {len(counts)} eligible ordered triples occurs in exactly {trials//side}.")


def finite_seeds():
    first = {(i,j): i+j for i,j in product(range(10), repeat=2)}
    second = {(2*i,9-j): i+j for i,j in product(range(10), repeat=2)}
    assert {j for i,j in first} == {j for i,j in second} == set(range(10))
    assert all(i-2*j == 2*k-18 for (i,j),k in second.items())
    assert first[2,1] == 3 and second[2,1] == 9
    coefficients = (1,2,3,-1,-2,-3)
    total = 0
    for p,q,r,s in product(coefficients, repeat=4):
        stride = lcm(abs(p),abs(r))
        def seed(u, v):
            row_stride = v*stride//u
            result = {(i*row_stride,j*stride): i+j for i,j in product(range(10), repeat=2)}
            assert all(u*i+v*j == v*stride*k for (i,j),k in result.items())
            assert len({i for i,j in result}) == 10
            return result
        one, two = seed(p,q), seed(r,s)
        assert {j for i,j in one} == {j for i,j in two}
        assert one[0,stride] == two[0,stride] == 1
        total += 1
    print(f"Verified the 19-by-10 tile obstruction and shared interior symbols for {total} signed coefficient choices.")


if __name__ == "__main__":
    group_rectangles()
    shifts()
    finite_seeds()
