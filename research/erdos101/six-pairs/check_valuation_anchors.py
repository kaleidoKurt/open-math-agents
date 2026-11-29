"""Exact finite checks for simultaneous nonarchimedean anchor charts."""

from itertools import combinations, permutations, product
from math import prod


LABELS = (1, 2, 3, 4)
TRIPLES = tuple(combinations(LABELS, 3))


def middle(order, triple):
    return sorted(triple, key=order.index)[1]


def covers_all_roles(orders):
    return all({middle(order, triple) for order in orders} == set(triple) for triple in TRIPLES)


def check_orders():
    orders = [order for order in permutations(LABELS) if order[0] < order[-1]]
    assert len(orders) == 12
    disjoint = [o for o in orders if all(middle(o, t) != middle(LABELS, t) for t in TRIPLES)]
    assert set(disjoint) == {(2, 1, 4, 3), (2, 4, 1, 3)}
    assert not any(covers_all_roles(c) for c in combinations(orders, 3))
    obstructions = [c for c in combinations(orders, 4) if covers_all_roles(c)]
    assert len(obstructions) == 24
    witness = ((1, 2, 3, 4), (1, 3, 2, 4), (2, 1, 4, 3), (2, 4, 1, 3))
    assert witness in obstructions
    print("12 orders up to reversal; 0 three-order and 24 four-order covers.")
    return witness


def check_star():
    # A complete pattern with a unique excluded exterior per triple would
    # make a threshold graph on the four branches with all degrees one.
    tested = 0
    for masses in product(range(1, 5), repeat=4):
        for extra in range(3):
            for threshold in range(1, 13):
                veto_counts = [sum(masses[i] + masses[j] + extra < threshold
                                   for i in range(4) if i != j) for j in range(4)]
                assert veto_counts != [1, 1, 1, 1]
                tested += 1
    print(f"{tested:,} weighted star/threshold cases checked.")


def valuation(number, prime):
    assert number
    exponent = 0
    while number % prime == 0:
        number //= prime
        exponent += 1
    return exponent


def check_three_places():
    marks = tuple(range(1, 25))
    triples = tuple(combinations(marks, 3))
    target = 2  # epsilon times the number of marks
    all_vetoes = []
    excluded_pairs = set()
    for prime in (2, 3, 5):
        depth = 1 + max(valuation(a - b, prime) for a, b in combinations(marks, 2))
        # An anchor s is perturbed to s + prime**depth. Distinct marks keep
        # their old distance to s, and the diagonal acquires this depth.
        v = {(a, b): depth if a == b else valuation(a - b, prime)
             for a in marks for b in marks}
        for center in marks:
            for level in range(depth + 1):
                ball = {p for p in marks if v[center, p] >= level}
                for side in (ball, set(marks) - ball):
                    if len(side) < 2 * target:
                        excluded_pairs.update(combinations(sorted(side), 2))
        vetoes = {}
        for t in triples:
            forbidden = set()
            for d in t:
                p, q = (i for i in t if i != d)
                neutral = sum(v[p, d] - v[q, d] == v[p, s] - v[q, s] for s in marks)
                if neutral < target:
                    forbidden.add(d)
            vetoes[t] = forbidden
        all_vetoes.append(vetoes)

    kept = 0
    for quartet in combinations(marks, 4):
        if any(pair in excluded_pairs for pair in combinations(quartet, 2)):
            continue
        kept += 1
        assert any(set(t) - set.union(*(v[t] for v in all_vetoes))
                   for t in combinations(quartet, 3))
    assert kept
    print(f"{kept:,} unpruned rational quartets checked at 2, 3 and 5.")


def check_rational_charts(orders):
    primes = (2, 3, 5, 7)
    # At each place, some extra marks precede the quartet and some follow
    # it. Each coordinate has a distinct valuation at that prime.
    outside = (5, 6, 7, 8, 9, 10)
    rankings = [outside[:3] + order + outside[3:] for order in orders]
    ids = LABELS + outside
    x = {i: prod(prime ** ranking.index(i) for prime, ranking in zip(primes, rankings)) for i in ids}
    assert len(set(x.values())) == len(ids)
    for prime, ranking in zip(primes, rankings):
        assert [valuation(x[i], prime) for i in ranking] == list(range(len(ids)))

    middle_flags = 0
    for prime, order in zip(primes, orders):
        for triple in TRIPLES:
            d = middle(order, triple)
            p, q = (i for i in triple if i != d)
            successful = []
            for s in ids:
                a = x[s] + prime ** (len(ids) + 1)
                assert a not in x.values()
                before = valuation(x[p] - x[d], prime) - valuation(x[q] - x[d], prime)
                after = before + valuation(x[q] - a, prime) - valuation(x[p] - a, prime)
                numerator = (x[p] - x[d]) * (x[q] - a)
                denominator = (x[q] - x[d]) * (x[p] - a)
                assert after == valuation(numerator, prime) - valuation(denominator, prime)
                if after == 0:
                    successful.append(s)
            assert successful == [d]
            middle_flags += 1
    assert all(any(middle(o, t) == d for o in orders) for t in TRIPLES for d in t)
    print(f"{middle_flags} middle-role conditions checked at four rational primes; "
          "only the exterior site's anchor succeeds in each.")


if __name__ == "__main__":
    witness_orders = check_orders()
    check_star()
    check_three_places()
    check_rational_charts(witness_orders)
