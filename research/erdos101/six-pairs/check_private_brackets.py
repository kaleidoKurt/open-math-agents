"""Exact private-prime witnesses for a rational four-by-...-by-four grid."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod


def first_primes_above(lower, count):
    primes = []
    candidate = lower + 1
    while len(primes) < count:
        if all(candidate % divisor for divisor in range(2, isqrt(candidate) + 1)):
            primes.append(candidate)
        candidate += 1
    return primes


def grid(k):
    families = tuple(tuple(4*i + a for a in range(4)) for i in range(k))
    carriers = []
    brackets = set()
    for axis in range(k):
        for fixed in product(*(family for j, family in enumerate(families) if j != axis)):
            vertices = tuple(tuple(sorted((*fixed, a))) for a in families[axis])
            carriers.append(vertices)
            for p, d in combinations(vertices, 2):
                indices = tuple(sorted(set(p) | set(d)))
                assert len(indices) == k+1 and indices not in brackets
                brackets.add(indices)
    return carriers, sorted(brackets)


def sum_code(indices):
    return sum(1 << i for i in indices)


def local_residue(k, indices, prime):
    """Make the sum of the k+1 shifted parameters exactly prime modulo prime²."""
    modulus = prime**2
    shift = ((prime - sum_code(indices)) * pow(k+1, -1, modulus)) % modulus
    parameters = [shift + (1 << i) for i in indices]
    vandermonde = prod(b-a for a, b in combinations(parameters, 2))
    assert vandermonde % prime
    determinant = (vandermonde * sum(parameters)) % modulus
    assert determinant % prime == 0 and determinant != 0
    return shift


def certificate(k):
    carriers, brackets = grid(k)
    upper = (1 << (4*k)) - 1
    primes = first_primes_above(upper, len(brackets))
    assigned = dict(zip(brackets, primes))
    residues = {indices: local_residue(k, indices, p) for indices, p in assigned.items()}
    assert len(set(map(sum_code, brackets))) == len(brackets)
    # Every other bracket sum at this shift differs, modulo the target
    # prime, by a nonzero difference of two integers between zero and upper.
    assert all(0 < sum_code(indices) <= upper < p for indices, p in assigned.items())
    assert len(carriers) == k*4**(k-1) and len(brackets) == 6*len(carriers)
    return carriers, assigned, residues


def order_at(number, prime):
    assert number
    count = 0
    while number % prime == 0:
        number //= prime
        count += 1
    return count


def extremal_forest(k):
    """Endpoint pairs of a forest using as many different carriers as possible."""
    if k > 4:
        previous = extremal_forest(k-1)
        edges = [(x + (a,), y + (a,)) for a in range(4) for x, y in previous]
        for a in range(3):
            fixed = (a,) + (0,)*(k-2)
            edges.append((fixed + (a,), fixed + (a+1,)))
        return edges

    words = set(product(range(4), repeat=k))
    roots = {word for word in words if sum(word) % 4 >= k}
    if k == 4:
        roots = {(0,)*k}
    reached = set(roots)
    frontier = deque(roots)
    edges = []
    while frontier:
        target = frontier.popleft()
        target_sum = sum(target) % 4
        for axis in range(k):
            if axis == target_sum:
                continue
            digit = (target[axis] + axis - target_sum) % 4
            owner = target[:axis] + (digit,) + target[axis+1:]
            if owner not in reached:
                reached.add(owner)
                frontier.append(owner)
                edges.append((owner, target))
    assert reached == words
    return edges


def check_extremal_forest(k):
    edges = extremal_forest(k)
    components = {word: word for word in product(range(4), repeat=k)}

    def root(word):
        while components[word] != word:
            word = components[word]
        return word

    carriers = set()
    for x, y in edges:
        axis, = (i for i in range(k) if x[i] != y[i])
        carrier = (axis, x[:axis] + x[axis+1:])
        assert carrier not in carriers
        carriers.add(carrier)
        rx, ry = root(x), root(y)
        assert rx != ry
        components[rx] = ry
    assert len(edges) == min(k*4**(k-1), 4**k-1)
    return len(edges)


def check_list_construction(k, copies):
    """Check ownership and paths for k <= 4*copies, with packed base-four words."""
    n = 4**k
    digit_sums = bytearray(n)
    for word in range(n):
        digit_sums[word] = (digit_sums[word//4] + word % 4) % 4

    def move(word, axis, target_sum):
        place = 4**axis
        digit = (word//place) % 4
        new_digit = (digit + target_sum - digit_sums[word]) % 4
        return word + (new_digit-digit)*place

    if k < 4*copies:
        def successor(word, slot):
            start = digit_sums[word]
            axis = start + 4*slot
            if axis >= k:
                return None
            if start == 3:
                return move(word, axis, 0), 0
            return move(word, axis, 3), k//4

        edges = 0
        for word in range(n):
            for slot in range(copies):
                target = successor(word, slot)
                if target is not None:
                    edges += 1
                    after = successor(*target)
                    assert after is None or successor(*after) is None
        assert edges == k*4**(k-1)
        return edges

    assert k == 4*copies
    root = 0
    reached = bytearray(copies*n)
    reached[root] = 1
    frontier = deque([root])
    while frontier:
        target = frontier.popleft()//copies
        for axis in range(k):
            owner_sum = axis % 4
            if owner_sum == digit_sums[target]:
                continue
            owner = move(target, axis, owner_sum)
            predecessor = copies*owner + axis//4
            if not reached[predecessor]:
                reached[predecessor] = 1
                frontier.append(predecessor)
    assert all(reached)
    return len(reached)-1


def rational_probe():
    carriers, primes, residues = certificate(2)
    shift, modulus = 0, 1
    for indices, prime in primes.items():
        square = prime**2
        shift += modulus * ((residues[indices] - shift) * pow(modulus, -1, square) % square)
        modulus *= square
    parameters = [shift + (1 << i) for i in range(8)]

    # Intersection of dual rows (1,a,a³) and (1,b,b³) in the last-coordinate chart.
    labels = list(product(range(4), range(4, 8)))
    points = {}
    for label in labels:
        a, b = (parameters[i] for i in label)
        points[label] = (a*b*(a+b), -(a*a+a*b+b*b))
    assert len(set(points.values())) == len(points)

    def through(p, q):
        (x, y), (u, v) = points[p], points[q]
        coefficients = (y-v, u-x, x*v-y*u)
        scale = gcd(*coefficients)
        if next(c for c in coefficients if c) < 0:
            scale = -scale
        return tuple(c//scale for c in coefficients)

    counts = Counter(through(p, q) for p, q in combinations(points, 2))
    expected = {through(c[0], c[1]) for c in carriers}
    assert {key for key, m in counts.items() if m >= 3} == expected
    assert Counter(counts.values()) == {1: 72, 6: 8}

    x = {label: b for label, (a, b) in points.items()}
    denominator = {label: 1+2*a+3*b for label, (a, b) in points.items()}
    changed = {label: Fraction(x[label], h) for label, h in denominator.items()}
    assert len(set(x.values())) == len(set(changed.values())) == len(points)

    flags = 0
    for carrier in carriers:
        digit = lambda p: (p[0], p[1]-4)
        low, middle, high = map(digit, carrier[:3])
        assert tuple(a+c for a, c in zip(low, high)) == tuple(2*b for b in middle)
        for p, q, d in permutations(carrier, 3):
            flags += 1
            gain = Fraction(x[p]-x[d], x[q]-x[d])
            changed_gain = (changed[p]-changed[d])/(changed[q]-changed[d])
            assert changed_gain == gain * Fraction(denominator[q], denominator[p])
            pos = tuple(sorted(set(p) | set(d)))
            neg = tuple(sorted(set(q) | set(d)))
            for indices, prime in primes.items():
                val = order_at(gain.numerator, prime) - order_at(gain.denominator, prime)
                assert val == int(indices == pos) - int(indices == neg)
    assert flags == 192
    print(f"16 rational marks, 8 four-lines, 72 ordinary lines, {flags} signed flags; "
          f"all {len(primes)} prime coordinates and a second projective chart verified.")


if __name__ == "__main__":
    rational_probe()
    carriers, primes, _ = certificate(5)
    print(f"Dimension 5: {4**5:,} marks, {len(carriers):,} carriers, "
          f"{len(primes):,} private determinant residues; forest bound {4**5-1:,}.")
    sizes = [check_extremal_forest(k) for k in range(2, 6)]
    print(f"Extremal forests in dimensions 2 through 5 have {sizes} different carriers.")
    list_sizes = [check_list_construction(k, 2) for k in (5, 8)]
    print(f"Two copies per mark attain {list_sizes} carriers in dimensions 5 and 8.")
