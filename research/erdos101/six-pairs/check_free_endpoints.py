"""Exact finite checks for the all-lines sphere amplification."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt
from random import Random

from check_private_brackets import first_primes_above


seed = ((0, 0), (1, 0), (0, 1), (2, 4))
tags = tuple(product(range(4), repeat=2))
carriers = tuple(tuple((i, a) for a in range(4)) for i in range(4)) + tuple(
    tuple((a, j) for a in range(4)) for j in range(4))


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def canonical(vector):
    scale = gcd(*vector)
    assert scale
    if next(x for x in vector if x) < 0:
        scale = -scale
    return tuple(x//scale for x in vector)


def cross(p, q):
    return tuple(det((p[i-2], p[i-1]), (q[i-2], q[i-1])) for i in range(3))


def linear(row, word):
    return sum(a*b for a, b in zip(row, word))


def verify_base(mats, shift):
    offsets = tuple(tuple(tuple(linear(row, a) for row in s) for a in seed) for s in mats)
    z = {i: tuple(shift[h]+sum(offsets[j][a][h] for j, a in enumerate(i))
                  for h in range(2)) for i in tags}
    if any(not a for a, b in z.values()) or len({canonical(p) for p in z.values()}) < 16:
        return None
    base = {i: (*p, -det(offsets[0][i[0]], p)) for i, p in z.items()}
    lines = Counter(canonical(cross(base[p], base[q])) for p, q in combinations(tags, 2))
    if Counter(lines.values()) != {1: 72, 6: 8}:
        return None
    forms = []
    for carrier in carriers:
        for p, q in combinations(carrier, 2):
            a, b = z[p]
            dx, dy = (y-x for x, y in zip(z[p], z[q]))
            forms.append((dy, -dx, (a-shift[0])*dy-(b-shift[1])*dx))
        p, q, r, _ = (z[tag] for tag in carrier)
        assert det(tuple(y-x for x, y in zip(p, q)),
                   tuple(y-x for x, y in zip(p, r))) == 1
    if len({canonical(f) for f in forms}) != 48:
        return None
    return z, base, forms


def private_prime_check(forms):
    """Give all 48 specialization forms their private valuations at once."""
    shift, modulus = [0, 0], 1
    primes = first_primes_above(10007, len(forms))
    for form, prime in zip(forms, primes):
        a, b, c = form
        square = prime**2
        if b % prime:
            candidates = ((t, (prime-c-a*t)*pow(b, -1, square) % square)
                          for t in range(len(forms)+1))
        else:
            candidates = (((prime-c-b*t)*pow(a, -1, square) % square, t)
                          for t in range(len(forms)+1))
        local = next((x, y) for x, y in candidates
                     if all((f == form or (f[0]*x+f[1]*y+f[2]) % prime)
                            for f in forms))
        for i in range(2):
            shift[i] += modulus*((local[i]-shift[i])*pow(modulus, -1, square) % square)
        modulus *= square
    values = [a*shift[0]+b*shift[1]+c for a, b, c in forms]
    for i, prime in enumerate(primes):
        assert all((v % prime == 0) == (i == j) for j, v in enumerate(values))
        assert values[i] % prime**2 == prime
    return shift


def lattice_circle(squared_radius):
    words = set()
    for x in range(-isqrt(squared_radius), isqrt(squared_radius)+1):
        remainder = squared_radius-x*x
        y = isqrt(remainder)
        if y*y == remainder:
            words.update(((x, y), (x, -y)))
    return words


def check_spheres(z, base):
    # R is the identity. Its integral two-dimensional frames are exactly
    # the eight ordered signed coordinate bases.
    units = ((1, 0), (-1, 0), (0, 1), (0, -1))
    frames = [(u, v) for u, v in product(units, repeat=2) if linear(u, v) == 0]
    def word(tag, frame):
        u, v = frame
        a, b = z[tag]
        return tuple(a*x+b*y for x, y in zip(u, v))
    spheres = {tag: lattice_circle(linear(p, p)) for tag, p in z.items()}
    marks = [(tag, w) for tag, words in spheres.items() for w in sorted(words)]
    expected = {frozenset((i, word(i, frame)) for i in c)
                for frame, c in product(frames, carriers)}
    assert len(expected) == 64
    for frame, c in product(frames, carriers):
        for i in c:
            assert word(i, frame) in spheres[i]
        for slot in range(2):
            a, b, c2, d = (word(i, frame)[slot] for i in c)
            assert 5*a+d == 2*b+4*c2

    # Check the actual plane directly, by all pairs, including pairs of
    # marks from different frames and marks belonging to no integral frame.
    rng = Random(1014)
    rows = [[rng.randrange(1, 10000000) for _ in range(4)] for _ in range(2)]
    plane = {}
    for tag, w in marks:
        h, second, third = base[tag]
        high = (second, third, *w)
        plane[tag, w] = (h, *(linear(r, high) for r in rows))
    assert len({canonical(p) for p in plane.values()}) == len(marks)
    through = defaultdict(set)
    for p, q in combinations(marks, 2):
        through[canonical(cross(plane[p], plane[q]))].update((p, q))
    counts = Counter(map(len, through.values()))
    actual = {frozenset(ps) for ps in through.values() if len(ps) >= 4}
    assert max(counts) == 4 and actual == expected
    assert sum(n*(n-1)//2*m for n, m in counts.items()) == len(marks)*(len(marks)-1)//2
    neighbors = defaultdict(set)
    for block in actual:
        for p, q in combinations(block, 2):
            neighbors[p].add(q)
            neighbors[q].add(p)
    triangles = sum(len(neighbors[p] & neighbors[q]) for p in neighbors
                    for q in neighbors[p])//6
    assert triangles == 4*len(actual)
    print(f"{len(marks)} rational plane marks, {len(frames)} integral frames, "
          f"{len(actual)} actual four-point lines, all carrying the four-label identity. "
          f"Lines by occupancy: {dict(sorted(counts.items()))}; "
          f"all {triangles} graph triangles occur within single carriers.")


if __name__ == "__main__":
    identity = ((1, 0), (0, 1))
    # Products of upper and lower unipotent matrices give determinant one.
    for a, b in product(range(1, 9), repeat=2):
        other = ((1+a*b, a), (b, 1))
        matrices = (identity, other)
        result = verify_base(matrices, (17, 29))
        if result is not None:
            break
    else:
        raise AssertionError("No small generic template")
    z, base, forms = result
    prime_shift = private_prime_check(forms)
    assert verify_base(matrices, prime_shift) is not None
    print("Integral tag interpolation, exact tag incidences and all 48 private "
          "prime coordinates verified simultaneously.")
    check_spheres(z, base)
