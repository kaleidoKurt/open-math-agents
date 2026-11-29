"""Independent bounded Pell search and exact primality and divisibility replay."""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json

WIDTH = 19
MAX_SLOPE = 3000
HEIGHT = 10**32
MODULI = (8, 9, 16, 25, 27, 49, 81, 121, 169, 289, 361, 529, 841, 961, 64, 125, 343)


@lru_cache(None)
def squarefree_part(number):
    if number < 0:
        return -squarefree_part(-number)
    if number == 0:
        return 0
    divisor = 2
    while divisor**2 <= number:
        while number % divisor**2 == 0:
            number //= divisor**2
        divisor += 1
    return number


def pencils():
    result = []
    for slope in range(1, MAX_SLOPE + 1):
        squares = defaultdict(list)
        for root in range((18 * slope + 9) // 6 + 1):
            squares[root**2 % slope].append(root**2)
        intercepts = set()
        for column in squares.values():
            for first, fourth in zip(column, column[3:]):
                span = (fourth - first) // slope
                for offset in range(WIDTH - span):
                    intercept = first - slope * offset
                    common = gcd(slope, intercept)
                    if squarefree_part(common) == common:
                        intercepts.add(intercept)
        for intercept in sorted(intercepts):
            classes = tuple(squarefree_part(slope * i + intercept) for i in range(WIDTH))
            mask = sum(1 << i for i, value in enumerate(classes) if value in (0, 1))
            result.append((slope, intercept, mask, classes))
    return result


@lru_cache(None)
def allowed_residues(slope, intercept, modulus):
    squares = {x * x % modulus for x in range(modulus)}
    return sum(1 << n for n in range(modulus) if (slope * n + intercept) % modulus in squares)


@lru_cache(None)
def fundamental_unit(discriminant):
    root = isqrt(discriminant)
    assert root * root < discriminant
    numerator, previous_numerator = 1, 0
    denominator, previous_denominator = 0, 1
    partial, remainder, divisor = root, 0, 1
    while True:
        numerator, previous_numerator = partial * numerator + previous_numerator, numerator
        denominator, previous_denominator = partial * denominator + previous_denominator, denominator
        if numerator**2 - discriminant * denominator**2 == 1:
            return numerator, denominator
        remainder = divisor * partial - remainder
        divisor = (discriminant - remainder**2) // divisor
        partial = (root + remainder) // divisor


def endpoints(a, b, c, d):
    common = gcd(a, c)
    h, k = a // common, c // common
    norm = h * d - k * b
    u, v = fundamental_unit(h * k)
    bound = isqrt(abs(norm) * (u + 1) // (2 * k))
    last_x = isqrt(a * HEIGHT + b)
    hits = set()
    for least_x in range(bound + 1):
        yy = k * least_x**2 + norm
        if yy < 0 or yy % h or isqrt(yy // h)**2 != yy // h:
            continue
        for signed_x in {least_x, -least_x}:
            for direction in (-1, 1):
                x, y = signed_x, isqrt(yy // h)
                while abs(x) <= last_x or direction * x * y < 0:
                    if abs(x) <= last_x and (x*x - b) % a == 0:
                        n = (x*x - b) // a
                        assert c * n + d == y*y
                        if n >= WIDTH:
                            hits.add(n)
                    x, y = u*x + direction*h*v*y, direction*k*v*x + u*y
    return hits


def census():
    rows = pencils()
    pairs, impossible, inhabited = Counter(), Counter(), Counter()
    found = set()
    for (a, b, mask_p, classes_p), (c, d, mask_q, classes_q) in combinations(rows, 2):
        if a*d == b*c or isqrt(a*c)**2 == a*c:
            continue
        mask = mask_p | mask_q
        for i, (left, right) in enumerate(zip(classes_p, classes_q)):
            if left == right:
                mask |= 1 << i
        covered = mask.bit_count()
        if covered < 11:
            continue
        pairs[covered] += 1
        if any(not (allowed_residues(a, b, q) & allowed_residues(c, d, q)) for q in MODULI):
            impossible[covered] += 1
            if covered >= 13:
                assert any(not (allowed_residues(a, b, q) & allowed_residues(c, d, q)) for q in (25, 49))
            continue
        hits = endpoints(a, b, c, d)
        inhabited[covered] += bool(hits)
        found.update(hits)
    assert len(rows) == 1414 and pairs == {11: 1445, 12: 99, 13: 10}
    assert impossible == {11: 1015, 12: 81, 13: 10} and inhabited == {11: 412, 12: 18}
    assert len(found) == 11759
    return found


def valuation(integer, prime):
    exponent = 0
    while integer % prime == 0:
        integer //= prime
        exponent += 1
    return exponent


def carries(integer, prime):
    total = carry = 0
    while integer:
        integer, digit = divmod(integer, prime)
        carry = int(2 * digit + carry >= prime)
        total += carry
    return total


def check():
    with gzip.open(Path(__file__).with_name('certificate.json.gz'), 'rt') as stream:
        data = json.load(stream)

    @lru_cache(None)
    def prove_prime(p):
        if p < 1000:
            assert p >= 2 and all(p % divisor for divisor in range(2, isqrt(p) + 1))
            return
        factors = data['lucas'][str(p)]
        assert len({q for q, exponent, base in factors}) == len(factors)
        assert prod(q**exponent for q, exponent, base in factors) == p - 1
        for q, exponent, base in factors:
            assert 1 < q < p and exponent > 0
            prove_prime(q)
            assert pow(base, p - 1, p) == 1
            assert gcd(pow(base, (p - 1) // q, p) - 1, p) == 1

    central = census()
    nearby = sorted({n + shift for n in central for shift in range(-18, 19) if n + shift >= WIDTH})
    digest = sha256(''.join(f'{n}\n' for n in nearby).encode()).hexdigest()
    assert len(nearby) == 236980 and digest == data['endpoint_sha256']
    index = 0
    labels = set()
    for length, prime in data['obstruction_runs']:
        assert length > 0 and index + length <= len(nearby)
        prove_prime(prime)
        labels.add(prime)
        for n in nearby[index:index + length]:
            # Width 18 failure at n also rules out width 19 at the same n.
            demand = sum(valuation(n - offset, prime) for offset in range(18))
            assert demand > carries(n, prime)
        index += length
    assert index == len(nearby) and len(labels) == 15930
    print(f'{len(central):,} core endpoints; {len(nearby):,} distinct nearby endpoints.')
    print(f'All widths 18 and 19 excluded there using {len(labels):,} proven prime obstruction labels.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled.')
    check()
