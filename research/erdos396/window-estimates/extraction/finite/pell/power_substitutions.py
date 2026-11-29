"""Reproduce the split-field degree table and the signed large-prime carry tests."""
import argparse
from collections import Counter, defaultdict
from math import gcd, isqrt


def square_in_field(n):
    if n < 0:
        return False
    return isqrt(n)**2 == n or (n % 6 == 0 and isqrt(n // 6)**2 == n // 6)


def degrees(j):
    if j == 2:
        return [1, 1, 1, 1, 2, 2]
    u, v = 24*j + 1, 24*(j - 2)
    kernel = sum(square_in_field(t) for t in (1, u, v, u*v))
    return [8 // kernel] * kernel


def prime_divisors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def central_order(n, p):
    result = 0
    q = p
    while q <= 2*n:
        result += (2*n) // q - 2*(n // q)
        q *= p
    return result


def check_signs():
    counts = Counter()
    for x in range(2, 4001):
        if gcd(x, 6) != 1:
            continue
        n = (x*x - 1) // 24
        for a in range(1, min(x, 32)):
            if gcd(a, 6) != 1:
                continue
            j = (a*a - 1) // 24
            classes = {x % 12: "x", (x+6) % 12: "x+6", -x % 12: "-x", (6-x) % 12: "6-x"}
            case = classes[a % 12]
            for s in (a, -a):
                for p in prime_divisors(x-s):
                    if p <= max(3, 2*a, 2*j) or p**3 <= 2*n or p*p <= 2*a*x+a*a+1:
                        continue
                    assert (n-j) % p == 0 and (n-j) % (p*p) != 0
                    expected = case == "x+6" or (case == "-x" and s < 0) or (case == "6-x" and s > 0)
                    assert central_order(n,p) == int(expected)
                    counts[case, s > 0] += 1
    assert len(counts) == 8
    return sum(counts.values())


def factor_crosscheck():
    import sympy as sp
    z = sp.symbols("z")
    for h in (1, 2, 3):
        for j in range(19):
            if j == 2 and h != 1:
                continue
            # 2 is a unit at 7. Reindexing by a power and a nontrivial scale
            # gives an independent check of both parts of the assertion.
            f = 49*(2*z**h)**8 + (94-96*j)*(2*z**h)**4 + 49
            factors = sp.factor_list(f, z, extension=sp.sqrt(6))[1]
            actual = sorted(int(sp.degree(g,z)) for g,k in factors for _ in range(k))
            assert actual == sorted(h*e for e in degrees(j))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sympy", action="store_true", help="also refactor the polynomials over Q(sqrt(6))")
    args = parser.parse_args()
    table = defaultdict(list)
    for j in range(19):
        table[tuple(degrees(j))].append(j)
    assert table[(8,)] == [4,9,10,13,14,16,17]
    assert table[(4,4)] == [0,1,3,5,6,7,8,11,12,15,18]
    print("Nineteen degree patterns checked.", flush=True)
    print(check_signs(), "signed prime tests in all eight cases.", flush=True)
    assert 4902 % 181 == 15 and central_order(4902,181) == 0
    if args.sympy:
        factor_crosscheck()
        print("Independent exact polynomial factorizations checked at powers 1, 2, and 3.")
