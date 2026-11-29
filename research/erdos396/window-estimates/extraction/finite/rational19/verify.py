"""Replay every rational dilation retaining two terms of the width-18 seed."""
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

SEED = 70020105129170771310930252
HERE = Path(__file__).resolve().parent


def windows():
    candidates = {}
    for a in range(1, 19):
        for b in range(1, 18):
            if gcd(a, b) != 1:
                continue
            sites = [a * (x // b) for x in range(SEED - 17, SEED + 1) if x % b == 0]
            for lo, hi in zip(sites, sites[1:]):
                for n in range(hi, lo + 19):
                    count = sum(n - 18 <= y <= n for y in sites)
                    candidates.setdefault(n, {})[a, b] = count
    return candidates


def factorial_order(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def orders(n, p):
    demand = factorial_order(n, p) - factorial_order(n - 19, p)
    supply = factorial_order(2 * n, p) - 2 * factorial_order(n, p)
    return demand, supply


def main():
    data = json.loads((HERE / "certificate.json").read_text())
    candidates = windows()
    assert set(map(int, data["endpoints"])) == set(candidates)

    @cache
    def prime(p):
        if p < 10000:
            return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
        factors = data["primes"][str(p)]
        known = prod(q**e for q, e, _ in factors)
        assert (p - 1) % known == 0 and known**2 > p
        assert len({q for q, _, _ in factors}) == len(factors)
        for q, e, base in factors:
            assert 2 <= q < p and e >= 1 and prime(q)
            assert pow(base, p - 1, p) == 1
            assert gcd(pow(base, (p - 1) // q, p) - 1, p) == 1
        return True

    all_primes = set()
    for key, p in data["endpoints"].items():
        n = int(key)
        assert prime(p) and 19 <= n
        demand, supply = orders(n, p)
        assert demand > supply, (n, p, demand, supply)
        all_primes.add(p)
    print("Endpoints", len(candidates), "obstruction primes", len(all_primes))
    print("Ratio count", len({ratio for rs in candidates.values() for ratio in rs}))
    print("Maximum inherited sites per endpoint", sorted(Counter(max(rs.values()) for rs in candidates.values()).items()))
    print("Distinct nonidentity endpoints", sum((1, 1) not in rs for rs in candidates.values()))


if __name__ == "__main__":
    main()
