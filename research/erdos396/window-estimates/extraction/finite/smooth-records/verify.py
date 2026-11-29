"""Check the complete published intervals and print one row per width-19 window.

Run python3 -I -S -B verify.py. The checks use only integer arithmetic.
"""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from records import ELDAR_LENGTH, ELDAR_START, source_intervals

COMMON = {
    "Wong-19": (9, 11_993_152_021),
    "Wong-20": (11, 880_789_615_397),
    "Wong-21": (17, 140_319_866_327_699),
    "Wong-22": (9, 1_975_061_550_127),
    "Wong-23": (15, 38_546_817_730_847),
    "Wong-24": (8, 19_500_383_477_890_121),
}


def check_prime(n):
    if n < 1000:
        assert n >= 2 and all(n % d for d in range(2, isqrt(n)+1))
        return True
    a, raw = proofs[str(n)]
    factors = {int(p): v for p, v in raw.items()}
    assert all(2 <= p < n and v >= 1 and prime(p) for p, v in factors.items())
    assert prod(p**v for p, v in factors.items()) == n-1
    # Modulo each prime divisor r of n these witnesses force ord_r(a)=n-1.
    assert pow(a, n-1, n) == 1
    assert all(gcd(pow(a, (n-1)//p, n)-1, n) == 1 for p in factors)
    return True


prime = lru_cache(None)(check_prime)


def factorial_order(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def carries(n, p):
    count = incoming = 0
    while n:
        n, digit = divmod(n, p)
        incoming = (digit*2+incoming) // p
        count += incoming
    return count


def score(n):
    needed = Counter()
    for k in range(n-18, n+1):
        needed.update(rows[k])
    deficient = {}
    for p, v in needed.items():
        assert v == factorial_order(n, p) - factorial_order(n-19, p)
        c = carries(n, p)
        assert c == factorial_order(2*n, p) - 2*factorial_order(n, p)
        if v > c:
            deficient[p] = v-c
    individual = sum(all(v <= carries(n, p) for p, v in rows[k].items())
                     for k in range(n-18, n+1))
    too_large = sum(any(p*p > 2*n for p in rows[k]) for k in range(n-18, n+1))
    excess = prod(p**v for p, v in deficient.items())
    return individual, too_large, excess, sorted(deficient.items())


if __name__ == "__main__":
    raw_rows, proofs = json.loads(Path(__file__).with_name("factors.json").read_text())
    rows = {int(k): {int(p): v for p, v in fs.items()} for k, fs in raw_rows.items()}
    expected = {k for _, start, length in source_intervals() for k in range(start, start+length)}
    assert expected == set(rows)
    for k, fs in rows.items():
        assert prod(p**v for p, v in fs.items()) == k
        assert all(v >= 1 and prime(p) for p, v in fs.items())
    print("source endpoint individual_pass too_large_sites exact_deficiency missing_prime_exponents")
    for name, start, length in source_intervals():
        if name.startswith("Wong"):
            assert all(max(rows[k].values()) >= 2 for k in range(start, start+length))
            offset, common = COMMON[name]
            common_row = start+offset
            assert common**2 > 2*(start+length-1) and common > 36
        else:
            smooth = lambda k: max(rows[k])**2 <= k
            assert all(smooth(k) for k in range(ELDAR_START, ELDAR_START+ELDAR_LENGTH))
            assert not smooth(ELDAR_START-1) and not smooth(ELDAR_START+ELDAR_LENGTH)
            common_row, common = ELDAR_START+3, 1063
        assert rows[common_row][common] == 1
        for n in range(start+18, start+length):
            assert n-18 <= common_row <= n and carries(n, common) == 0
            print(name, n, *score(n))
    for n, required, supplied in ((392, 22, 3), (2099, 16, 5)):
        assert required == factorial_order(n, 2) - factorial_order(n-19, 2)
        assert supplied == n.bit_count() == carries(n, 2)
