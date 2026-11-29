"""Compute quotient values using reciprocal divisibility identities, all admissible levels."""
from functools import cache
from math import gcd, isqrt


@cache
def factors(n):
    left = n
    fs = []
    for p in range(2, isqrt(n)+1):
        if left % p == 0:
            fs.append(p)
            left //= p
            assert left % p
    if left > 1:
        fs.append(left)
    return tuple(fs)


def divisors(n):
    out = [1]
    for p in factors(n):
        out += [p*d for d in out]
    return sorted(out)


def phi(n):
    for p in factors(n):
        n = n//p*(p-1)
    return n


def quotient_table(g, h, M, z, limit=None):
    d = phi(h)
    c = [1] + [0]*g
    powers = [1]
    for _ in range(g):
        powers.append(powers[-1]*z % M)
    term = [(e, len(factors(h//e)) % 2) for e in divisors(h)]
    table = {}
    for k in range(1, min(g//d, limit or g)+1):
        n = g-k*d
        for e, pos in term:
            if pos:
                for j in range(n, e-1, -1):
                    c[j] = (c[j]+c[j-e]) % M
            else:
                for j in range(e, n+1):
                    c[j] = (c[j]-c[j-e]) % M
        if k >= 2:
            table[k] = sum(c[j]*powers[n-j] for j in range(n+1)) % M
    return table


def hit(a, u, k, q, M):
    return 2*(a*pow(u,k,M)*q % M) > M


def strict_levels(g, M, a, z=-1):
    units = [u for u in range(1,M) if gcd(u,M)==1]
    out = {}
    for h in divisors(g):
        if h == 1:  # actual raw cofactors nonunits at z=-1 (handled separately)
            continue
        if len(factors(h)) == 1 and M % h == 0 and z % M == M-1:
            continue
        q = quotient_table(g,h,M,z)
        out[h] = [next((k for k,v in q.items() if hit(a,u,k,v,M)), None) for u in units]
    return out


if __name__ == "__main__":
    for g in [105,165,195]:
        for M in [3,4,8,12,24]:
            candidates = []
            for a in range(1,M):
                if gcd(a,M)>1:
                    continue
                t = strict_levels(g,M,a)
                bad = [h for h,row in t.items() if None in row]
                candidates.append((len(bad),a,bad))
            print(g,M,min(candidates))
