"""Exact finite prime-power covers for square endpoints at fixed integer shifts."""
from functools import cache
from math import isqrt

def order(n, p):
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

def factorial_order(k, p):
    e = 0
    while k:
        k //= p
        e += k
    return e

def primes(limit):
    return [p for p in range(3,limit+1,2) if all(p%q for q in range(3,isqrt(p)+1,2))]

@cache
def roots(p, e, odd):
    """Return all roots of 2x²=odd mod p^e by exact lifting."""
    if e == 0:
        return (0,)
    step = p**(e-1)
    return tuple(x+r*step for x in roots(p,e-1,odd) for r in range(p)
                 if (2*(x+r*step)**2-odd)%(p*step)==0)

def depths(d, k, p, j):
    remaining = factorial_order(j,p)+factorial_order(d-1-j,p)
    e = max(1,1+factorial_order(k-d,p)-remaining)
    orders = [order(2*j+1-2*i,p) for i in range(d,k)]
    while True:
        new = max(e,1+sum(min(e,v) for v in orders)-remaining)
        if new == e:
            return e
        e = new

def masks(d, k, shifts, p, sharp=False):
    all_e = [depths(d,k,p,j) if sharp else 1+factorial_order(k-d,p)-factorial_order(d-1,p) for j in range(d)]
    assert min(all_e) >= 1
    if sharp:
        # For a cheap conservative cover, keep just the weakest depth among
        # the eligible offsets. Every actual obstruction still appears.
        eligible = [j for j in range(d) if any((2*j+1-2*i)%p==0 for i in range(d))
            and roots(p,min(2,all_e[j]),2*j+1)]
        if not eligible:
            return [0]
        e = min(all_e[j] for j in eligible)
    else:
        e = min(all_e)
    q = p**e
    hit = {}
    for j in range(d):
        odd = 2*j+1
        den = [odd-2*i for i in range(d)]
        w = sum(order(x,p) for x in den)
        if w == 0:
            continue
        s = d-1-j
        if q > 2*d-1 and factorial_order(2*s,p)-2*factorial_order(s,p) >= 2*w:
            continue
        for r in roots(p,e,odd):
            for i,h in enumerate(shifts):
                t = (r-h)%q
                hit[t] = hit.get(t,0) | (1<<i)
    candidates = sorted(set(hit.values()),key=int.bit_count,reverse=True)
    maximal = []
    for a in candidates:
        if not any(a&b==a for b in maximal):
            maximal.append(a)
    return maximal or [0]

def check(d, k, shifts, sharp=False):
    assert k>=d and factorial_order(k-d,2)>=d
    total = (1<<len(shifts))-1
    all_masks = {p:masks(d,k,shifts,p,sharp) for p in primes(2*d-1)}
    reachable = {0}
    for options in all_masks.values():
        reachable = {a|b for a in reachable for b in options}
    return total not in reachable, {p:max(a.bit_count() for a in vals) for p,vals in all_masks.items()},max(a.bit_count() for a in reachable)

if __name__=="__main__":
    for sharp in (False,True):
        for k in range(41,71):
            ok, counts, cover = check(19,k,tuple(range(11)),sharp)
            if ok:
                print("refined" if sharp else "uniform",k,cover,counts,flush=True)
                break
