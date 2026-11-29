"""Exact census of the cylinders where a prime-local descending witness can fail."""
from math import prod, isqrt
from fractions import Fraction


def val(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def kappa(n, p):
    # Legendre's formula for C(2n,n).
    a, b, total = 2*n, n, 0
    while a:
        a //= p
        b //= p
        total += a-2*b
    return total


def ilog(n,p):
    e = 0
    while n >= p:
        n //= p
        e += 1
    return e


def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]


def prime_census(L,p):
    K = 1+ilog(2*L,p)+ilog(L,p)
    Q = p**K
    bad = {}
    for r in range(Q):
        base = kappa(r,p)
        if r < L:
            other = sum(val(abs(r-h),p) for h in range(L) if h != r)
            if base > other:
                # x=Q u, v_p(u)=0, kappa_p(u)=K-1 (or increase v if K=1).
                t = int(K == 1)
                count = K+t-1
                u = p**t*(p**count-1)
                bad[r] = (Q*u+r,r)
            continue
        demand = sum(val(r-h,p) for h in range(L))
        for j in range(1,L):
            x = r-j
            need = val(x,p)-kappa(x,p)
            if need <= 0:
                continue
            supply = max(0,demand-base)
            if need > supply:
                # No incoming extra carries, and exactly supply upper carries.
                u = p*(p**supply-1)
                bad[r] = (Q*u+r,j)
                break
            if p != 2 and 2*x < Q <= 2*r:
                # Arbitrarily many incoming carries at r, none at x.
                u = (p**supply-1)//2
                bad[r] = (Q*u+r,j)
                break
    for r,(n,j) in bad.items():
        assert n >= L and n%Q == r
        assert kappa(n,p) >= sum(val(n-h,p) for h in range(L))
        assert kappa(n-j,p) < val(n-j,p)
    return K,bad


def table(L):
    scalar, all_index = 1, 1
    rows = []
    for p in primes(2*L-3):
        K,bad = prime_census(L,p)
        for e in range(K+1):
            q = p**e
            shadow = {r%q for r in bad}
            if 0 not in shadow and q-1 not in shadow:
                break
        else:
            raise ValueError((L,p,"no admissible depth"))
        if e:
            previous = p**(e-1)
            example = min(pair for r,pair in bad.items() if r%previous in (0,previous-1))
        else:
            example = None
        # Least depth permitting any root, and whether a pair is available.
        best = []
        for h in range(e+1):
            q0 = p**h
            forbidden = {r%q0 for r in bad}
            good = [r for r in range(q0) if r not in forbidden]
            if good:
                best = (h,len(good),good[:3])
                break
        rows.append((p,e,q-len(shadow),best,example))
        scalar *= q
        all_index *= p**best[0]
    print("L",L,"two-root q",scalar,"arbitrary-root q",all_index)
    for row in rows:
        print(row)
    return rows


def optimal_density(L, cap, expected, centered=None):
    """Exact exponent-budget upper envelope. Arbitrarily deep unknown classes get density 1."""
    local = []
    scripts = []
    for p in primes(2*L-3)[1:]:
        K,bad = prime_census(L,p)
        options = []
        levels = {}
        for e in range(K+1):
            q = p**e
            safe = set(range(q)) - {r%q for r in bad}
            levels[e] = safe
            if safe:
                options.append((e,q,Fraction(len(safe),q),False))
        if centered is not None:
            first = options[0][0]
            q = p**first
            assert centered%q in levels[first]
        options.append((K+1,p**(K+1),Fraction(1),True))
        local.append(options)
        scripts.append((p,levels))

    initial = prod(options[0][1] for options in local)
    best = [(Fraction(0),0,()),(Fraction(0),0,())]
    def visit(i,mass,density,exponents,unknown):
        if i == len(local):
            if density > best[unknown][0]:
                best[unknown] = (density,mass,exponents)
            return
        for e,q,part,flag in local[i]:
            new_mass = mass*(q//local[i][0][1])
            if new_mass <= cap:
                visit(i+1,new_mass,density*part,exponents+(e,),unknown or flag)
    visit(0,initial,Fraction(1),(),False)
    assert best[0][:2] == (expected,cap) and best[1][0] < expected
    print("period-budget optimum",best[0])
    print("any unseen-depth upper bound",best[1])

    pair = {7:(1,2),18:(5,6),19:(5,6)}[L]
    pair_modulus = 1
    small_pair = {7:(2,22),18:(5,6),19:(-371,-319)}[L]
    for p,levels in scripts:
        h = min(h for h,g in levels.items() if len(g) >= 2)
        q = p**h
        assert pair[0]%q in levels[h] and pair[1]%q in levels[h]
        pair_modulus *= q
        h = min(h for h,g in levels.items() if g)
        q = p**h
        assert all(r%q in levels[h] for r in small_pair)
        # Coincident roots cannot create extra lifts when the prime exponent is one.
        assert h==1 or (small_pair[1]-small_pair[0])%p
    print("smallest two-distinct-local-root period",pair_modulus,pair)
    print("quadratic roots at absolute least period",initial,small_pair)


if __name__ == '__main__':
    for L,cap,best,center in (
        (7,363825,Fraction(23902,72765),2),
        (18,1151866527932995875,Fraction(347456,4836279),5),
        (19,21885464030726921625,Fraction(10405289984,130746618639),6),
    ):
        table(L)
        optimal_density(L,cap,best,center)
