"""Check the finite branch forced by an odd valuation at a prime above seven."""

from math import gcd, isqrt


def factors(n):
    ans = {}
    p = 2
    while p*p <= n:
        while not n % p:
            ans[p] = ans.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        ans[n] = 1
    return ans


def divisors(f):
    d = [1]
    for p, e in f.items():
        d = [x*p**k for x in d for k in range(e+1)]
    return d


def s_unit_triples():
    # The proven von Känel–Matschke table has maximum c=4375.
    smooth = [i for i in range(1, 4376) if set(factors(i)) <= {2, 3, 5, 7}]
    s = set(smooth)
    triples = [(i,j,i+j) for i in smooth for j in smooth
               if i <= j and i+j in s and gcd(i,j) == 1]
    assert len(triples) == 63 and max(c for a,b,c in triples) == 4375
    return triples


def xy_pairs():
    xy = set()
    for a,b,c in s_unit_triples():
        for u,v in ((a,b),(b,a)):
            xy.update([(c,u), (u,v)])                 # y+(x-y)=x, x+y=(x+y)
            if not v % 2:
                xy.add((u+v//2, v//2))               # (x-y)+2y=(x+y)
            if not c % 2 and v > u:
                xy.add((c//2,(v-u)//2))              # (x-y)+(x+y)=2x
    return sorted((x,y) for x,y in xy if x>y>0 and gcd(x,y)==1 and (x-y)%2)


def center_set(c, D, v, fh, H):
    K = (D-c*c)*v*v
    fk = fh.copy()
    assert abs(K)%H == 0
    for p,e in factors(abs(K)//H).items():
        fk[p] = fk.get(p,0)+e
    candidates = set()
    for d in divisors(fk):
        for low in (d,-d):
            high = K//low
            if (high-low)%2:
                continue
            u = c*v + (high-low)//2
            if u>0 and gcd(u,v)==1:
                candidates.add(u)
    return candidates


def main():
    for p in (3,5,7,11,13):
        residues = {i*i % p for i in range(1,p)}
        possible = any(
            2*max(b-a for a,b in zip(z,z[1:]+[z[0]+p])) > p
            for k in range(1,p) for z in [sorted(k*r%p for r in residues)]
        )
        assert possible == (p in (3,5,7))
    safe_denominators = [1,2]
    for h in divisors(factors(840)):
        if h <= 2:
            continue
        units = [k for k in range(1,h) if gcd(k,h)==1]
        if any(all(2*(k*t*t%h)>h for t in units) for k in units):
            safe_denominators.append(h)
    assert sorted(safe_denominators)==[1,2,3,4,6,8,12,15,20,24,30,40,56,84,120]
    pairs = xy_pairs()
    relevant = []
    surviving = []
    split_only = 0
    for x,y in pairs:
        fs = [factors(z) for z in (x,y,x-y,x+y)]
        big_types = [i for i,f in enumerate(fs) if any(p>7 for p in f)]
        if len(big_types) != 1:
            continue
        fbig = fs[big_types[0]]
        if not any(p>7 and e%2 for p,e in fbig.items()):
            continue
        H = 4*x*y*(x-y)*(x+y)
        fH = {p:e for f in fs for p,e in f.items()}
        fH[2] += 2
        assert H == prod_exp(fH)
        relevant.append((x,y,H))
        rs = [abs(x*x-2*x*y-y*y), x*x+y*y, x*x+2*x*y-y*y]
        assert rs[0]**2+H == rs[1]**2 == rs[2]**2-H
        p0 = next(p for p,e in fbig.items() if p>7 and e%2)
        # The split sides all have c = m modulo every p in this type.
        for sign in (1, -1):
            residue = (sign*rs[1]) % p0
            cs = [r if r%p0==residue else -r for r in rs]
            assert all(c%p0==residue for c in cs)
            for D in (rs[0]**2-H, rs[2]**2+H):
                for v in ((1,2) if fH[2]==3 else (1,)):
                    us = set.intersection(*(center_set(c,D,v,fH,H) for c in cs))
                    split_only += len(us)
                    for u in us:
                        if any((u + v*cs[0]) % p**((e+1)//2)
                               for p,e in fbig.items() if p>7):
                            continue
                        assert all(isqrt(u*u-2*c*u*v+D*v*v)**2
                                   ==u*u-2*c*u*v+D*v*v for c in cs)
                        surviving.append((x,y,H,D,u,v,cs))
    print("S-unit triples, primitive candidate inputs, odd-valuation inputs:",
          len(s_unit_triples()), len(pairs), len(relevant))
    print("Maximum H in this branch:", max(h for x,y,h in relevant))
    print("Three-split center choices before the new-factor congruence:", split_only)
    print("After the new-factor congruence:",surviving)
    assert len(pairs)==151 and len(relevant)==138 and split_only==2
    assert surviving==[(10,1,3960,18121,68,1,[-79,-101,119])]
    H,D,u=3960,18121,68
    for c in (79,101):
        z=u*u-2*u*c+D
        assert isqrt(z)**2 != z
    ms = [m for m in range(H) if (m*m-D)%H==0 and (m+u)%11==0]
    assert len(ms)==16
    for m in ms:
        assert any(
            gcd(t,H)==1 and 0<2*((m+c)**2*t**4%H)<H
            for c in (79,101) for t in (1,7,13)
        )
    print("All 16 remaining m fail on an unsplit old factor.")


def prod_exp(f):
    result=1
    for p,e in f.items():
        result*=p**e
    return result


if __name__=="__main__":
    main()
