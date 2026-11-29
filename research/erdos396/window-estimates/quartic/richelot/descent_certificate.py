"""Verify the fixed-193 Richelot descent and denominator conditions with integer arithmetic.

Run python3 -IBS descent_certificate.py. Local coordinates are (m,n) for x=m/n.
The proof interpreting the calculations is in RichelotDescent.md.
"""
from functools import lru_cache
from math import gcd, isqrt, prod

P, Q = 1177191677, 72502724
u, k = 73*P, 73*193
a, b = 73*7093*Q**2, 73*180*Q**2
M, N = 661834286881, 423590335374787252513
S = (2, 3, 5, 7, 11, 73, 79, 97, 193, 449, 244393, M, N)

# Each entry comprises a root of 97 in F_p and a principal-prime representative
# x+y*sqrt(97). The indicated element above 2 is four times a prime generator.
split = {
    2: (0, 138, 14), 3: (1, 10, 1), 11: (3, 522, 53),
    73: (30, 1891, 192), 79: (27, 148, 15), 193: (26, 119, 12),
    449: (38, 159, 16), 244393: (80146, 5459, 552),
    M: (202921181918, 1870457, 171012),
    N: (83325788464124677925, 76342396999, 7464397452),
}

# The dual is shifted so its linear factor has root +u. Each rational x gives
# a local point on the corresponding curve. Integer entries stand for (x,1).
witnesses = {
    0: ([0], [0]),
    2: ([116, 228, -844], [(1, 2), -1693, -3293]),
    3: ([-1, -2, -4, -11], []), 5: ([-2, -3], []), 7: ([], [2, 75]),
    11: ([0, 19, 30], [-1]), 73: ([0], [-73, -29930, -19272]),
    79: ([-395], [0, -15, 11113735]), 97: ([-1], [0]),
    193: ([0], [-15037, -5580, -128]), 449: ([0], [1, -54642, 60030]),
    244393: ([4], [4, -12, 26204610042]),
    M: ([1, -3, -u], [2]), N: ([2, -6, -u], [-2]),
}

def val(n, p):
    assert n
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

def nonsquare(unit, p):
    assert unit % p
    z = pow(unit % p, (p-1)//2, p)
    assert z in (1, p-1)
    return int(z != 1)

def qclass(x, p):
    e = val(x, p)
    z = x // p**e
    if p == 2:
        return (e % 2) + 2*((z-1)//2 % 2) + 4*((z*z-1)//8 % 2)
    return (e % 2) + 2*nonsquare(z, p)

@lru_cache(None)
def local_root(p, e):
    # Lift t=(1+sqrt(97))/2, a simple root even at 2.
    t = 0 if p == 2 else (1+split[p][0]) * pow(2, -1, p) % p
    assert (t*t-t-24) % p == 0
    m = p
    while m < p**e:
        m = min(m*m, p**e)
        t = (t - (t*t-t-24)*pow(2*t-1, -1, m)) % m
    r = (2*t-1) % m
    assert (r*r-97) % m == 0
    return r

def negative(x, y):
    if y == 0:
        return int(x < 0)
    if x == 0 or (x > 0) == (y > 0):
        return int(y < 0)
    return int((x if x*x > 97*y*y else y) < 0)

def local_class(x, y, p):
    """Squareclass of x+y*sqrt(97) in L tensor Q_p, or at the reals (p=0)."""
    assert x or y
    if p == 0:
        return negative(x,y) + 2*negative(x,-y)
    if p in split:
        e = val(x*x-97*y*y, p) + 4
        r = local_root(p, e)
        m = p**e
        return qclass((x+y*r) % m, p) | (qclass((x-y*r) % m, p) << (3 if p == 2 else 2))
    vx, vy = (val(x,p) if x else 10**5), (val(y,p) if y else 10**5)
    if p == 97:
        # sqrt(97) is a uniformizer, and comparison uses valuations 2vx and 2vy+1.
        return 2*nonsquare(x//p**vx, p) if vx <= vy else 1+2*nonsquare(y//p**vy, p)
    e = min(vx, vy)
    x, y = x//p**e, y//p**e
    return (e % 2) + 2*nonsquare(x*x-97*y*y, p)

def generators():
    assert 5604**2-97*569**2 == -1
    ans = [('-1',-1,0), ('eps',5604,569)]
    for p in S:
        if p == 97:
            ans.append(('sqrt97',0,1))
        else:
            ans.append((str(p),p,0))
        if p in split:
            r, x, y = split[p]
            assert x*x-97*y*y == (32 if p == 2 else p)
            assert p == 2 or (r*r-97) % p == 0
            ans.append(('pi'+str(p),x,y))
    return ans

def span(vectors):
    elements = {0}
    for v in vectors:
        elements |= {x^v for x in elements}
    return elements

def kernel(rows, n):
    reduced = {}
    for v in rows:
        for pivot in sorted(reduced, reverse=True):
            if (v >> pivot) & 1:
                v ^= reduced[pivot]
        if v:
            reduced[v.bit_length()-1] = v
    result = []
    for free in range(n):
        if free in reduced:
            continue
        x = 1 << free
        for pivot in sorted(reduced):
            if (x & reduced[pivot]).bit_count() % 2:
                x |= 1 << pivot
        assert all((v & x).bit_count() % 2 == 0 for v in rows)
        result.append(x)
    return result

def local_witness(side, p, arg):
    m,n = arg if isinstance(arg,tuple) else (arg,1)
    aa,cc,kk = (a,u,k) if side == 0 else (u*u-a,-u,-2*k)
    s,t = m*m-aa*n*n, -b*n*n
    F = kk*n*(m+cc*n)*(s*s-97*t*t)
    assert (F >= 0 if not p else F == 0 or qclass(F,p) == 0)
    return local_class(s,t,p)

def check_descent():
    # Lucas certificates using the same n-1 factorizations as fixed_orbit.py.
    certificates = {
        M: {2:5,3:1,5:1,13:1,17:1,19:1,41:1,8009:1},
        N: {2:5,3:1,29:1,152151700924851743:1},
        152151700924851743: {2:1,76075850462425871:1},
        76075850462425871: {2:1,5:1,7:1,1109:1,979980039449:1},
        979980039449: {2:3,1619:1,75662449:1},
        75662449: {2:4,3:1,61:1,25841:1},
    }
    for n, factors in certificates.items():
        assert prod(q**e for q,e in factors.items())==n-1
        for q in factors:
            assert q in certificates or all(q%i for i in range(2,isqrt(q)+1))
            assert any(pow(v,n-1,n)==1 and gcd(pow(v,(n-1)//q,n)-1,n)==1 for v in range(2,256))
    assert all(p in certificates or all(p%i for i in range(2,isqrt(p)+1)) for p in S)
    global_gens = generators()
    assert len(global_gens) == 25
    rows = [[], []]
    for p in [0,*S]:
        d = 2 if p==0 or p not in split else 6 if p==2 else 4
        gen_images = [local_class(x,y,p) for _,x,y in global_gens]
        dims = []
        for side in (0,1):
            local = [local_witness(side,p,z) for z in witnesses[p][side]]
            values = span(local)
            assert len(values) == 2**len(local)
            dims.append(len(local))
            # Test membership directly by all binary linear functionals vanishing on the exhibited span.
            for f in range(1,1<<d):
                if all((x&f).bit_count()%2 == 0 for x in local):
                    rows[side].append(sum(((g&f).bit_count()%2)<<i for i,g in enumerate(gen_images)))
        assert sum(dims) == d
        print('place',p or 'infinity','local dimensions',*dims)
    groups=[]
    ids={label:i for i,(label,_,_) in enumerate(global_gens)}
    for side in (0,1):
        basis = kernel(rows[side],len(global_gens))
        assert len(basis)==5
        groups.append(span(basis))
        print('side',side,'Selmer dimension',len(basis))
    T=u*u-a
    assert (a*a-97*b*b)==2**8*7**4*73**6*79**4*193*449**4*244393
    assert (T*T-97*b*b)==3**5*11*73**4*M*N
    rational_classes=[['-1'],['2'],['3'],['5','73']]
    big_class=['pi3','pi11',str(M),'pi'+str(M),str(N),'pi'+str(N)]
    proposed=[sum(1<<ids[g] for g in row) for row in rational_classes+[big_class]]
    assert span(proposed)==groups[0]
    assert 3*11*M*N != isqrt(3*11*M*N)**2
    assert all(nonsquare(5604+569*r,p) for p,r in [(73,30),(73,43),(193,26),(244393,164247)])
    assert 119*5459-97*12*552==7093 and 119*552-12*5459==180
    for r in [1,3,5,7]:
        assert all((x+y*r)%8==3 for x,y in [(1891,192),(1891,-192),(119,-12),(5459,552)])
    for p,r,signs in [(3,1,(0,1)),(11,3,(1,1))]:
        assert (r*r-97)%p==0 and not nonsquare(73*(7093+180*r),p)
        assert (nonsquare(73,p),nonsquare((1891+192*r)*(119-12*r),p))==signs
    print('rank bound',5+5-2,'quartic class-group 2-torsion dimension',2,'S-class-group 2-torsion dimension',0)

def norm_sieve(p,factors):
    def value(poly,x):
        out=0
        for c in poly:
            out=(out*x+c)%p
        return out
    # Check the polynomial identity and that every quoted non-linear factor is irreducible.
    xx=(a*a-97*b*b,0,-2*a,0,1)
    for x in range(p):
        lhs=sum(c*x**j for j,c in enumerate(xx))%p
        rhs=1
        for f in factors:
            rhs*=value(f,x)
            if len(f)==3:
                assert value(f,x)
        assert lhs==rhs%p
    squares={i*i%p for i in range(p)}
    allowed=[]
    for f in factors:
        degree=len(f)-1
        allowed.append({q for q in squares if value(f,(k*q-u)%p)*k**degree%p in squares})
    assert not set.intersection(*allowed)
    return [sorted(x) for x in allowed]

def check_centers():
    # 2-adic embeddings of w0 and -w0 give beta^2 = 1,9 mod16.
    assert (P%16,(Q//73)%16,193%16)==(13,4,1)
    ss={j*j%16 for j in range(16)}
    assert all(any((d2-t)%16 not in ss for t in [1,9]) for d2 in ss)
    # Two simple Hensel inequalities for the even octic suffice for three residue classes at 3.
    for t,expected in [(1,(5,2)),(3,(9,3))]:
        z=k*t*t-u
        G=(z*z-a)**2-97*b*b
        dG=8*k*t*z*(z*z-a)
        assert (val(G,3),val(dG,3))==expected and expected[0]>2*expected[1]
    # Simple roots of the primitive quartic, followed by their beta^2 mod 11^2.
    values=[]
    for w in [24,45,76,97]:
        v=w*w-73*7093
        assert (v*v-97*(73*180)**2)%121==0 and 4*w*v%11!=0
        values.append((P+Q//73*w)*pow(193,-1,121)%121)
    assert values==[40,66,41,67]
    sq11={i*i%11 for i in range(11)}
    assert [d for d in range(11) if all((d*d-t)%11 in sq11 for t in values)]==[1,10]
    assert 2 not in sq11 and val(66,11)==1
    print('13,47 residue tests',norm_sieve(13,[(1,5,5),(1,-5,5)]),
        norm_sieve(47,[(1,8),(1,15),(1,-15),(1,-8)]))
    assert (-2*a)%193==76 and (a*a-97*b*b)%193==0 and nonsquare(-76,193)
    assert u%193==17 and (u*u+76)%193!=0 and val(k,193)==1
    assert 49**2<25*97 and 73*(7093*5+180*49)>5*804**2
    assert P+Q//73*804 > 193*3199**2
    forced=4*3*11*13*47*193
    assert forced==15565836
    print('denominator multiple',forced,'strict numerator bound',3199*forced)

if __name__=='__main__':
    check_descent()
    check_centers()
