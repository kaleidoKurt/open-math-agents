"""Construct one exponent and verify the actual congruences without expanding 2^n."""
from math import comb


def valuation(a,p):
    assert a
    v=0
    while a%p==0:
        a//=p
        v+=1
    return v


def central_at(k,G,V,m):
    return pow((1+pow(2,V*k,m))%m,G,m)


def prescribe(G,V,p):
    s=valuation(2**V-1,p)+valuation(G,p)
    unit=pow(2,G,p**s)
    r=next(unit-i*p**s for i in range(2,7)
           if -5*p**s<=unit-i*p**s<=-2*p**s and (unit-i*p**s)%2)
    k=0
    step=1
    for j in range(1,s+10):
        modulus=p**(s+j)
        solutions=[k+l*step for l in range(p)
                   if central_at(k+l*step,G,V,modulus)==r%modulus]
        assert len(solutions)==1
        k=solutions[0]
        step*=p
    return k,step,r,2*s+9


def partial_kummer(n_mod,p,jmax):
    return sum(2*(n_mod%p**j)>=p**j for j in range(1,jmax+1))


if __name__=="__main__":
    # A smaller odd exponent permits direct popcounts on both sides of each cutoff.
    small_g = 15
    population = sum(comb(small_g, j).bit_count() for j in range(1, small_g+1))
    for small_n in range(small_g, population+4):
        power = (1+2**small_n)**small_g
        half = (power-1)//2
        for product, ordinary, square, limit1, limit2 in (
            (half*(half+1), half+1, half-1, population+2, population),
            ((power-1)*power*(power+1), power+1, power-2, population, population-3),
        ):
            demand = valuation(product, 2)
            assert (ordinary.bit_count() >= demand) == (small_n <= limit1)
            assert (square.bit_count() >= 2*demand) == (small_n <= limit2)

    t,V=64,660
    G=165**t
    crt,modulus=0,1
    rows={}
    for p in [3,7,11]:
        k,step,r,jmax=prescribe(G,V,p)
        crt+=modulus*((k-crt)*pow(modulus,-1,step)%step)
        modulus*=step
        rows[p]=(r,jmax)
    first=(G+V-1)//V
    n=V*(crt+max(0,(first-crt+modulus-1)//modulus)*modulus)
    assert G<=n<=2*G-5 and n%V==0 and V%165==0
    assert (1+pow(2,n,5))%5==2 and pow(2,G,5) in [2,3]
    print("t",t,"G",G,"n",n,sep="\n")
    expected = {3: (65, [74,76], [138,140]), 7: (1, [9,10], [10,11]),
                11: (65, [75,75], [140,140])}
    for p,(r,jmax) in rows.items():
        m=p**jmax
        Z=central_at(n//V,G,V,m)
        assert Z==r%m and Z%p!=0
        v=valuation(r-1,p)+valuation(r+1,p)
        assert v<jmax
        ordinary=[partial_kummer(Z+1,p,jmax),partial_kummer((Z+1)*pow(2,-1,m),p,jmax)]
        square=[partial_kummer(Z-2,p,jmax),partial_kummer((Z-3)*pow(2,-1,m),p,jmax)]
        assert min(ordinary)>=v and min(square)>=2*v
        assert (v, ordinary, square) == expected[p]
        print(p,v,jmax,ordinary,square)
    # For l=n/165 the bound (2^l+1)^80 < 2^(165*l/2) holds if 160<5*l.
    assert 160<5*(n//165) and all((1+pow(2,n,p))%p for p in [3,5,11])
