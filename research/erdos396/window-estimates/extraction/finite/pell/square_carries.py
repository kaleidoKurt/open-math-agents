"""Independently test both Pell-square formulas by factorial valuations."""
from math import gcd, isqrt


def order(n,p):
    value=0
    while n:
        n//=p
        value+=n
    return value


def carries(n,p):
    return order(2*n,p)-2*order(n,p)


def primes(limit):
    for p in range(11,limit+1,2):
        if all(p%d for d in range(3,isqrt(p)+1,2)):
            yield p


def main():
    counts=[0,0]
    for p in primes(5000):
        for a in range(1,5):
            q=p**(2*a)
            for t in range(1,12):
                if 392*t*t<p:
                    x=q*(196*t*t+q*4704*t**4)
                    assert carries(x,p)==carries(x+2,p)<=1<2*a
                    counts[0]+=1
                if gcd(t,6)==1 and 49*t*t<p:
                    upper=(49*t**4-1)//6
                    x=q*(49*t*t*(q*t*t-1)//6)
                    actual=carries(x,p)
                    assert actual==carries(x+2,p)==a*(p%6==5)+carries(upper,p)
                    assert (actual>=2*a)==(a==1 and p%6==5 and 2*(upper%p)>=p)
                    counts[1]+=1
    seen=[]
    u,w=1,0
    for r in range(1,15):
        u,w=5*u+24*w,u+5*w
        x=7*(2*u*u-1)
        n=(x*x-1)//24
        assert u*u-24*w*w==1 and n-2==(14*u*w)**2
        for p in primes(100_000):
            for label,z,c in (('U',u,49),('W',w,392)):
                if z%p: continue
                t,a=z,0
                while t%p==0:
                    t//=p
                    a+=1
                if p<=c*t*t: continue
                k=carries(n,p)
                if label=='W':
                    assert k<=1
                else:
                    assert k==a*(p%6==5)+carries((49*t**4-1)//6,p)
                seen.append((r,label,p,a,k))
    print("Independent quotient checks for W and U",counts)
    print("Small orbit matches (r, parameter, p, exponent, supply)",seen)


if __name__=="__main__":
    main()
