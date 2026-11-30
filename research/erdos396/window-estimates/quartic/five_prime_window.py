"""Directed rational certificate for width four and beta=0.505907."""
from fractions import Fraction as F
from math import ceil,floor
import numpy as np

S=1<<34
B=F(505907,1000000)
H=64
TAU=F(8,2**H*(H+1))  # omitted total mass, h>=65


def logarithm(y,terms):
    z=(y-1)/(y+1); power=z; low=F(0)
    for j in range(terms):
        low+=2*power/(2*j+1);power*=z*z
    return low,low+2*power/((2*terms+1)*(1-z*z))


def piece(x,y,h,terms=13):
    a,b=logarithm(y/x,terms);w=F(4,2**(h-1))
    return floor(w*a*S),ceil(w*b*S)


base=[(0,0)]*(H+2)
for h in range(H,0,-1):
    a,b=piece(F(1,h+1),F(1,h),h)
    base[h]=(base[h+1][0]+a,base[h+1][1]+b)


def mass(x):
    if x<=F(1,H+1):return 0,0
    h=floor(1/x)
    a,b=piece(F(1,h+1),x,h,6)
    return (base[h+1][0]+a,base[h+1][1]+b)


def J(v):return v-v*v/2


def third(panels=1000):
    c=F(mass(F(1,3))[0],S); result=1-F(mass(B)[1],S)+c*c/2-c**3/6
    for start,end,k in ((F(1,3),F(1,2),2),(F(1,2),B,4)):
        width=(end-start)/panels; accum=0
        for j in range(panels):
            mid=start+(F(j)+F(1,2))*width
            v=F(mass((1-mid)/2)[0],S)
            assert 0<=v<F(1,2)
            accum+=floor(S*k*J(v)/mid)
        result+=width*F(accum,S)-500*(end-start)**3/(24*panels**2)
    return result


def fourth(bins=12000):
    # Positive fourth-order correction, including its fifth-order subtraction.
    last=floor(B*bins);weight=np.zeros(bins+1,dtype=np.int64)
    for h in range(1,H+1):
        left,right=F(1,h+1),F(1,h)
        for j in range(max(1,floor(left*bins)+1),min(last,ceil(right*bins))+1):
            x=max(left,F(j-1,bins));y=min(right,F(j,bins))
            if x<y:weight[j]+=piece(x,y,h,2)[0]
    upto=bins//3+2
    # J is increasing on this range. All products use Python integer arithmetic here.
    cumulative=0;jgrid=np.zeros(upto+1,dtype=np.int64)
    for j in range(1,upto+1):
        cumulative+=int(weight[j]);assert cumulative<S//2
        jgrid[j]=cumulative-ceil(F(cumulative*cumulative,2*S))
    c=np.arange(bins+1,dtype=np.int64);integ=np.zeros(bins+1,dtype=np.int64)
    out=0
    assert int(max(weight))*S<2**63
    for q in range(1,upto):
        hi=min(last,bins-2*q)
        if q<hi:
            # Floor before summation so that both products and their sum fit int64.
            inner=(weight[q+1:hi+1]*integ[bins-hi-q:bins-2*q][::-1])//S
            assert hi*S<2**63
            out+=int(weight[q])*int(inner.sum())//S
        max_s=np.maximum(0,np.minimum(q-1,(c-q)//2))
        integ+=weight[q]*jgrid[max_s]//S
        assert int(integ.max())<=S
    return F(out,S)


if __name__=='__main__':
    low3=third();gain=fourth();total=low3+gain-TAU
    print('cubic lower',float(low3),'fourth correction lower',float(gain))
    print('beta',B,'verified lower',float(total))
    assert total > F(258161, 10**11)
