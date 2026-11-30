"""Frozen carry residue tables on the eight-linear cubic lifted to a sextic."""
from math import gcd
import numpy as np


D=6480
# (fiber, linear, constant, A, B, C, E, field D=40)
# numerator Q_i=f^3+(Ax+B)f²+(Cx+E)f
BRANCHES=[
 (0,-6,-10,18,18,-216,720,False), (0,6,-10,-18,18,216,720,False),
 (1,0,-70,0,90,0,1584,False), (1,0,-46,0,18,0,-1008,False),
 (2,0,-40,0,0,0,-1116,True), (2,-6,-22,18,54,216,1584,False),
 (2,6,-22,-18,54,-216,1584,False), (3,0,-76,0,108,0,2772,False),
 (3,0,-34,0,-18,0,-1008,False), (3,0,-10,0,-90,0,1584,True),
]


def adverse(r,sgn):
    return ((r>0)&(2*r<D))|((r==0)&(sgn>=0))|((2*r==D)&(sgn<0))


def rows():
    units=np.array([p for p in range(D) if gcd(p,D)==1],dtype=np.int64)
    inv=np.array([pow(int(p),-1,D) for p in units])
    split=np.array([(((-1) if int(p)%8 in (3,5) else 1)
                     *((-1) if int(p)%5 in (2,3) else 1))==1 for p in units])
    for x in range(D):
        numerator=x**6-120*x**4+3684*x*x-6400
        assert (numerator%D==0)==(x%6 in (2,4))
        if x%6 not in (2,4):continue
        upper=[];middle=[];unnormalized=[]
        for i,g,h,A,B,C,E,field in BRANCHES:
            f=x*x+g*x+h
            assert (f**3+(A*x+B)*f**2+(C*x+E)*f
                    ==x**6-120*x**4+3684*x*x-6400-D*i)
            b=(f*inv)%D
            b2=b*b%D
            b3=b*b2%D
            r2=(units*b3+(A*x+B)*b2)%D
            neg2=adverse(r2,C if C else E)
            neg3=adverse(b3,A or B or C or E)
            permitted=split if field else np.ones(len(units),dtype=bool)
            den=int(np.count_nonzero(permitted))
            up=int(np.count_nonzero(neg2&neg3&permitted))
            mid=int(np.count_nonzero(neg2&(neg3 if not A else True)&permitted))
            upper.append(up*len(units)//den)
            middle.append(mid*len(units)//den)
            unnormalized.append((up,mid,den))
        yield x,upper,middle,unnormalized


if __name__=='__main__':
    data=list(rows())
    table={r[0]:r for r in data}
    assert table[44][2]==[0,0,432,0,432,0,0,864,432,432]
    assert table[40][2]==[0,0,0,0,0,0,864,864,432,864]
    assert table[40][1]==[0,0,0,0,0,0,432,864,432,864]
    for phase in (1,2):
        assert min(sum(bool(v) for v in row[phase]) for row in data)==4
        assert min(sum(row[phase]) for row in data)==2592
    for it in (1,2):
        best=min(data,key=lambda r:(sum(v!=0 for v in r[it]),sum(r[it]),r[0]))
        best_sum=min(data,key=lambda r:(sum(r[it]),sum(v!=0 for v in r[it]),r[0]))
        print('by number:',it,best[0],best[it],sum(best[it]))
        print('by mean:',it,best_sum[0],best_sum[it],sum(best_sum[it]))
        print('row minima',[min(r[it][j] for r in data) for j in range(10)])
