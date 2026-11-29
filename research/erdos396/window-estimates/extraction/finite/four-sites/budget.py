from math import gcd,isqrt,lcm
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path
from sys import path
prior=Path(__file__).resolve().parent
path.insert(0,str(prior))
import land_s108 as base
from vary import frac_fails
Q=3456
base.B=-109
base.Q=Q
rts=(5,-5,7,-7,11,-11,13,-13)
base.cumulative_frozen=lru_cache(None)(base.cumulative_frozen)
weights=[base.linear_allowance([int(i==j) for i in range(4)]) for j in range(4)]
def table(a):
 m=(a*a-109)//12
 if (a*a-109)%12 or (m*m-73)%24:return
 high=[frac_fails(f%24,24,sgn) for f,sgn in ((m+1,-1),(m-7,1),(m+6+a,-1),(m+6-a,1))]
 if any(high):return
 rows=[base.cumulative_frozen(a,r) for r in rts]
 cols=[8]+[sum(rr[i] for rr in rows) for i in range(3)]
 cost=sum(x*y for x,y in zip(cols,weights))
 return cost,cols,rows,m%24
def audit(s,a,rts,old):
 Q=24*(2*s)**2
 base.B=-s*s-73
 base.Q=Q
 base.cumulative_frozen.cache_clear()
 rows=[base.cumulative_frozen(a,r) for r in rts]
 cols=[len(rts)]+[sum(rr[i] for rr in rows) for i in range(3)]
 cost=sum(x*y for x,y in zip(cols,weights))
 quad=(2+2*old)*base.cost_bounds(F(1,4))[1]-old*base.cost_bounds(F(1,6))[0]
 return cost,quad,1-cost-quad,cols

if __name__=='__main__':
 for s,a,rr,k,ref in [(2,19,(9,-9,7,-7),4,65506),(6,23,rts,2,33624)]:
  cl,cq,mrg,cs=audit(s,a,rr,k)
  assert mrg>F(ref,10**6)
  print(s,a,cs,float(cl),float(cq),float(mrg))
