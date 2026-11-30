"""Force prime powers in W-step of simultaneous triads; squared-product relaxation."""
from collections import defaultdict
from itertools import combinations_with_replacement

def local(p,e,k):
    mod=p**e
    squares=sorted({a*a%mod for a in range(mod)})
    pool=defaultdict(set)
    for a,b,c in combinations_with_replacement(squares,3):
        pool[( (a+b+c)%mod, a*b*c%mod)].add((a*b+b*c+c*a)%mod)
    ans=e
    for W in pool.values():
        for x in W:
            for y in W:
                d=(y-x)%mod
                if d and all((x+j*d)%mod in W for j in range(2,k)):
                    i=0
                    while d%p==0: i+=1;d//=p
                    ans=min(ans,i)
    return ans

if __name__=='__main__':
    for p,es in [(2,range(2,11)),(3,range(1,7)),(5,range(1,5)),(7,range(1,4)),(11,range(1,3)),(13,range(1,3))]:
        for e in es:
            print(p,e,local(p,e,4),flush=True)
