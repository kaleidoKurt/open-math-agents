"""Local obstruction to equally spaced split fibers of a monic quartic.
For every odd prime p>3 in the examined range, enumerate affine-normalized
depressed quartics mod p. Multiplicities of roots are included exactly.
"""
from math import prod

def reps(p,e):
    units=set(range(1,p))
    powers={pow(x,e,p) for x in units}
    out=[]
    while units:
        a=min(units)
        out.append(a)
        units.difference_update((v*a)%p for v in powers)
    return out

def witness(p,length,nonzero_linear=False):
    # t -> v*t; divide polynomial by v^4. This preserves AP split fibers.
    choices=[] if nonzero_linear else [(a,0) for a in [0,*reps(p,2)]]
    choices.extend((a,b) for b in reps(p,3) for a in range(p))
    for a,b in choices:
        count=[0]*p
        for x in range(p):
            y=((x*x+a)*x*x+b*x)%p
            mult=1
            if (4*x**3+2*a*x+b)%p==0:
                mult=2
                if (6*x*x+a)%p==0:
                    mult=3 if x else 4
            count[y]+=mult
        good=[v for v,r in enumerate(count) if r==4]
        if len(good)<length:continue
        points=set(good)
        for v in good:
            for w in good:
                if w!=v and all((v+j*(w-v))%p in points for j in range(2,length)):
                    return a,b,v,(w-v)%p

if __name__=='__main__':
    for k in (3,4):
        bad=[]
        for p in range(5,251,2):
            if any(p%d==0 for d in range(3,int(p**.5)+1,2)): continue
            z=witness(p,k)
            if z is None:bad.append(p)
        print(k,bad,prod(bad))
