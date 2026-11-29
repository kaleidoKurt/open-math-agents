"""Show that the full 2-descent image of any fixed-193 square center is trivial."""
from itertools import product
from pathlib import Path
from runpy import run_path

full=run_path(str(Path(__file__).with_name('full_descent_certificate.py')))
base=full['base']
k,u,Q,wa,wb=(full[key] for key in ('k','u','Q','wa','wb'))
val,qclass,nonsquare=base['val'],base['qclass'],base['nonsquare']

def combinations(gens):
    result=[0]
    for v in gens:
        result += [x^v for x in result]
    return result

def combine(mask,values):
    out=0
    for i,v in enumerate(values):
        if mask>>i&1:
            out^=v
    return out

def finite_profiles(p,roots,glob,candidates):
    assert len(set(r%p for r in roots))==4
    assert all(((r*r-wa)**2-97*wb*wb)%p==0 for r in roots)
    images=[]
    for ai,bi,ci,di in glob:
        v=0
        for j,w in enumerate(roots):
            r=(w*w-wa)*pow(wb,-1,p)%p
            value=(ai+bi*r+(ci+di*r)*w)%p
            assert value   # all listed absolute norms are S-supported
            v |= nonsquare(value,p)<<j
        images.append(v)
    allowed={0}   # A pole of v has trivial Kummer image at a good odd prime.
    for d in range(p):
        local=[]
        for w in roots:
            z=k*(k*d*d-u-Q*w)%p
            local.append([nonsquare(z,p)] if z else [0,1])
        for t in product(*local):
            allowed.add(sum(v<<i for i,v in enumerate(t)))
    return [z for z in candidates if combine(z,images) in allowed]

def possible_q(z,p,e):
    mod=p**e;z%=mod
    if not z:return range(8 if p==2 else 4)
    v=val(z,p)
    if p!=2:return [qclass(z,p)]
    unit=z//p**v
    return [qclass(2**v*j,p) for j in (1,3,5,7) if (j-unit)%2**min(3,e-v)==0]

def possible_unram(x,y,rad,p,e):
    mod=p**e;x%=mod;y%=mod
    if not x and not y:return range(4)
    v=min(val(x,p) if x else e,val(y,p) if y else e)
    a,b=x//p**v,y//p**v
    return [v%2+2*nonsquare(a*a-rad*b*b,p)]

def residue_profiles(p,e,glob,candidates):
    mod=p**e;bits=3 if p==2 else 2
    if p==7:
        a,b=full['lift_over_l'](7,e)
    else:
        r=base['local_root'](p,e+6)
        if p==2:
            roots=[]
            for s in [1,-1]:
                w=full['lift_w'](wa+s*wb*r,2,e+2,1)
                roots.extend([w,-w])
        else:
            assert p==79
            rad=wa+wb*r
            assert nonsquare(rad,p)
            w=full['lift_w'](wa-wb*r,p,e+1,36)
    localglobal=[full['packed'](z,p)[0] for z in glob]
    actual=set()
    for pole in (False,True):
        for t in range(0,mod,p if pole else 1):
            # k(x-Q*w0) on v=t or v=1/t, using square denominator t^2 in the pole chart.
            x=k*(k-u*t*t if pole else k*t*t-u); y=-k*Q*(t*t if pole else 1)
            if p==2:
                groups=[possible_q(x+y*z,p,e) for z in roots]
            elif p==7:
                groups=[possible_unram(x+s*y*a,s*y*b,97,p,e) for s in [1,-1]]
            else:
                groups=[possible_unram(x,y,rad,p,e),possible_q(x+y*w,p,e),possible_q(x-y*w,p,e)]
            for pr in product(*groups):
                actual.add(sum(v<<(i*bits) for i,v in enumerate(pr)))
    return [z for z in candidates if combine(z,localglobal) in actual]

def check():
    glob,selmer_basis=full['check']()
    normbits=[]
    for v in glob:
        n=full['absolute_norm'](v)
        sig=int(n<0)
        for i,p in enumerate(base['S'],start=1):
            sig|=(val(n,p)%2)<<i
        normbits.append(sig)
    candidates=[z for z in combinations(selmer_basis) if not combine(z,normbits)]
    assert len(candidates)==64
    print('square norm',len(candidates))
    for p,e,wroots,count in [(2,10,None,12),(31,1,[-2,-9,9,2],8),(47,1,[-18,-19,19,18],4),
                             (7,2,None,2),(79,2,None,1)]:
        if wroots is None:
            candidates=residue_profiles(p,e,glob,candidates)
        else:
            candidates=finite_profiles(p,wroots,glob,candidates)
        assert len(candidates)==count
        print('after prime',p,'surviving global classes',len(candidates))
    assert candidates==[0]
    assert 4*13*47*193==471692 and 471692*3199==1508942708
    print('every rational center has trivial full 2-class and denominator divisible by 471692')

if __name__=='__main__':
    check()
