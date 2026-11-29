"""Exact unit-class counts for the two- and three-offset quadratic families."""
from fractions import Fraction
from math import gcd


def table(modulus, residue, signed_roots):
    units = [s for s in range(modulus) if gcd(s, modulus)==1]
    result = []
    for c in signed_roots:
        count = 0
        for s in units:
            quotient_residue = (residue+c)*pow(s,-1,modulus)%modulus
            square = quotient_residue**2%modulus
            if 0<2*square<modulus or square==0 and c<0 or 2*square==modulus and c>0:
                count += 1
        result.append(Fraction(count,len(units)))
    return result

if __name__ == '__main__':
    roots=(1,-1,29,-29,41,-41)
    values=table(840,391,roots)
    assert 391**2 % 840 == 1
    assert all((2521-c*c)//840 in (1,2,3) and (2521-c*c)%840==0 for c in roots)
    assert values==[0,Fraction(1,3),0,Fraction(1,3),Fraction(1,6),0]
    print(list(zip(roots,values)),sum(values))
    extra=table(840,391,(71,-71))
    assert extra==[Fraction(1,2),Fraction(1,3)]
    print('additional split, mean adverse count',sum(extra))
    five_roots=(13,43,83,97,113)
    offsets=[(r*r-169)//840 for r in five_roots]
    assert offsets==[0,2,8,11,15]
    assert 307**2%840==169 and all(r*r%840==169 for r in five_roots)
    five_costs=[sum(table(840,307,(r,-r))) for r in five_roots]
    assert five_costs==[Fraction(5,6),Fraction(1,6),Fraction(1,3),Fraction(2,3),Fraction(1,3)]
    assert sum(five_costs)==Fraction(7,3)
    print('4-of-5 offsets, costs',list(zip(offsets,five_costs)))
    def loglo(t,terms=6):
        w=(t-1)/(t+1)
        return sum(2*w**(2*k+1)/(2*k+1) for k in range(terms))
    Glo=loglo(Fraction(3))/2
    Slo=sum(Fraction(1,2**(j-1))*loglo(Fraction(j+1,j)) for j in range(4,18))
    assert Glo>Fraction(549,1000) and Slo>Fraction(47,1000)
    def loghi(t,terms=8):
        w=(t-1)/(t+1)
        return loglo(t,terms)+2*w**(2*terms+1)/((2*terms+1)*(1-w*w))
    Ghi=loghi(Fraction(3))/2
    Shi=sum(Fraction(1,2**(j-1))*loghi(Fraction(j+1,j)) for j in range(4,25))+Fraction(1,25*2**23)
    E=5-sum(five_costs)*Ghi-10*Shi
    assert E>Fraction(32396,10000)
    print('expectation > 3.2396; dyadic lower density of 4-of-5 > .1198; a fixed 4-subset has upper density > .04792')
