# Two quadratic substitutions in the three-row cubic construction

Write \(f(m)=m^3-49m\), \(n=f(m)/120-2\), and \(C_j=\binom{2j}{j}\). The rows are \(q_i=n+i\), \(1\le i\le4\). The earlier construction used \(m\equiv83\pmod{120}\). Its first three rows split into nine linear factors, and its fourth row has irreducible numerator \(f(m)+240\). Here are two different sequences of values of \(m\). Proportions are relative to \(X<a\le2X\) on the specified progression as \(X\to\infty\). Put \(Y(a)=a\log a/\log\log a\). [Original cubic and nine-factor proof](CubicThree.md) · [Moving-root calculation](MovingCubicRoots.md)

1. Take \(a\equiv13\pmod{120\cdot24^3}\) and \(m=(13a^2-205)/24\). More than **76.746859%** in the lower limit satisfy the exact three-row square \(((n+3)!)^2\mid(2n)!\). More than **75.888904%** satisfy that square and also pass the four-row test at every \(p\le Y(a)\). The only possible remaining failures are prime factors of the specified sixth-degree polynomial \(120\cdot24^3q_4\).
2. Take \(a\equiv26788814\pmod{1294133760}\) and \(m=(a^2-204580)/22752\). More than **72.909657%** pass the four-row test at every \(p\le Y(a)\) and every \(p>(\kappa+\epsilon)a^{5/2}\), for each fixed \(\epsilon>0\), with \(\kappa<0.000003124\) as computed below. All sufficiently large parameters on the progression pass at the high end. Seven of the nine factors of the first three rows can cause no failure above \(Y(a)\).

Both progressions give infinitely many distinct positive starts. Each small-prime calculation includes the full exponents of the row factors. The remaining primes in the fourth row of the first construction, or the middle range of the second, are still required for width four.

## The complete three-row result on the first sequence

In both families \(m\equiv83\pmod{120}\). The roots of the first three numerators, grouped by row, are \((-5,-3,8),(-7,0,7),(-8,3,5)\). A prime \(p>8\) dividing \(q_i\) hits only that row. The central-binomial recurrence gives \(v_p(C_n)=v_p(q_i)+v_p(C_{q_i})\), so its full square demand is equivalent to \(v_p(q_i)\le v_p(C_{q_i})\).

For a root \(r\) in the list, put \(m=r+pk\). Then
\[
 \frac{q_i}{p^2}=
 \frac{k^2(m+2r)}{120}+
 \frac{(3r^2-49)k}{120p}.
\]
At \(p>Y(a)\) the last term tends uniformly to zero since \(m=O(a^2)\). Its sign is fixed for large \(a\). The finite test using \(k\equiv(83-r)p^{-1}\pmod{120}\) puts the fractional part in the upper half for all reduced prime classes at seven of the nine roots. This accounts for the one required carry since \(p^2>m+8\) and the root differences are fixed. The two other roots are \(-8,5\). In the first family, \(m+8=13(a-1)(a+1)/24\) and \(m-5=13(a-5)(a+5)/24\). All prime divisors there are \(O(a)\). Thus the complete triple follows whenever the primes up to \(Y(a)\) pass.

## A simultaneous high-prime guarantee in the second sequence

Write \(c=22752,\ d=204580,\ H=120c^3\) and
\[
 U=a^3+1034a^2+227708a-23376680,\qquad
 V=a^3-1034a^2+227708a+23376680.
\]
Then \(Hq_4=UV\). The identity comes from the cubic field with \(\alpha^3-49\alpha+240=0\). For rational \(s\), the element \(2\alpha^2+2s\alpha-(s^2+49)\) has square \(d_s+c_s\alpha\), where \(c_s=-4(s^3-49s+240)\) and \(d_s=(s^2+49)^2-1920s\). Taking norms after subtracting the element from \(a\), and then adding it, gives the two cubic factors. Here \(s=-19\). The computation below checks the resulting identity directly.

For the specified residue of \(a\), put \(M=1294133760\), \(G=M/10\). We have \(M\mid U,\ G\mid V,\ \gcd(V/G,10)=1,\ M^2=1185H,\ 20G^2=237H\). These follow at the base residue and persist on the progression. In particular, if \(p\nmid H\) divides \(U\), then \((U/p)^2/H\) is integral. If it divides \(V\), then \((V/p)^2/H\) has fractional part \(13/20\) or \(17/20\), since the unit squares modulo 20 are 1 and 9.

Put \(\Delta=U-V\), positive for large \(a\). If \(p\mid U\), the actual \(q_4/p^2\) lies below \((U/p)^2/H\) by \(U\Delta/(Hp^2)\). If \(p\mid V\), the actual value lies above \((V/p)^2/H\) by \(V\Delta/(Hp^2)\). Thus
\[
                 20U\Delta<3Hp^2
\]
places the fractional part of \(q_4/p^2\) in its upper half in both cases. This gives a carry at level two and itself rules out \(p^2\mid q_4\). Hence the required ordinary and square valuations both pass. Since \(U\Delta\sim2068a^5\), the displayed high cutoff holds with \(\kappa=\sqrt{41360/(3H)}\). All factors of the first three rows are \(O(a^2)\). Lean checks the two integer inequalities giving this carry, the cubic product identity, and the passage to the central-binomial valuation in this range. [Lean certificate](SexticPhases.lean)

## The proportions

In the first family take \(P=(13a^2-205)^3-49\cdot24^2(13a^2-205)\), \(H=120\cdot24^3\). In the second take \(P=(a^2-d)^3-49c^2(a^2-d)\) with \(H\) as above. The four row numerators are \(P+iH\), \(i=-1,0,1,2\). The complete-block calculation for polynomial root progressions applies to either fixed parameter class. A fixed exceptional prime fails on a density-zero set by the local nonconstant polynomial map. Away from the fixed exceptional primes, in \(p\le X\) repeated hits contribute \(O(1/P_0)+o(1)\) beyond a fixed lower cutoff \(P_0\), by simple root lifting. It costs \(o(1)\) in normalized incidence to extend from \(p\le X\) to \(p\le Y(a)\): the reciprocal-prime mass tends to zero there and \(\pi(Y(2X))/X=o(1)\). [Full proof of the polynomial digit estimate and threshold rule](SevenSites.md) · [Moving-root exponential-sum proof](MovingCubicRoots.md)

For each irreducible factor reduce the first five Taylor coefficients \(P^{(j)}/j!\) modulo that factor. Write D for a nonconstant remainder and C for a nonzero constant. In the band \(x=\log p/\log X,\ h=\lfloor6/x\rfloor\), the levels from 7 through \(h\) move uniformly. Among the levels \(j+1\) for \(1\le j\le5\), retain each D and also each C with \(x<j/(j+1)\). If \(u\) such levels are retained, their joint calculation bounds the failing fraction by \(2^{-(h-6+u)}\). Its integral uses the prime-root measure \(dx/x\). In a linear branch the remaining \(5-u\) frozen digits have explicitly computable residue classes modulo \(H\). The Fourier estimate in the cited proof is uniform on each fixed unit class, so their surviving fraction multiplies the bound.

The first triple has seven DCDCD quadratics and four linear factors rooted at \(1,-1,5,-5\). The fourth row is irreducible of type DDDDD. The second family has nine DCDCD quadratics and two DDDDD cubics for all four rows. The one-factor upper bounds from the integrals are \(0.028193814\) and \(0.008579552\), respectively. For the four linear factors together the bound is \(0.035174714\). For example the successive surviving fractions for the root \(-1\), on imposing one through five frozen digits, are \(1/2,1/4,1/8,19/288,19/576\). At root \(1\) the first frozen digit eliminates every unit class. Subtracting the complete upper sums from one gives the lower bounds above. The verifier factors the rows over the rationals, computes the derivative remainders and all unit classes, and bounds each logarithmic integral using rational arithmetic. [Exact verifier](sextic_four.py)
