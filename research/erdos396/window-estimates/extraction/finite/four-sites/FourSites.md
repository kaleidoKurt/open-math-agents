# Four consecutive sites from primitive square progressions

Write \(G(n)\) for \(n\mid\binom{2n}{n}\). Two quartic families reduce four consecutive tests to one site and at most two primes in a single size range. Neither family currently proves infinitely many full runs. The calculation extends [Johan Land’s three-term construction](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex) and the earlier [six-linear analysis](LandSixLinear.md).

## The stronger first-moment bound

Take \(a\equiv19\pmod{384}\), \(X<a\le2X\), \(m=(a^2-77)/4\), and \(N=(m^2-73)/24\). The four sites \(N,N+1,N+2,N+3\) have numerators \(m^2-D_i\), where \(D_i=73,49,25,1\). The six old signed factors are \(m\pm1,m\pm5,m\pm7\). The two identities \(4(m-1)=(a-9)(a+9)\) and \(4(m+7)=(a-7)(a+7)\) split four linear factors. At the additional site put \(F_\pm=m+2\pm a\). Their product is \(24N\).

For \(p>3\), every unit square is 1 modulo 24. If \(p\mid m+c\), write \(m+c=bp\). The exact phase at its own site is
\[
 \frac{m^2-c^2}{24p^2}=\frac{b^2-2cb/p}{24}.
\]
For the four irreducible old signs \(c=1,5,-5,-7\), the residues of \(b^2\) modulo 24 are respectively \(0,16,12,16\). At 0 the perturbation is negative, and at 12 it is positive. For \(p>4X\) its absolute size before division by 24 is below 1 for all sufficiently large \(X\). The other signs split into linear factors of size below \(4X\). All three old sites therefore pass at every \(p>4X\). In this range the prime occurs only once, since the relevant factor is smaller than \(p^2\) and distinct factors have bounded common divisors.

For \(F_\pm=bp\) the exact phase at \(N\) is \((b^2\mp2ab/p)/24\). The baselines are respectively \(16,12\). When \(p^2\ge a^3\), the perturbation is smaller than one since \(2aF_+<a^3\) for the selected progression. Both second digits force a carry. Both factors are less than \(p^2\), and no such prime divides both. Therefore the only unexplained primes are
\[
                 4X<p<a^{3/2},\qquad p\mid F_+F_-.
\]
Each factor has at most one such prime. The pinned Mathlib module [FourSiteCarry.lean](FourSiteCarry.lean) verifies the large-prime calculation at the actual quartic site.

The original quartic root-progression estimates apply on this fixed class. For transparency, the denominator is \(Q=384\), the quartic numerator is \((a^2-77)^2-16D_i\), and the linear roots are \(9,-9,7,-7\). The first three cumulative frozen-level failure sums are \(3,2,3/2\) (the unconditioned sum is 4). At each old irreducible \(a^2-d_c\) the three relevant Taylor coefficients reduce to \(-16cR,6d_c-154,4R\) at root \(R\), with \(d_c=77-4c\). The middle number is nonzero. At each new quadratic \(a^2+u a-69\), \(u=\pm4\), the first coefficient reduces to \(4(8R-69u)\), the second is \(-6uR+260\), and the third is \(4R\). Thus all three are nonconstant on a new quadratic. All irreducible factors are distinct, with nonzero resultants. This verifies the algebraic hypotheses for the existing derivative and root-count estimates. A fixed number of constant-factor endpoint bands around \(X\) have failure mass \(o(1)\) by two roots per prime and the prime number theorem. Fixed-prime and repeated-prime losses are controlled as in the cited proof. [Root-progression argument](LandQuadraticRange.md)

Let \(T(c)=\int_0^c2^{1-\lfloor1/z\rfloor}\,dz/z\). The four linear factors cost less than 0.490137. The six irreducible quadratics through \(X\) cost at most \(2T(1/4)+4(2T(1/4)-T(1/6))<0.444358\). Using the unrounded enclosures gives a lower limiting relative parameter proportion exceeding **0.065506** with all three old sites fully successful and the fourth passing outside the displayed band. A sufficient remaining estimate is a summed upper limiting mean of deficient primes inside that band below 0.065506. The finite arithmetic of the outward bounds is replayed in [budget.py](budget.py). The analytic inputs are conventional proofs, not formal Lean assumptions silently discharged.

At \(a=787\), all four sites beginning at \(N=998756719\) succeed. At \(a=3859\), the only deficit is \(p=49037\) at \(N=577515172847\), with demand one and supply zero. It lies strictly between \(4a\) and \(a^{3/2}\). Thus the remaining range cannot simply be removed from every parameter. [Exact replay](examples.py)

The other surviving center is \(s=6,D=73\), \(a\equiv23\pmod{3456}\), \(m=(a^2-109)/12\). Its split signs are \(-1,5,-5,7\), giving eight linear factors. The corresponding linear cumulative sums are \(8,5,7/2,2\). The four quadratic factors cost at most \(6T(1/4)-2T(1/6)\). The resulting surplus is greater than 0.033624 and its only unresolved factors are \(m+6\pm a\) at the fourth site. Both centers give zero adverse unit classes in the frozen second-carry ranges. Even under the favorable comparison model in which all low quadratic digits are independent and the two middle-range prime incidences have weights \(dp/(p\log p)\), the summed first moment at the better center is about 1.0390. Its high contribution would be \(2(\tfrac14\log(4/3)+\tfrac12\log(9/8))\). This is a model diagnostic, not an incidence bound.

## Which rational centers can clear every top prime class?

Scale away a common divisor from the three roots and order them by magnitude. A primitive triple of nonzero increasing squares in arithmetic progression is
\[
 (r_1,r_2,r_3)=(|x^2-2xy-y^2|,x^2+y^2,x^2+2xy-y^2),\qquad
 H=4xy(x^2-y^2),
\]
where \(x>y>0\) are coprime of opposite parity. This follows by applying the primitive Pythagorean parametrization to \(((r_3+r_1)/2,(r_3-r_1)/2,r_2)\). In particular \(24\mid H\). Take either adjoining discriminant \(D=r_1^2-H\) or \(D=r_3^2+H\). In both cases \(D\equiv1\pmod8\) and it is nonsquare by the four-squares theorem. The pair of new quadratics splits over the same quadratic field with odd discriminant conductor.

For a reduced positive rational center \(s=u/v\), the relation \(A^2=u^2+Dv^2+2uvm\) has integral \(A\) whenever \(a=A/v\) and \(m\) describe an integer parameter. Write \(G_\pm=vm+u\pm A\). Then \(G_+G_-=v^2(m^2-D)\) and the frozen phase numerator is the square of \(G_\pm p^{-1}\) modulo \(Hv^2\). A vanishing class at the boundary receives its signed perturbation, and the two signs have opposite signs of perturbation.

* If an odd prime \(\ell\) divides \(v\), then \(A\equiv\pm u\pmod\ell\) and one of \(G_\pm\) is a unit at \(\ell\). For this factor the reduced phase denominator \(h=Hv^2/\gcd(Hv^2,G_\pm^2)\) is divisible by \(\ell^2\). For the inverse prime class select \(1+t h/\ell\pmod h\). Squaring gives \(1+2t h/\ell\), so after multiplying by the coprime reduced numerator and dividing by \(h\) the phases are \(\ell\) equally spaced points. One lies strictly inside \((0,1/2)\). The inverse classes equal 1 at all odd conductor primes dividing \(h\), except possibly \(\ell\) where they still equal 1 modulo \(\ell\). CRT sets the remaining conductor primes to 1. The classes therefore contain split primes by Dirichlet.
* If \(2^e\parallel v\) with \(e\ge1\), then \(u,A\) are odd and the smaller 2-adic order of \(G_+,G_-\) is exactly one. For that sign the reduced denominator has 2-adic order \(h_2=v_2(H)+2e-2\). When \(h_2\ge4\), the inverse classes \(1\) and \(1+h/4\) differ in square by \(h/2\pmod h\). The reduced numerator is odd. One of the two phases lies strictly between 0 and 1/2, since neither baseline is a boundary for this denominator. The conductor is odd, so both classes can again be extended to split primes.

Consequently complete frozen-digit protection of the two new factors requires \(v=1\), or \(v=2\) and \(v_2(H)=3\). This obstruction concerns compatible local prime classes. Their occurrence as top prime divisors along a specific parameter progression would require a separate distribution argument.

## Exhaustive finite classification

With \(H\le500000\) there are 174 primitive triples and 10568 pairs consisting of a triple and a residue \(m\bmod H\) with \(m^2\equiv r_1^2\pmod H\). All rational centers are covered. For an old sign \(c\), if any fourth-power multiplier puts its frozen phase in the adverse half, this sign must split. A square inverse-prime class always extends to a splitting class for any quadratic field: lift its square root to a unit modulo the conductor and then square the lift. Every one of the 10568 pairs has such a mandatory sign. For each mandatory sign solve
\[
      (w-u+cv)(w+u-cv)=(D-c^2)v^2
\]
by enumerating all signed divisor pairs. This gives every possible numerator at each permitted denominator. Intersect lists for the mandatory signs, then test all remaining signs, taking account of each quadratic splitting character. For a reduced phase denominator \(h\) that is not divisible by the character's conductor, each residue extends to a splitting class. When the conductor divides \(h\), test the character explicitly. The final congruence for \(A\) is solved exactly modulo \(2uv^2H\) for each lift of \(m\bmod vH\). [Enumeration](classify.py) · [All eight residue classes](covered-classes.json)

Only \((r_1,r_2,r_3)=(1,5,7)\), \(D=73\) survives, with centers 2 and 6 and four residue classes apiece. The criterion classifies simultaneous clearance by the frozen second carries, not all arithmetically successful quartic families.

## An infinite simultaneous-lift consequence

There is a separate thin-family identity. Two parameters \(b,c\) for centers 2,6 describe the same \(m\) when \(c^2-3b^2=-122\). The seed \((b,c)=(13357,23135)\) gives \(c\equiv95\pmod{288}\), a protected center-six class. The unit \(2+\sqrt3\) has norm one and invertible action on the two coefficients modulo 288. Taking an arbitrary positive multiple of its order modulo 288 preserves the seed congruences. This gives unbounded positive \(b,c\).

A prime dividing the additional site divides one member of *both* pairs \(m+2\pm b\) and \(m+6\pm c\). It divides their difference \(4\pm c\pm b\), nonzero for sufficiently large parameters, hence is at most \(4+b+c\). The split old factors at center 6 have primes at most \(c+13\). For the remaining two old quadratics, the favorable center-six class forces a carry whenever \(p>4c\), and the incident prime is then simple. In particular, on this infinite sparse family every one of the four local tests automatically passes at all primes \(p>4c=O(N^{1/4})\). The fixed-class parameter-density calculation above concerns an entire quartic progression, and it gives no survival estimate on this Pell subsequence.
