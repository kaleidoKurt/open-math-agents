# Four equally spaced cubic values with two split fibers

A rational cubic with four equally spaced values, three of whose fibers split completely and whose fourth fiber has a rational root, would leave at most one irreducible quadratic after the first specialization. There is no such cubic of normalized height at most 550 in the chart below. The broader search, requiring just two split fibers and one rational point on each remaining fiber, gives seven shapes. Each of the seven admits an integral sextic progression with all four rows factoring over the rationals into polynomials of degree at most two. The $A=61$ example gives the factorial estimate in the companion paper. [Arithmetic result](TwoCenterSextic.md) · [Exact census](cubic_split_pairs.cpp) · [Normalization and progression checks](cubic_split_replay.py)

## An exhaustive chart for two split fibers

Take two distinct split levels of a rational cubic. Apply affine changes of input sending one rational root from each level to 0 and 1, and normalize their output levels to 0 and 1. Before output normalization take the monic cubic $P_0(z)=z(z-r)(z-s)$. The other two roots of the fiber at 1 have sum $r+s-1$. Write the absolute differences of the two remaining roots in each fiber as $d/h,e/h$, respectively, with $d,e\ge0,\ h>0,\ \gcd(d,e,h)=1$. The quadratic quotient of $(P_0(z)-P_0(1))/(z-1)$ has discriminant $(r-s)^2+2(r+s)-3$. Consequently $r+s=(e^2-d^2+3h^2)/(2h^2)$. We call $\max(d,e,h)$ the height of this chosen normalization. Repeated roots are allowed.

In integral input coordinates put $H=4h^2$, $M=e^2-d^2+3h^2$, $R=M+2dh$, $S=M-2dh$, $P(z)=z(z-R)(z-S)$ and $C=P(H)$. Distinct levels require $C\ne0$. The second fiber has roots $H,M-2h^2+2eh,M-2h^2-2eh$. Up to reversing the four arithmetic progression levels, the possible pairs of remaining levels in units of $C$ are $(2,3),(-1,2),(1/2,3/2),(1/3,2/3)$. These cover adjacent end levels, adjacent central levels, levels two apart and the two end levels.

With $y=3z-2M$, set $A=3(M^2+12d^2h^2)$ and $B=2M(M^2-36d^2h^2)$. The equation at relative level $u$ becomes $y^3-Ay=27Cu-B$. Its right side is integral at all four types of levels since $4\mid C$. Thus any rational $y$ is integral by the rational root theorem. For each primitive triple, the verifier first checks membership in the cubic images modulo primes from 5 to 97. A prime dividing $h$ imposes no filter. At the remaining triples it bisects each monotone half of the integer cubic on the nonnegative axis, testing both signs. A root on a shared turning point is included. For the resulting configuration the common divisor of the eight selected integer roots is removed from the input, dividing $A$ by its square and the four levels by its cube. The conclusion about three split fibers follows from the factorization of every survivor, independently of which rational root was reported.

At height 550 there are 138,806,934 primitive triples, 138 reaching an exact test after omitting the cases $C=0$, and 72 surviving chart and level choices. Normalizing those gives the seven distinct pairs of $A$ and level sets in the verifier. All have two split fibers, and each other fiber has exactly one rational root. This is a finite statement. Its hypothesis concerns the existence of a normalization under the specified height bound. For reproduction, compile `cubic_split_pairs.cpp` with C++17 and run `python3 cubic_split_replay.py /path/to/the/executable`. The C++ comparisons of cubic values use signed 128-bit arithmetic.

## Simultaneous splitting after a quadratic substitution

Let $r,s$ be the single roots at the two partial levels of $z^3-Az$. Their remaining quadratic factors have centers $h_1=-r/2,h_2=-s/2$ and radicands $d_1=A-3r^2/4,d_2=A-3s^2/4$. For $z=(x^2-K)/C$, it suffices that both $K+C(h_i\pm\sqrt{d_i})$ are squares in the corresponding quadratic fields. If $L=r+s\ne0$, one such chart is $C=24L$, $K=9L^2+16A+12rs$. For $v=r,s$ one has $K-Cv/2=9L^2+16A-12v^2$, making the two squares $(3L\pm4\sqrt{A-3v^2/4})^2$. This always gives rational quadratic factors. Having integral output on an unbounded sequence is an additional condition. For example, this particular chart requires a square root of $K$ modulo 11, 19 or 29, respectively, for $A=469,9849,196149$, although $K$ is a nonsquare at that prime in each case. [Lean identities](CubicLiftChart.lean)

One can change the chart and handle $r+s=0$ as well. Look for the two squares with coordinates $1\pm t\sqrt{d_1}$ and $u\pm(t/u)\sqrt{d_2}$. Comparing the coefficient of the square root gives $C=2t$. Comparing constant terms at the two centers gives

$$ (d_2/u^2-d_1)t^2-2(h_2-h_1)t+u^2-1=0,\qquad K=1+d_1t^2-Ch_1. $$

Write $D_i=4d_i$. The discriminant test is the even quartic $w^2=D_1u^4+((r-s)^2-D_1-D_2)u^2+D_2$. A rational point producing $u,t\ne0$ gives both splittings. Replacing $x$ by a rational multiple rescales $C,K$ by a common square. For each row, $z$ must be integral whenever the normalized output is integral, by monicity of $z^3-Az$. For the chosen charts below, an explicit progression $x\equiv a\pmod m$ supplies integral output. The verifier substitutes $a+mt$ in all four numerators and checks divisibility of every coefficient by $|C^3|$ times the common level difference. The output polynomials are taken with positive leading coefficient.

| $A$ | $C$ | $K$ | $a$ | $m$ | linear factors over all rows | quadratic factors |
|---:|---:|---:|---:|---:|---:|---:|
| 31 | 6 | 40 | 10 | 90 | 4 | 10 |
| 61 | −240 | 3961 | 451 | 7200 | 2 | 11 |
| 469 | 888 | 23905 | 181315 | 186480 | 4 | 10 |
| 991 | 6636 | 217645 | 2729845 | 9058140 | 0 | 12 |
| 2689 | 360 | 45049 | 527177 | 1663200 | 0 | 12 |
| 9849 | 840 | 172041 | 165729 | 529200 | 2 | 11 |
| 196149 | −1704 | 519801 | 87641841 | 153513360 | 4 | 10 |

The listed progressions give integrality. The carry estimates for $A=61$ use a separately checked finer selection of integral parameters. For $A=31,2689$ the source cubics also belong to an infinite family of distinct shapes with this kind of integral splitting. [Rank-one family and local integrality proof](RankOneSextics.md)
