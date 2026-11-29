# Which quadratic families certify three consecutive factorial-square positions?

Among all positive quadratic polynomials that split at three consecutive positions over the rationals, exactly one primitive progression of three squares makes the expected number of obstructing primes less than one. Its roots are \(1,29,41\), its common difference is \(840\), and its two successful residue classes are \(391,811\pmod{840}\). These are the two parities of Johan Land’s polynomial. The classification concerns this counting criterion. An expected count above one leaves room for parameters with no obstruction. [Land’s original construction for width three](https://github.com/beetree/math_erdos_727/blob/2c0f2bbbbba46f82011a232233bd0c852c197439/erdos_727_partial_proof.tex)

The class \(811\) also proves the *exact* large-prime statement in the registered step `Erdos727.erdos_727.R1.H3` as a conventional theorem. Write \(P=3705664\), \(t=93+P!u\), and \(n=210t^2+391t+179\). The lower limiting proportion of parameters on dyadic intervals for which \(((n+3)!)^2\mid(2n)!\) exceeds \(0.2550\). Hence infinitely many \(u\) pass the registered tests at every prime above \(P\). The original #727 additionally requires all widths \(k\ge4\). [Registered progression and Kummer criterion](https://github.com/lefttosolve2/open-math-agents/pull/60921/files)

## Normalization and the exact first moment

Let \(x^2<y^2<z^2\) be three primitive squares in progression with difference \(d>0\). Take positive roots. They are pairwise coprime and all odd, since \(x^2+z^2=2y^2\) and primitiveness rules out a common prime. Reduction modulo three and eight gives \(24\mid d\), and every root is a unit modulo \(d\). For a fixed residue \(b^2\equiv y^2\pmod d\), vary \(m\equiv b\pmod d\) and take \(n=(m^2-z^2)/d-1\). Its three successive factors \(n+1,n+2,n+3\) are \((m^2-r^2)/d\) for \(r=z,y,x\).

Every integral quadratic \(At^2+Bt+C\) with positive leading coefficient and three split successive factors has this form on a fixed subprogression. Completing the square writes each factor as \(((2At+B)^2-r_i^2)/(4A)\). Rational square discriminants here are integer squares. Divide the roots by their gcd \(g\). Integrality forces \(g\mid 2At+B\) since \(g^2\mid4A\) and \(g^2\mid(2At+B)^2\). Splitting the parameter into its finitely many classes modulo the normalized difference gives the stated residue families. A rational-coefficient quadratic integral on a progression can first be restricted to progressions on which all its coefficients after reparametrization are integers. A zero square in a nonconstant three-term progression of nonnegative integer squares is impossible, by the irrationality of \(\sqrt2\).

For a signed root \(c\in\{\pm x,\pm y,\pm z\}\) and unit \(s\pmod d\), let \(v\) be the least residue of \(((b+c)/s)^2\) modulo \(d\). Call the class adverse if \(0<2v<d\), or if \(v=0,c<0\), or if \(2v=d,c>0\). Write \(f_c\) for the fraction of adverse units and \(B_b=\sum_c f_c\). Put
\[
 S=\sum_{j=4}^{\infty}2^{1-j}\log(1+1/j).
\]
On every fixed subprogression of this residue class the limiting mean number of distinct primes failing the *actual* width-three square test on \(X<m\le2X\) is
\[
                      6S+\tfrac12(\log3)B_b. \tag{1}
\]
The order of limits fixes the quadratic and progression before increasing \(X\). We include the details that give equality in (1).

Every fixed prime fails in density zero. The window’s nonzero polynomial factors have bounded valuation in probability on a fixed progression, by counting residues near their finitely many \(p\)-adic roots. Away from the finite roots of the derivative the endpoint polynomial maps sufficiently small \(p\)-adic balls bijectively onto scaled balls. Almost every image has infinitely many digits above half; any fixed required number is supplied by a finite prefix. For a growing prime dividing one signed factor \(m+c\), that factor occurs only once outside the fixed set of divisors of the differences of the signed roots and of \(d\). Here “once” means in one branch. The mean number of primes \(p>A\) that divide that branch to exponent at least two is \(O(\sum_{p>A}p^{-2})+o(1)\) on the progression, by counting residues modulo \(p^2\) and using \(p\ll\sqrt X\) for such hits. We may count simple primes in a single row.

If \(p>6\) divides \(q=n+i\) for \(1\le i\le3\), the central-binomial recurrence gives \(v_p\binom{2n}{n}=v_p(q)+v_p\binom{2q}{q}\). Indeed in the shift by \(i\) the only denominator divisible by \(p\) is \(q\), and the odd numerators are nonzero modulo \(p\). At a simple prime the square fails exactly when doubling \(q\) has zero carries. If \(m+c=p a\), then
\[
 q/p^2=a^2/d-2ca/(dp).
\]
For \(p>X^{1/2+\eta}\) the correction tends to zero uniformly with the indicated sign. Once \(p>X^{2/3+\eta}\), higher levels cannot carry. Thus simple failures in this range have limiting mean \(B_b\log(3/2)\) as \(\eta\downarrow0\). Each prime hits one congruence class for \(m\); the sum of rounding errors after normalization is \(O_{d,\mathrm{prog}}(\pi(O(X))/X)=o(1)\). The prime number theorem in the finitely many fixed reduced residue classes gives the asserted harmonic masses.

On the range \(X^{1/2+\eta}<p<X^{2/3-\eta}\), only level three can change the outcome for an adverse class. Write \(a=a_0+Lv\) with fixed progression step \(L\), where \(v\) runs over an interval of length \(\asymp X/p\). The nonconstant quadratic phase \(q/p^3\) has second derivative comparable to \(1/p\) for each fixed nonzero Fourier frequency. The second-derivative estimate gives normalized error \(O(p^{-1/2}+p^{3/2}/X)=o(1)\). Exactly half the adverse hits fail in the limit. The two upper bands together contribute \(B_b[\log(3/2)+\tfrac12\log(4/3)]=B_b\log(3)/2\).

Below \(X^{1/2-\eta}\), take the interior of each exponent band \(2/(j+1)<\log p/\log X<2/j\), \(j\ge4\). The phases \(q/p^h\), \(2\le h\le j\), are jointly uniform modulo one in each root progression. For a nonzero integer Fourier mode involving an index \(h\ge3\), let \(h_0\) be the *smallest* such index. The quadratic term of \(q/p^2\) is constant modulo one on the progression (enlarge its fixed step by \(d\)). Its remaining contribution is linear. The second derivative of the combined higher phases has size comparable to \(p^{2-h_0}\), and the normalized error is \(O(p^{-(h_0-2)/2}+p^{h_0/2}/X)\). With only index two active the nonzero linear slope is a fixed nonzero constant divided by \(p\), giving \(O(p^2/X)\). Thus precisely \(2^{1-j}\) of the hits fail. For any finite truncation the omitted boundary strips have harmonic mass tending to zero with their widths. The tail with arbitrarily small \(\log p/\log X\) is uniformly summable by Hensel lifting on the simple root: in a full residue block the first \(h-1\) variable digits avoid a carry on a fraction at most \(((p+1)/(2p))^{h-1}\), where \(h=\lfloor\log_p(X/O_{\mathrm{prog}}(1))\rfloor\). The normalized count is at most a fixed multiple of this fraction divided by \(p\), and each exponent band has bounded prime harmonic mass. Fixed primes excluded in the simple-root argument have already been treated. This proves (1).

For the registered target, \(m=420t+391\) satisfies \(840 n=m^2-2521\) and \(b=811\) since \(t\) is odd. In the order \(+1,-1,+29,-29,+41,-41\) its adverse counts among 192 units are \((0,64,0,64,32,0)\). Formula (1) gives success at least \(1-6S-5\log(3)/12>0.2550\). Passing to \(t=93+P!u\) is a fixed progression refinement. Its endpoints increase linearly in \(u\) in the variable \(m\), so dyadic intervals change by at most a fixed endpoint displacement. This proves the stated quantitative claim. Land’s original theorem establishes order \(\sqrt Z\) witnesses on his construction; this computation applies the count to the registry’s specified progression. [Official finite-prime proof on the same progression](https://github.com/lefttosolve2/open-math-agents/pull/62861) · [Signed counts and rational inequalities](three_charts.py)

## Why two favorable signed factors are necessary

The cutoff in (1) is \(B_b < 2(1-6S)/\log 3\). Exact rational lower and upper sums put it between 1.2976269 and 1.2976270. If at most one of the six fractions is below 13/50, their sum is at least 13/10. For a signed factor set \(M_c=d/\gcd((b+c)^2,d)\). After division by the common factor, the residues run uniformly through a coset of the unit squares modulo \(M_c\). The following finite calculation therefore suffices for all primitive triples, with no cutoff on their common difference. [Verifier for the complete classification](classify_three_squares.py)

## All branch square classes below $13/50$

In the table, each modulus is followed in parentheses by the least positive representatives of its qualifying unit square classes. The two sign-sensitive boundary cases are $M=1,c>0$ and $M=2,c<0$, both with fraction zero.

| Fraction | Moduli and representatives |
|---|---|
| 0 | 3 (2), 4 (3), 6 (5), 8 (5,7), 12 (7,11), 15 (11), 20 (11,13), 24 (13,17,19,23), 30 (17), 40 (21,31), 56 (29,31), 84 (43,47), 120 (61,71,73,83) |
| 1/6 | 35 (6), 70 (23), 104 (23,29), 260 (51), 840 (109,311) |
| 1/5 | 11 (2), 22 (7), 132 (31,35), 264 (37,59,73,95) |
| 1/4 | 51 (2), 68 (5,15), 102 (35), 340 (19), 408 (13,47) |

For odd $p^e\Vert M$ with $e\ge2$, every square mod $p$ lifts to its full set of $p^{e-1}$ residues above it. Conditioning on the other components gives a lower fraction of at least $\lfloor p^{e-1}/2\rfloor/p^{e-1}\ge1/3$. For $16\mid M$, translation by $M/2$ preserves the square class and gives fraction $1/2$. If $p\Vert M$, conditioning on the residue modulo $M/p$ gives the minimum fraction of either unit square coset modulo $p$ lying in any interval of $\lfloor p/2\rfloor$ consecutive residues as a lower bound. The code checks all odd primes below 5000 by sliding this interval once around the circle. For larger primes the Gauss sum and Fourier interval bound give $|\sum_I\chi|\le\sqrt p(1+\log p)<p/7$, which suffices. Hence $M\mid 2042040$. The program counts lower-half residues in each individual square class at all 256 divisors.

## Why the finite search exhausts the triples

Two of the six rows must have fractions below $13/50$. For their distinct signed roots $c,c'$, put $N=\operatorname{lcm}(M_c,M_{c'})$. Since $b^2\equiv c^2\bmod d$ and $\gcd(c,d)=1$, for odd $p^e\Vert d$ exactly one of $b\pm c$ vanishes mod $p^e$. At two, one of $b\pm c$ has valuation one and the other has valuation at least $e-1$. Thus $d\mid2M_c(b+c)$, giving $d\mid2N(c-c')$. Opposite signs of the same root force $d\mid4N$. Enumerate such steps from $(y-x)(y+x)=d$ and check the third square.

For distinct underlying squares with $|c^2-c'^2|=kd$, the nonzero even $h=|c+c'|$ divides $2kN$. For an adjacent pair, choose signs so $X+Y=h$, with $Y$ the signed middle root and $Z$ the other endpoint. All possibilities come from $(Y+h-Z)(Y+h+Z)=2h^2$, including the negative sign for $Y+h$. For an endpoint pair choose signs so $X+Z=h$. With $v=h/2$ and $w=(X-Z)/2$, the divisors of $v^2=(y-w)(y+w)$ give all possibilities. Take absolute values, enforce primitiveness, sort and deduplicate. This yields 2,894 candidate triples.

For a specified low modulus and signed root, the odd parts $m$ of $M_c$ and $d_{\rm odd}/m$ are coprime. They impose $b\equiv c\bmod m$ and $b\equiv-c\bmod d_{\rm odd}/m$. Combine with the four roots of one multiplied by $c$ modulo the full two-part of $d$, then check the actual effective modulus and coset. This leaves 1,766 progressions with two low rows. Exact coset counts through modulus 12,000 and the same local lower bounds above it prove a six-row sum at least $13/10$ in every case except the stated two. Their six moduli are all at most 840, so their reported fractions are exact. The standard-library verifier includes assertions for the local prime list, both search counts, and the two final charts.

The accompanying Lean file checks the implication from infinitely many actual factorial squares on this progression to the exact registered statement. Its input is the infinitude conclusion established above. [Lean bridge to the registered statement](RegisteredTripleBridge.lean)
