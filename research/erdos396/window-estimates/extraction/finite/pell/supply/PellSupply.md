# The Pell square row has arbitrarily smooth prime powers on a full progression

Let \(\alpha=5+\sqrt{24}\), \(\beta=\alpha^{-1}=5-\sqrt{24}\), and
\(\alpha^r=U_r+\sqrt{24}W_r\). Put
\[
 n_r=\frac{49U_{2r}^2-1}{24}=2+49 W_{2r}^2,
 \qquad W_{2r}=2U_rW_r.
\]
Write \(D_{19}(n)=\prod_{j=0}^{18}(n-j)\) and \(\kappa_p(n)=v_p\binom{2n}{n}\).

**Theorem.** For every \(\epsilon>0\) and every finite set of primes \(S\), there is a positive-step arithmetic progression of positive indices \(r\) such that every sufficiently large member satisfies both

1. every exact prime power dividing \(n_r-2=(14U_rW_r)^2\), and hence every one dividing \(U_rW_r\), is at most \(n_r^\epsilon\);
2. \(v_p(D_{19}(n_r))\le\kappa_p(n_r)\) for all \(p\in S\).

A single primorial chosen from \(\epsilon\) alone gives the smoothness bound for **every sufficiently large multiple**. The further progression enforces the carry requirements. The proof of the first assertion uses the classical homogeneous cyclotomic factorization of a Lucas sequence. Related primary sources are [Carmichael, 1913](https://www.jstor.org/stable/1967797) and [Balog–Wooley, Lemma 2.2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf).

## Complete prime powers in the square

For \(d>1\), let \(F_d=\beta^{\varphi(d)}\Phi_d(\alpha/\beta)\). These are positive rational integers. Indeed, the homogeneous cyclotomic polynomial is symmetric for \(d>1\), so its value at the conjugate algebraic integers \(\alpha,\beta\) is a rational algebraic integer, and positivity follows from \(\alpha/\beta>1\). The identities
\[
 W_m=\prod_{d\mid m,\ d>1} F_d,\qquad
 \left|\log F_d-\varphi(d)\log\alpha\right|
 \le C:=\sum_{b\ge1}-\log(1-\alpha^{-2b})
\]
follow by factoring \((\alpha^m-\beta^m)/(\alpha-\beta)\) and applying the Möbius formula for \(\Phi_d\). In the latter formula each divisor contributes \(\mu(d/b)\log(1-\alpha^{-2b})\) to the error. With \(s=\alpha^{-2}<1/81\), one has \(C\le s/(1-s)^2<\log 2\).

For every prime \(p\), let \(z\) be the least positive index with \(p\mid W_z\). It exists and \(p\mid W_m\) exactly when \(z\mid m\). To see this, work in the finite ring \(R=(\mathbb F_p)[T]/(T^2-24)\). The element \(5+T\) is a unit, of inverse \(5-T\). Its class in \(R^\times/\mathbb F_p^\times\) has order \(z\), since its \(m\)-th power is a scalar exactly when the coefficient \(W_m\) vanishes. This also works when \(p=2,3\), where the finite ring has nilpotents. The definition and \(W_1=1\) give \(z\ge2\).

Whenever \(p\mid W_b\), the exact lifting identity is
\[
 v_p(W_{bk})=v_p(W_b)+v_p(k)\quad(k\ge1).
\]
Indeed \(p\nmid U_b\) by the Pell norm. Expand the coefficient of \(T\) in \((U_b+T W_b)^k\) and divide by \(W_b\). Modulo \(p\) this is \(k U_b^{k-1}\), since every other term contains \(W_b^2\). When \(k=p\) the first term has order exactly one and the other terms have order at least two; this includes \(p=2\). Iteration over the prime factors of \(k\) proves the formula.

For \(p\mid W_{2r}\), every \(F_d\) with \(1<d\mid z,\ d<z\) divides \(W_d\), which is a \(p\)-unit. Thus \(p^{v_p(W_z)}\mid F_z\). Any repetitions of the same prime at later levels are covered by the lifting formula, giving
\[
 p^{v_p(W_{2r})}
 \le (2r/z) F_z
 \le 4r\alpha^{\varphi(2r)} .
\]
Here \(z\mid 2r\) implies \(\varphi(z)\le\varphi(2r)\) directly from the prime-power formula for \(\varphi\). The same final bound holds for the trivial part \(p^{v_p(W_{2r})}=1\).

One has \(96 n_r=49\alpha^{4r}+94+49\alpha^{-4r}\). If \(N\mid r\), the largest exact prime power in \(49W_{2r}^2\) is at most \(49(4r)^2\alpha^{2\varphi(2r)}\), so its logarithm divided by \(\log n_r\) is at most
\[
 \frac{\varphi(2r)}{2r}+O\!\left(\frac{\log(2r)}r\right)
 \le \frac{\varphi(N)}N+O\!\left(\frac{\log(2r)}r\right).
\]
Choose a primorial \(N\) with \(\varphi(N)/N<\epsilon\). Such primorials exist since the reciprocal of their Euler product dominates the divergent sums \(\sum_{k\le Y}1/k\) for \(N=\prod_{p\le Y}p\). Every sufficiently large multiple works, regardless of its remaining factors.

## A common progression for the full fixed-prime tests

Fix any positive multiple \(r_0\) of \(N\); then \(n_{r_0}>18\). For each \(p\in S\), set \(V_p=v_p(D_{19}(n_{r_0}))\), \(b_p=v_p(W_{4r_0})\), and take \(K_p>\max(V_p,b_p)\). Choose one multiple \(D\) of \(N\) such that \(\alpha^D\equiv1\pmod {p^{K_p}}\) coefficientwise for every \(p\in S\). This uses only the orders of an invertible element in finitely many finite rings. In particular \(p^{K_p}\mid W_{2D}\).

The Pell addition formulas yield
\[
 n_{r+h}-n_r=49 W_{4r+2h} W_{2h}.
\]
For example \(48n_r=49U_{4r}+47\), and \(U_{a+b}-U_{a-b}=48 W_aW_b\). For \(s>t\ge0\) the first factor at \(r=r_0+Dt\), \(h=D(s-t)\) has index \(4r_0+2D(s+t)\), so its valuation is exactly \(b_p\). Lifting the second factor gives the exact distance identity
\[
 v_p(n_{r_0+Ds}-n_{r_0+Dt})=c_p+v_p(s-t),
 \qquad c_p=v_p(49)+b_p+v_p(W_{2D})>V_p .
\]
In particular \(n_{r_0+Dt}\equiv n_{r_0}\pmod {p^{c_p}}\), and each of the 19 individual valuations remains constant. The normalized integer
\[
 f_p(t)=\frac{n_{r_0+Dt}-n_{r_0}}{p^{c_p}}
\]
induces a permutation modulo every \(p^h\), since the distance identity gives a well-defined injection of that finite set into itself.

Let \(h_p=\max(1,V_p)\). Choose the unique class of \(t\bmod p^{h_p}\) for which
\[
 f_p(t)\equiv -1-\lfloor n_{r_0}/p^{c_p}\rfloor \pmod{p^{h_p}} .
\]
The \(h_p\) digits of \(n_{r_0+Dt}\) starting at position \(c_p\) are then all \(p-1\). Each produces a carry when the integer is doubled, regardless of the incoming carry. The floor formula for the factorial valuation, equivalently Kummer's theorem, gives \(\kappa_p(n_{r_0+Dt})\ge h_p\ge V_p\). Ordinary integer CRT on \(t\), with the pairwise coprime moduli \(p^{h_p}\), simultaneously imposes all these conditions. Every member of the resulting progression of \(r\)'s is still a multiple of \(N\).

Taking successively \(\epsilon=1/k\) and all primes up to \(k\) gives one strictly increasing sequence of indices on which the largest exact prime power of the square is \(n_r^{o(1)}\) and every fixed prime eventually passes the whole width-19 test. This diagonal conclusion has no asserted numerical rate for the growing prime cutoff.

As a finite check, starting at \(r_0=N=30\) the demands at \(2,3,5,7,11\) are respectively \(23,10,7,8,3\). An explicit construction in the accompanying script forces digit blocks of those lengths starting at positions \(97,44,32,39,15\). The script calculates the progression by modular Pell arithmetic and checks two of its members independently. [Exact replay](verify.py)

## Which of the nineteen rows are cyclotomic?

With \(Z=\alpha^{4r}\), the defining Laurent polynomial of each row satisfies
\[
 96Z(n_r-j)=49Z^2+(94-96j)Z+49 .
\]
A root \(z\) satisfies \(z+z^{-1}=(96j-94)/49\). If \(z\) is an algebraic unit, its trace expression here is a rational algebraic integer, hence an integer. This forces \(j\equiv2\pmod {49}\). In \(0\le j\le18\) only \(j=2\) qualifies, where the polynomial is \(49(Z-1)^2\). So the other eighteen rows have no cyclotomic factor in the Pell-unit variable. This also excludes any unit-times-root-of-unity zero after an index restriction \(r=a+bt\), \(b>0\), since substituting an algebraic unit into \(Z=\alpha^{4a}(\alpha^t)^{4b}\) again yields a unit. The ordinary two-factor decompositions of the other ten split rows do not give a Lucas cyclotomic factorization.

For the two large-prime/cofactor obstructions on the square row, choose the exponent bound on \(U_rW_r\) smaller than \(1/6\). If \(p^a\) is an exact component of either \(U_r\) or \(W_r\), then \(p^{2a+1}\le(p^a)^3\), while both \(U_r^2\) and \(W_r^2\) are comparable to \(n_r^{1/2}\). Therefore these components eventually lie outside both adverse large-prime ranges in the square-row calculation. A carry estimate for unrestricted moving primes dividing \(W_{2r}\) is still needed to establish that the whole square divides the central binomial coefficient. The other eighteen rows also require their own estimates.
