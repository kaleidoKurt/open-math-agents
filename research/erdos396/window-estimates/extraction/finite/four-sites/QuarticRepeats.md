# Repeated large primes on the two quartic factors

For \(d\in\{97,193\}\) set
\[
 A(T)=73T^2-7093,\qquad N_d=180^2d,\qquad H_d(T)=A(T)^2-N_d .
\]
For \(X<T\le2X\), the number of pairs \((T,p)\) with a prime \(p>P\) and \(p^2\mid H_d(T)\) is
\[
 \ll_d \frac{Y}{(\log(2Y))^{5/8}},\qquad
 Y=1+C X^4/P^2 , \tag{1}
\]
for a fixed sufficiently large \(C\) and \(X\). The same upper bound holds in any fixed parameter progression. In particular, within each of the four octic progressions almost every parameter has no repeated prime on either quartic above \(X^{3/2}/(\log X)^\kappa\) for any fixed \(\kappa<5/16\). This includes \(P=X^{3/2}\).

**Uniform count on each norm equation.** Put \(c=H_d(T)/p^2\). Then \(1\le c\le Y\) for large \(X\). If \(c\) is a square, factor \(N_d=(A-p\sqrt c)(A+p\sqrt c)\) in positive integers to obtain \(O_d(1)\) solutions. Otherwise write \(c=c_0h^2\) with \(c_0>1\) squarefree. In the ring of integers of \(K=\mathbb Q(\sqrt{c_0})\), the algebraic integer
\[
 \alpha=A+hp\sqrt{c_0}=A+\sqrt{A^2-N_d}
\]
has norm \(N_d\) and both its conjugates are positive. Its principal ideal divides \((N_d)\). Uniformly in \(K\), the number of ideal divisors is at most \(\prod_{\ell\mid N_d}(2v_\ell(N_d)+1)^2\), since there are at most two prime ideals above each \(\ell\), of ramification degree at most two. If two values of \(\alpha\) yield the same ideal, their quotient is a totally positive unit of norm one. Any such unit exceeding one is at least \((3+\sqrt5)/2\), since its trace is an integer greater than two. On the dyadic \(T\)-interval the ratio between the largest and smallest possible \(\alpha\) is less than 5 for large \(X\), uniformly in \(c\). Each ideal therefore gives at most two values of \(\alpha\). Each determines \(A\), then the positive \(T\) and \(p\) for this fixed \(c\). Thus \(O_d(1)\) incidences arise per admissible \(c\).

**Which cofactors occur.** Every good prime \(\ell\mid c\) admits a root of \(H_d\bmod\ell\). The fixed quartic has splitting field with the full order-eight group that changes signs independently within two pairs of roots and interchanges the pairs. Indeed over \(L=\mathbb Q(\sqrt d)\) the roots are \(\pm\sqrt u,\pm\sqrt v\), where \(u=(7093+180\sqrt d)/73\) and \(v\) is its conjugate. Their product is \(C_d/73^2\), where \(C_{97}=47167849\), \(C_{193}=44057449\). The integer square roots rounded down are \(6867,6637\), with a positive remainder in each case. Neither \(C_d\) is \(d\) times a rational square, since \(d\nmid7093\). Hence \(uv\) is a nonsquare in \(L\). Also \(u,v\) separately are nonsquares in \(L\), as their common rational norm is nonsquare. They have independent squareclasses. The splitting field has degree \(4\) over \(L\), contains \(L\), and has degree \(8\) over \(\mathbb Q\). Of its eight permutations, the identity and the two single-pair sign changes fix a root. The other five fix none.

Consequently the set \(\mathcal B\) of good primes without a root has Chebotarev density \(5/8\), and \(\prod_{\ell\in\mathcal B,\,\ell\le z}(1-1/\ell)^{-1}\asymp_d(\log z)^{5/8}\). An integer \(c\) under consideration has no divisor in \(\mathcal B\). [Arango-Piñeros–Keliher–Keyes, Theorem A](https://arxiv.org/abs/2103.14747)

For completeness take \(R=Y^{1/5}\), \(z=Y^{1/100}\). The Selberg upper-bound sieve for the integers \(c\le Y\) avoiding primes of \(\mathcal B\) up to \(z\) gives \(Y/G(R)+O(R^2)\), where \(G(R)\) sums \(\mu^2(j)/\varphi(j)\) for \(j\le R\) supported on those primes. The residue error is at most 1 for every modulus, and the minimizing weights have modulus at most 1. The unrestricted sum over such squarefree \(j\) is the product above. Under the normalized product weights, each \(\ell\) occurs with probability \(1/\ell\). Therefore the expected \(\log j\) is at most \(\sum_{\ell\le z}(\log\ell)/\ell\le2\log z\) for large \(Y\). Markov's inequality shows that at least \(9/10\) of the product weight lies in \(j\le R\). Thus \(G(R)\gg_d(\log Y)^{5/8}\). This proves (1). The summation over norm equations counts all integers \(p>P\) with \(p^2\mid H_d(T)\) by the same argument, so primality of the repeated divisor is unnecessary for this upper bound.

At the stated logarithmically adjusted threshold \(Y\ll X(\log X)^{2\kappa}\), hence the loss divided by \(X\) tends to zero. An arbitrary fixed positive proportion of good input parameters therefore persists after imposing this simplicity requirement on both quartics. Simple primes on the same two quartics can still fail, as the explicit prime and carry certificates show. [Octic refinement](./OcticRefinement.md) · [Verifier](./octic_budget_refined.py)
