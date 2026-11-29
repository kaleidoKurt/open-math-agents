# Two prime ranges at every fixed factorial width

Given a width \(k\ge2\) and any \(\epsilon,\eta>0\), there is an explicit polynomial \(n=Ct^D-k-1\) with the following property. A lower limiting proportion at least \(1-\eta\) of the parameters \(T<t\le2T\) satisfy the full prime-valuation comparison for
\[
                       ((n+k)!)^2\mid (2n)!
\]
at every prime outside
\[
                 T\log T/\log\log T < p < n^\epsilon .
\]
The polynomial depends on \(k,\epsilon,\eta\). The remaining interval is nonempty in this construction. There is also an explicit upper range, inside this interval, on certain individual cyclotomic factors, where a base-\(p\) digit guarantees a carry.

Balog and Wooley constructed simultaneous smooth values for strings of consecutive integers by arranging binomial powers with pairwise coprime exponents. The first assertion here adds control of the factorial valuations at the small end on the same parameters. Its main input is the prime-root exponential-sum argument from our previous work. The second assertion uses an explicit cyclotomic expansion. [Balog and Wooley, Lemma 2.2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf) · [Bober, Fretwell, Martin and Wooley, Theorem 2.1](https://www.math.purdue.edu/~twooley/publ/20171004smoothpoly.pdf) · [Prime-root estimate](MovingCubicRoots.md)

## The individual factors

Choose pairwise coprime odd squarefree integers \(\gamma_i>1\), \(1\le i\le k\), with every prime factor greater than \(k\). Put \(D=\prod_i\gamma_i\). For each prime \(r\le k\), choose \(a_r\ge\max_i v_r(i)\) by the Chinese remainder theorem with \(a_r\equiv v_r(i)\pmod{\gamma_i}\) for all \(i\). With \(C=\prod_{r\le k}r^{a_r}\), one has \(C/i=B_i^{\gamma_i}\) for a positive integer \(B_i\). Put \(M_i=D/\gamma_i\). The \(k\) consecutive rows above \(n\), written in reverse order, now factor as
\[
            q_i=Ct^D-i=i\prod_{d\mid\gamma_i}\Phi_d(B_i t^{M_i}).
\]

Each branch \(H=\Phi_d(B_i t^{M_i})\) is irreducible over \(\mathbb Q\) and has degree \(M_i\varphi(d)\). In fact, if \(\theta\) is one of its roots, then \(\zeta=B_i\theta^{M_i}\) is a primitive \(d\)-th root of unity. Let \(K=\mathbb Q(\zeta)\). For each prime \(\ell\mid M_i\), take \(j\ne i\) with \(\ell\mid\gamma_j\). Some \(r\le k\) has \(v_r(i)\ne v_r(j)\), and their difference is nonzero modulo \(\ell>k\). Thus
\[
          \gamma_i v_r(B_i)\equiv v_r(j)-v_r(i)\not\equiv0\pmod\ell .
\]
The prime \(r\) is unramified in \(K\) since \(r\nmid d\). At a prime of \(K\) over \(r\), take the valuation of the norm from \(K(\theta)\) to \(K\) in \(\theta^{M_i}=\zeta/B_i\). This forces \(\ell\mid[K(\theta):K]\). Since \(M_i\) is squarefree, its product divides that degree, and the defining equation gives the reverse bound. Multiplying field degrees proves the assertion.

The same valuation, applied to \((\theta^s)^{M_i}\) for \(\theta^s\in\mathbb Q\), gives \(M_i\mid s\). Then \(\zeta^{s/M_i}\) must be rational. Its order is odd, so \(d\mid s/M_i\). Conversely \(\theta^{M_i d}=B_i^{-d}\) is rational. Consequently exactly \(\gamma_i/d-1\) of the Taylor coefficients of positive orders \(s<D\) of the row are rational at this root. These are the indices \(M_i d\mid s\), because the coefficients are \(i\binom Ds\theta^{-s}\).

## Charges at primes up to the parameter

Let \(S_D=\sum_{j\ge D}2^{1-j}\log(1+1/j)\) and \(Y=T\log T/\log\log T\). The upper limiting mean number of simple deficient prime incidences through \(Y\), charged to a particular \(H\), is at most
\[
                            2^{\gamma_i/d-1}S_D.                 \tag{1}
\]
For \(d=\gamma_i\) the mean is exactly \(S_D\). Here a simple incident prime is deficient when doubling \(q_i\) has no carry. For \(p>2k\) dividing only this site, the recurrence for central binomial coefficients gives the width deficit \(\max(0,v_p(q_i)-v_p\binom{2q_i}{q_i})\).

To prove (1), work first in compact exponent bands \(0<\alpha=\log_Tp<1\) away from \(D/j\) and put \(h=\lfloor D/\alpha\rfloor\). Omit the finitely many bad primes of the coefficients, discriminants and resultants. At a simple root \(t=u+pv\), consider the fractional parts \(q_i/p^j\), \(2\le j\le h\). Retain all \(j>D\) and those \(2\le j\le D\) whose derivative index \(s=j-1\) is not divisible by \(M_i d\). The retained coordinates are jointly uniform after averaging incidences. In a nonzero Fourier mode containing a level above \(D\), the least such level gives a small nonzero leading coefficient of order \(p^{D-j}\) whose product with \((T/p)^D\) grows by a power of \(T\). The degree-\(D\) Weyl bound applies. In the remaining modes take the highest active \(j\). Its leading coefficient, modulo one, is \(g(u)/p\) with \(g\) a nonzero integer multiple of the order-\((j-1)\) Taylor coefficient of \(q_i\). The preceding field calculation shows that \(g(\theta)\) is irrational for every root of \(H\). Hence \(\operatorname{Res}_Z(H(Z),U-g(Z))\) has no rational zero. The small-denominator exceptional-prime bound from the prime-root estimate applies verbatim with this resultant, whichever the degree of \(g\). It counts each pair of a small denominator and an error numerator by the prime factors of a fixed nonzero integer of polynomial size in \(T\). All other prime-root progressions satisfy the Weyl bound. [Detailed Fourier and resultant estimates](MovingCubicRoots.md)

The number of retained levels is \(h-1-(\gamma_i/d-1)\). For a defect every retained coordinate is below one half. The prime ideal theorem in the root field of \(H\) gives harmonic incidence \(\log(\beta/\alpha)+o(1)\) on a fixed band \([T^\alpha,T^\beta]\). Integration of the box volume yields (1). On \(d=\gamma_i\) every relevant level is retained, and a missed carry is exactly the full box condition. The small-exponent tail tends to zero by Hensel lifting the original row on its simple roots and inspecting the lower digits over complete parameter blocks. The strip \(T<p\le Y\) has mean \(o(1)\) by the prime harmonic estimate and the endpoint error \(O_{C,D}(\pi(Y)/T)\). Outside a fixed cutoff \(P\), square divisors in this range cost \(O_{C,D}(1/P+\pi(Y)/T)\) in mean. Each fixed prime passes outside a density-zero set by the fixed-prime polynomial pullback for factorial valuations. This justifies removing bad primes, square-divisor exceptions, and thin band boundaries. [Fixed-prime and tail estimates](MovingCubicRoots.md)

For all rows together the union bound is \(\sum_{i,d\mid\gamma_i}2^{\gamma_i/d-1} S_D\). As \(k\ge2\) and every other group has size at least three, \(\gamma_i\le D/3\); there are at most \(kD\) factors, and \(S_D<2^{2-D}/D\). The bound is at most \(2k\,2^{-2D/3}\). Divergence of the sum of prime reciprocals lets us allocate disjoint finite groups of primes \(>k\) with each \(\varphi(\gamma_i)/\gamma_i<\epsilon/2\), and with \(D\) sufficiently large for the required \(\eta\).

Every factor has degree at most \(D\varphi(\gamma_i)/\gamma_i\), since \(\gamma_i\) is squarefree. Its absolute value is \(O_{C,D}(T^{D\epsilon/2})\). Thus every prime dividing the product of the \(k\) rows is \(<n^\epsilon\) eventually. In fact every prime power exactly dividing an individual row is also \(<n^\epsilon\): different branch polynomials in that row are coprime over \(\mathbb Q\), and their pairwise resultants bound the common part of their integer values. At a fixed prime all but the largest branch valuation are therefore bounded. The fixed integer \(i\) changes only the constant. This completes the two-range argument.

## A forced high digit on a prime-index branch

Let \(r\mid\gamma_i\) be prime with \(h=\gamma_i/r\ge r-1\). Write \(z=B_i t^{M_i},\ e=r-1,\ H=\Phi_r(z)\). For all sufficiently large \(t\), any prime \(p\mid H\) with
\[
                        p>K_{i,\gamma_i}\,z^{\,e-1/r}
\]
passes the full valuation at this site, for a sufficiently large fixed constant \(K_{i,\gamma_i}\). This controls the top of this branch even when \(p>Y\).

Indeed \(z^r=1+(z-1)H\). In \(q_i=i(z^{rh}-1)\), the coefficients of \(H^j\) for \(1\le j<e\) are \(i\binom hj(z-1)^j\). At \(j=e\) replace \((z-1)^e\) by \((z-1)^e-H\) modulo \(H^{e+1}\). The resulting coefficient has degree \(e-1\) with leading term \(-ir\binom he z^{e-1}\). Write \(H=ap\). The bound on \(p\) gives \(a\ll z^{1/r}/K_{i,\gamma_i}\). Multiplying the \(j\)-th coefficient by \(a^j\) puts each earlier coefficient in \([0,p)\), and puts the coefficient for \(j=e\) strictly between \(-p/2\) and zero. Indeed the critical exponent is \(e-1+e/r=e-1/r\). The digit at \(p^e\) is therefore at least \(p/2\). Also \(p^2>H\), and the fixed branch resultants exclude another factor at this prime for large \(t\), so one carry supplies the full required valuation.

For \(k=2,\ (\gamma_1,\gamma_2)=(15,7),\ C=2^{15}\), the first row has \(z=2t^7\). On \(\Phi_3(z)\) the truncated expansion is \(5(z-1)H-30zH^2\bmod H^3\). Here \(p>9z^{5/3}\) suffices for all large \(z\), and the concrete parameter \(t=3\) gives the prime \(19{,}136{,}251\) with second-place digit \(19{,}005{,}031\). An exact symbolic replay also checks the branch degrees and every rational derivative index in a separate construction. [Symbolic and integer checks](bw_branch_check.py)

The remaining question is whether every prime in the intermediate interval passes on infinitely many common parameters. The present estimates for the two ends leave those simultaneous comparisons open.
