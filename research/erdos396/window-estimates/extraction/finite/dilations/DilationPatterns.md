# Exact divisibility powers at finitely many dilations

Write \(C(m)=\binom{2m}{m}\). For \(m\ge2\) let \(E(m)\) be the largest integer \(e\ge0\) such that \(m^e\mid C(m)\).

**Theorem.** Fix distinct positive integers \(s_1,\ldots,s_k\) and any nonnegative integers \(e_1,\ldots,e_k\). The set of \(n\) for which
\[
                       E(s_i n)=e_i\qquad(1\le i\le k)
\]
has a strictly positive natural density. It has the same relative density in every fixed arithmetic progression.

In particular, among any finite set of distinct dilations of the same integer, every specified pattern of dividing and failing to divide the corresponding central binomial coefficients occurs with positive density. Even arbitrarily many prescribed successful multiples, with prescribed exact exponents, cannot force the undilated integer to work. For example the exponents at \(n,2n,3n\) are \(0,1,2\) at \(n=3795\), and \(2,0,1\) at \(n=924\). [Integer checks](strength.py)

## The common distribution

Ford and Konyagin proved the existence and positivity of the natural density for \(m^e\mid C(m)\), and developed the prime-factor distribution and reciprocal-phase estimates used here. Our simultaneous affine-divisor theorem gives the following joint law. Draw the parts \(Y\) of a uniform random stick-breaking partition of one. At each part \(y\), independently across parts, draw \(h(y)=\lfloor1/y\rfloor-1\) independent uniform circle coordinates \(U_j\). Define
\[
                  L_i(y)=\sum_{j=1}^{h(y)}
                              {\bf1}_{\{\{s_i U_j\}>1/2\}} .
\]
At that part all slopes use the very same \(U_j\). For any thresholds \(t_i\ge0\), the density of the simultaneous events \(n^{t_i}\mid C(s_i n)\) is the probability that \(L_i(y)\ge t_i\) for every part and every \(i\). Zero thresholds impose no condition. This formula, including its arithmetic-progression version, follows by taking the shared moving divisor to be \(n\), for which there is no carry at the units digit of a large prime divisor. [Ford–Konyagin, Theorem 1 and Lemma 3.3](https://doi.org/10.1090/tran/8183) · [Joint formula and proof](../affine/AffineDivisorDensity.md) · [Independent derivation](../affine/SharedDivisor.md)

Replacing \(n^{t_i}\) by \((s_i n)^{t_i}\) changes the inequalities only at the fixed primes dividing \(s_i\). On a fixed progression, each \(v_p(n)\) has a vanishing upper tail. For each fixed bound on that valuation, almost every \(s_i n\) has enough outgoing base-\(p\) carries to supply the required power of \(p\). After the finitely many constrained terminal digits, the digits in any chosen block are uniform, and arbitrarily many digits can be tested. This proves equality of the densities of all joint upper-threshold events in the two formulations.

By finite inclusion–exclusion over the events \(E(s_i n)\ge e_i+1\), the natural density in the theorem consequently exists. In the common distribution it is the probability that all \(L_i(y)\ge e_i\) and, for each \(i\), at least one part has \(L_i(y)=e_i\). This interpretation retains the dependence of different slopes at a prime.

## Giving each slope its exact exponent

For distinct positive integers \(a,b\) there is a nonempty open interval of \(u\) with \(\{a u\}>1/2\) and \(\{b u\}<1/2\). When \(a>b\) take
\[
               \frac1{2a}<u<\min\!\left(\frac1a,\frac1{2b}\right).
\]
When \(a<b\) interchange the integers and reflect the resulting interval by \(u\mapsto1-u\). There are also intervals near \(1\) and \(0\) making every slope high and every slope low, respectively.

Designate one part per slope. At the part designated for \(b=s_i\), choose \(e_i\) coordinates with every slope high. For each other slope \(a=s_j\) allocate \(\max(0,e_j-e_i)\) more coordinates to the interval with \(a\) high and \(b\) low. Put all other coordinates near zero. Now \(L_i=e_i\) and all \(L_j\ge e_j\). Every prescribed coordinate was restricted to an interval of positive length.

To realize this for \(k\) independent parts, choose an integer \(h\) larger than \(2k\) and all \(e_i+\sum_{j\ne i}\max(0,e_j-e_i)\). Restrict the first \(k\) stick parts, in their order of breaking, to a small open subinterval of \((1/(h+2),1/(h+1))\). They have exactly \(h\) coordinates and their total is less than one. The first \(k\) broken lengths have positive joint density in the interior of the simplex. The restrictions on both lengths and coordinates therefore have positive probability.

It remains to pass the lower bounds at all other prime-size parts. For each single slope, \(L_i(y)\) has the binomial law with \(h(y)\) trials and success probability \(1/2\). There exists \(\eta\in(0,1/2)\) so small that, for all \(0<y\le\eta\),
\[
                 \sum_i\Pr(L_i(y)< e_i)\le y .
\]
Indeed these fixed lower tails decay exponentially in \(1/y\). Conditional on the first \(k\) lengths, the remaining normalized lengths are another independent stick-breaking partition. With positive probability all are at most \(\eta\). For instance require finitely many successive break fractions to lie between \(\eta/4\) and \(\eta/2\), until the residual is smaller than \(\eta\). Their actual lengths are also at most \(\eta\). Conditional on all these lengths the probability of success at all remaining parts is at least
\[
                         \prod_{y\ {\rm remaining}}(1-y)
                         \ \ge\ \exp(-2\sum y)\ \ge\ e^{-2}.
\]
This proves strict positivity, including for the exact exponent zero.

## Consequence for the route to Erdős #396

If \(A\) is any finite set of integers greater than one and \(F\ge1\), a positive density of \(n\) satisfy \((a n)^F\mid C(a n)\) for every \(a\in A\) while \(n\nmid C(n)\). There is also a positive density with \(n^F\mid C(n)\) and \(a n\nmid C(a n)\) at every one of those multiples. More generally, clearing a common denominator applies the theorem to any distinct positive rational rescalings of an integer restricted to suitable multiples. These statements rule out finite pointwise implications based only on carrying the same divisor across fixed scales. The consecutive divisors \(n,n-1,\ldots\) in #396 require control at distinct additive shifts. [Original problem](https://www.erdosproblems.com/396)

All nineteen terms \(46d,\ldots,64d\) divide their respective central binomial coefficients at \(d=121995026983983\). After division by \(d\), all nineteen fail. An elementary construction using two primes gives infinitely many dilations of any prescribed finite set into the successful integers. [Example and constructions](Dilation.md) · [Lean proof of the 38 tests](../lean/Dilation.lean) · [Integer replay](verify.py)

The extension to exact exponent patterns is a conventional proof by @kaleidoKurt. The linked integer checks certify examples and the finite interval construction.
