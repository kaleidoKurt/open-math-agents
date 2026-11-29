# Finite components in a limiting half of the binary forest

Use the two halves of the binary component in the fixed-five-budget argument. A half has limiting mass \(\lambda=5^T/2^b\), where \(T>0\), and the sum of its surviving shifted five-valuations is at most \(T\). Orient an edge from a larger prime to each ordinary prime dividing its successor. A terminal has no ordinary child. The two halves are disjoint, and 7 belongs to the five-rooted component. These are the hypotheses from [SplitBudgetLimits.md](SplitBudgetLimits.md).

## A necessary growth inequality if the half has no infinite ray

Every component is finite. Indeed, vertices have finitely many neighbors, each has at most one larger parent, and following smaller vertices always terminates. An infinite component would contain an infinite ascending ray. Put all components containing a shifted factor of 5 in an initial block. Their number is finite. Let \(H_0\) be the sum of the binary valuations in this block and \(t_0\le T\) its shifted five-valuation. All other components have only Mersenne terminals.

For each remaining component \(C_j\), let \(r_j\) be the least exponent of one of its Mersenne terminals, and put \(h_j=\sum_{p\in C_j}v_2(p+1)\). Order the components by increasing \(r_j\). Terminal exponents are distinct across the whole forest. For every \(j\ge0\),

\[
r_{j+1}\le H_0+\sum_{i\le j}h_i+2+\lfloor T\log_2 5\rfloor. \tag{1}
\]

To prove this, let \(H=H_0+\sum_{i\le j}h_i\). Internal prime factors cancel. The reciprocal mass of the initial block and these components is \(N/(2^H5^{t_0})\), where \(N\) is the product of their top primes. It strictly exceeds the reciprocal mass \(2^b/5^T\) of the infinite half. Their difference has positive integral numerator over the common denominator \(2^H5^T\).

Choose one ordinary child at each nonterminal in every remaining component. The resulting paths have distinct last vertices. A path ending at \(q\) has mass at most \((q+1)/(q-1)\) by Graham's telescoping estimate. Thus a Mersenne terminal of exponent \(r\) contributes a factor at least \(1-2^{1-r}\) to the reciprocal-mass lower bound. The difference of reciprocal masses is at most \(\sum_{r\ge r_{j+1}}2^{1-r}=2^{2-r_{j+1}}\). Comparing the two bounds proves (1). [S. W. Graham, *Unitary perfect numbers with squarefree odd part*](https://www.fq.math.ca/Scanned/27-4/graham.pdf)

If all but finitely many components are single Mersenne primes, then \(h_i=r_i\). More generally, \(h_i\le C r_i\) beyond a finite prefix gives \(r_j\le K(1+C)^{j-1}\) for a fixed \(K\), by induction in (1). If both halves satisfy this hypothesis, disjointness forces the number of Mersenne-prime exponents at most \(X\) to be at least \(2\log_{1+C} X-O(1)\) for every large \(X\). In the single-vertex case this is \(2\log_2 X-O(1)\). No available unconditional count contradicts this conclusion. The term \(h_j\) is essential for general finite components.

## Exact target masses with arbitrarily sparse terminal exponents

Take disjoint increasing sequences of prime exponents, the first beginning with 2, the second with 5, and every other exponent at least 17. Their gaps can grow arbitrarily fast. There are two disjoint forests of strictly increasing odd-integer chains, all finite, with these exact terminal exponents and respective masses

\[
\lambda_1=25/16,\qquad \lambda_2=5^{25}/2^{58}.
\]

Their product is less than \(13/8\). The first contains 3 and the second contains 31. If there are infinitely many Mersenne primes, the two sequences can be chosen from their exponents with any prescribed lower bounds on the gaps, making every terminal an actual prime.

For a terminal \(p_0=2^r-1\), prescribe any finite dyadic number \(d\) strictly between \(2^{-r}\) and \(2^{1-r}\). Its occupied binary positions are \(r=k_0<k_1<\cdots<k_m\). Set \(p_i=2^{k_i-k_{i-1}}p_{i-1}-1\). Then \(p_i/2^{k_i}=1-\sum_{j\le i}2^{-k_j}\), and multiplying the successor ratios shows that the chain's reciprocal mass is exactly \(1-d\). Taking the odd part of \(p+1\) recovers the preceding vertex at every internal step. Hence chains attached to different terminal exponents have disjoint labels.

For each \(r\), possible logarithmic masses are dense in the open interval with endpoints \(-\log(1-2^{-r})\) and \(-\log(1-2^{1-r})\). The sums of both endpoint sequences converge. Every point strictly between their sums is achieved by choosing one finite dyadic chain for each exponent. At each stage intersect the current open interval with the desired remainder minus the open interval of tail sums. This intersection is nonempty. Choose a dyadic-chain value there. The remaining tail intervals shrink to zero, giving the prescribed total.

For either sequence the product of the lower endpoints in multiplicative form, after its first term, is at most \(65536/65535\). The upper endpoint from the first term alone is 2 or \(16/15\), respectively. The strict comparisons

\[
\tfrac43\tfrac{65536}{65535}<\lambda_1<2,\qquad
\tfrac{32}{31}\tfrac{65536}{65535}<\lambda_2<\tfrac{16}{15}
\]

therefore put both targets in the required interiors.

The failed primality condition can be identified exactly. The first chain in the first half has \(11/32<d<3/8\), since the reciprocal product of all later components is at least \(1-2^{2-17}\). Its first occupied positions are 2, 4 and 5, giving the labels 3, 11 and **21**. Thus prime terminal exponents, an arbitrarily sparse terminal sequence, disjointness, strict growth, two exact target multipliers and finite components are collectively insufficient without the arithmetic of intermediate prime vertices.

## The numerator for a finite collection of rays

Suppose a half consists of a finite core and finitely many infinite unary rays. Include initial segments through all marks and branching vertices in the core. Let \(P_i\) be its top on each continuing ray and \(R\) the product of its other top primes. Let \(H,t\) be its binary and five-valuations. For cumulative jumps \(K_{i,j}\) above \(P_i\), put \(x_i=P_i-\sum_{j\ge1}2^{-K_{i,j}}\). Cancellation inside the finite core gives

\[
W(\text{core})=\frac{2^H5^t}{R\prod_iP_i},\qquad
\prod_i x_i=\frac{2^{H+b}}{5^{T-t}R}. \tag{2}
\]

The second identity follows because the remaining ray products are \(P_i/x_i\). Its displayed fraction is reduced. In particular the numerator is a power of two and \(R\) is squarefree, odd and coprime to 5. The two halves' values of \(R\) are coprime.

Even this stronger rationality condition permits an explicit example with two infinite odd-integer rays in each half. Use terminal exponents \((r,s)=(2,17)\) for target \(\lambda_1\), and \((r,s)=(5,19)\) for \(\lambda_2\). All four terminals 3, 131071, 31 and 524287 are prime. Put

\[
d_s=2^{-s}\sqrt2,\qquad d_r=1-\frac1{\lambda(1-d_s)}.
\]

Both deficits are quadratic irrational. They lie in the binary intervals with leading positions \(s\) and \(r\) respectively, by the strict endpoint margins above. Read their digits as before to construct two infinite nonperiodic rays. Their reciprocal-mass product is exactly \((1-d_s)(1-d_r)=1/\lambda\). With just the two terminals in the core, (2) holds with \(R=1,\ t=0,\ H=r+s\). Reversing the labels by taking odd parts proves disjointness across all four rays. The first ray still encounters 21. Thus the numerator condition and prime starting terminals alone do not eliminate the disjoint-ray alternative.

## A consequence for the split with five-budgets 2 and 25

For an actual prime forest the path ending in 3 has mass at most \(32/21\). Its first larger prime is 11 or at least 17 because 5 is unavailable. With first prime at least 17, the Graham bound gives at most \((4/3)(18/16)\). After 11 the next larger prime is at least 43, since 21 is composite and 32 is even. This gives \((4/3)(12/11)(44/42)=32/21\). The same proof applies to a truncation of an infinite forest.

In a half missing 31, the other Mersenne-terminal exponents are 7 or at least 11 after accounting for 3 and excluding the five-rooted prime 7. Their total path mass is at most \(512/503\), since \(2^{1-7}+\sum_{r\ge11}2^{1-r}=9/512\). If all terminals with a shifted factor of 5 are at least 4096, each adds a factor at most \(4097/4095\). There are at most \(T\) of them.

The half with target \(5^{25}/2^{58}\) cannot contain 3. Since the two halves cannot both contain 31, the following two strict inequalities yield a contradiction under that terminal lower bound:

\[
\frac{32}{21}\frac{512}{503}\left(\frac{4097}{4095}\right)^2
 < \frac{25}{16}\frac{512}{513},\qquad
\frac{512}{503}\left(\frac{4097}{4095}\right)^{25}
 <\frac{5^{25}}{2^{58}}\frac{512}{513}.
\]

Consequently at least one half contains an ordinary prime \(p<4096\) with \(p+1=2^u5^v\), \(u,v\ge1\). The possibilities are 19, 79, 199, 499, 1249, 1279 and 1999. This applies to the limit and to the actual finite halves for \(m\ge21\) with these normalized exponents. Indeed the finite masses differ from their targets by factors between \(512/513\) and \(512/511\), and \((5^{25}/2^{58})(512/511)<4/3\).

The missing implication for a general bounded budget is control of \(H_0+\sum_{i\le j}h_i\) against the next terminal exponent, or a restriction on the actual intermediate primes strong enough to replace it. The argument gives no contradiction for arbitrary disjoint families of infinite prime rays. [Checked path and arithmetic lemmas](TerminalSpan.lean)
