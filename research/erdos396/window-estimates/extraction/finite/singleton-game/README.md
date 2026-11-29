# Blocking triples of sites that divide their own central binomial coefficient

Write \(\kappa_p(x)=v_p\binom{2x}{x}\). The offset \(t\ge0\) corresponds to the actual site \(n-t\). In the singular-prime limit, assign each active odd prime \(p\) one nonnegative anchor \(h_p\) and carry count \(c_p\). For \(b=t-h_p-1\ge0\) this prime obstructs the site exactly when \(c_p+\kappa_p(b)<v_p(2b+1)\). This follows from the central-binomial ratio at the half-integer anchor and \(v_p(n-t)\to v_p(2b+1)\). The most adverse free assignment uses \(c_p=0\). An obstructed triple start \(s\) has an obstructed singleton in \(\{s,s+1,s+2\}\). [Singular-prime reduction](https://github.com/kaleidoKurt/open-math-agents/blob/33e4391eb30e09d6f036ea936afb6a8334f70889/research/erdos396/window-estimates/height/SubwindowExtraction.md)

Every triple start \(0\le s\le999998\) is obstructed in one explicit free assignment. It uses 43,533 odd primes, the largest 526,157, and hits 632,701 singleton sites in \(0\le t\le10^6\). Thus no universal finite menu of triples in these one million initial offsets works for the unconstrained anchor model. An infinite cover or its realization in an unbounded sequence of genuine descending endpoints remains open.

For \(t=h+(p+1)/2+pm\), one has \(\kappa_p(b)=\kappa_p(m)\) and \(v_p(2b+1)=1+v_p(2m+1)\). For the first uncovered triple choose the next odd prime and place its first failed singleton at the latest site of the triple. The computation verified that this gives \(h\ge0\) at every step. The independent Python replay reads the assignments, checks primality and uniqueness, evaluates the original singleton predicate by Legendre's formula, and checks all triples. The compactness implication in the opposite direction is elementary. At horizon \(T\) only primes \(p\le2T-1\) matter and each prime has at most \(T\) relevant anchors plus the inactive state. Hence covers for every finite horizon would yield an infinite free cover by diagonal extraction. [Greedy program](./cover.cpp) · [Independent verifier](./replay.py)

## Exact finite prime budgets

| Maximum active singular primes | Largest possible value of the first unobstructed triple start |
|---:|---:|
| 1 | 6 |
| 2 | 16 |
| 3 | 33 |
| 4 | 47 |
| 5 | 62 |
| 6 | 89 |
| 7 | 114 |

These numbers concern a bound on all active primes. Primes of positive residual carry can affect cases \(v_p(2b+1)\ge2\) and cannot simply be discarded from a finite horizon. At the first uncovered triple \(s,s+1,s+2\), a covering continuation must add an unused odd prime \(p\le2s+3\) and an anchor making at least one of these three sites fail. Branching over exactly those choices is exhaustive by induction. A horizon of 220 was sufficient, with an explicit error if any branch exhausts it. At budget seven the computation visited 957,518,376 nodes; anchors attaining 114 are \((3,0),(7,3),(13,2),(5,13),(31,2),(11,37),(17,13)\). Independent Python using the integer binomial coefficient checked the first four budgets. [Exhaustive search](./budget.cpp) · [Small-budget cross-check](./small_exact.py)

**Actual counterexample to a two-prime implication.** At \(n=11047747234406\) the demand and supply of the width-18 descending test are \(9,17\) at \(p=3\) and \(3,4\) at \(p=7\). The sites \(n-t\) fail their self test at 3 or 7 exactly at \(t=2,5,8,11,14,15\) in \(0\le t\le17\), blocking all sixteen starts. The free anchors \((3,0),(7,4)\) are realized, with zero residual carry and respective half-integer approximation depths 17 and 5. The full descending test fails at 233, which divides \(n\) but has zero carries. [Independent arithmetic check](./actual.py)

## How this differs from the squared-triple game

At every \(p\ge7\) the two predicates actually agree after aligning the three offsets. At a squared coordinate \(i=1,2,3\) suppose \(e=v_p(2(b-i)+1)>0\). There can be only one such coordinate at this prime and \(b-i\ge0\). Write \(b-i=p^e u+(p^e-1)/2\). Its low \(e\) digits are all half, and none carries on doubling. Adding \(i\le(p-1)/2\) makes every one of those digits carry on doubling, without changing \(u\). Since \(e\) is exact, the units digit of \(u\) differs from \((p-1)/2\). The incoming one from the low block therefore makes no difference to the outgoing carry at that digit or at any higher digit. This gives \(\kappa_p(b)=e+\kappa_p(b-i)\). The squared failure \(c_p+\kappa_p(b)<2e\) at that coordinate is precisely the singleton failure \(c_p+\kappa_p(b-i)<e\). The primes 3 and 5 and the initial range matter. For example, blocking the initial triple in the singleton game forces \(h_3=0,\ c_3=0\).

## A growing lower bound on the number of active primes

For \(a\in[1/2,1]\) define
\[
  T_2=\sum_{h=2}^{\infty}2^{1-h}\log(1+1/h)=0.3225206651\ldots,\qquad
  a_*=\tfrac12\exp(1/3-T_2)=0.5054356681\ldots.
\]
For every \(1/2<a<a_*\), any free assignment covering every triple through \(T\) uses at least \((1/3-T_2-\log(2a)-o(1))T^a\) distinct primes exceeding \(T^a\) with zero residual carry. This is uniform even when the assignments vary with \(T\). In particular an infinite cover requires a set of singular zero-carry primes whose counting function has upper power exponent at least \(a_*\). It also needs a supply of them throughout these expanding windows, since the lower bound holds at every sufficiently large \(T\) (with primes at most \(2T\)).

Partition the first \(T\) offsets into disjoint triples. A cover needs at least \(T/3-O(1)\) failed sites. The cases \(p^2\mid2b+1\) cause a total \(o(T)\) failures uniformly in the anchors. For \(p>A\) count at most \(T/p^2+1\) per prime with \(p\le\sqrt{2T+1}\); take \(T\to\infty\), then \(A\to\infty\). For fixed \(p\le A\), discard sites \(p^d\mid2b+1\), of upper proportion at most \(p^{-d}\). All other failures have fewer than \(d\) carries. Uniformly in the anchor, their \(b\) lie among the integers in \([0,T]\) with fewer than \(d\) carries, a set of density zero by counting upper-half digits. Now let \(d\to\infty\).

For an exact first power, the failed \(b=(p-1)/2+pm\) require \(\kappa_p(m)=0\), and \(m\le T/p\). On the band \(T^{1/(h+1)}<p\le T^{1/h}\), \(h\ge2\), count admissible \(m\) using blocks of length \(p^{h-1}\), each admitting \(((p+1)/2)^{h-1}\) low-digit words. For each fixed \(h\), trimming the two exponent endpoints by a fixed small amount gives at most \((2^{1-h}+o(1))T/p\) on the interior. Indeed there are \(T/p^h+O(1)\) blocks, with \(T/p^h\to\infty\) uniformly there. Mertens bounds the discarded edge mass by a quantity tending to zero with the trim. The contribution per \(T\) therefore has limsup at most \(2^{1-h}\log(1+1/h)\). The tail is uniform in \(h\) since \(T/p^h\ge1\), \((p+1)/(2p)\le2/3\), and each band's reciprocal mass is bounded absolutely. Thus primes \(p\le\sqrt T\) cost at most \((T_2+o(1))T\). One can verify \(T_2<1/3\) without decimals by using \(\log(1+x)\le x-x^2/2+x^3/3\) for \(2\le h\le8\) and \(1/h\le1/9\) beyond 8.

For \(\sqrt T<p\le T^a\) count every admissible congruence, costing at most \((\log(2a)+o(1))T\) by Mertens. Only primes with \(c_p=0\) can account for the remaining positive proportion, since \(p>T^a>\sqrt{2T+1}\) for large \(T\). Each such prime marks at most \(T^{1-a}+1\) sites. Division proves the budget. This argument counts sites without assuming independent primes or independent offsets.

To reproduce the million-offset certificate, compile `cover.cpp` with a C++17 compiler and run `./cover 1000000 suffixes.txt` in a scratch directory. Run `python3 replay.py 1000000 suffixes.txt` to check the generated assignments independently.
