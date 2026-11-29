# Two ordinary witnesses give a factorial square

Write \(C_m=\binom{2m}{m}\) and \(D_k(m)=m(m-1)\cdots(m-k+1)\). For any nonnegative integers \(m,d\),

\[
 D_{4d}(m)\mid C_m,\qquad D_{4d}(m+d)\mid C_{m+d}
 \quad\Longrightarrow\quad ((m+d)!)^2\mid(2m)! .
\]

The existence of one such pair for every \(d\) is equivalent to the full infinitude assertion in Erdős #727 and implies Erdős #396. The digital conditions required by the two original divisibilities are all contained in the two ordinary tests. No growth or density assumption on \(m\) enters this equivalence. [Complete Lean proof](lean/PairedEndpoints.lean) · [Erdős #727](https://www.erdosproblems.com/727) · [Erdős #396](https://www.erdosproblems.com/396)

## Arithmetic of the two endpoints

Put \(W=(m+1)\cdots(m+d)\) and \(U=2^d(2m+1)(2m+3)\cdots(2m+2d-1)\). Then \(WC_{m+d}=UC_m\). Fix a prime \(p\) and put \(b=v_p((2d)!)\). Either \(v_p(W)\le b\) or \(v_p(U)\le b\).

For odd \(p\), choose an entry of largest \(p\)-adic order among \(2m+1,\ldots,2m+2d\). Each other entry has order at most the order of its distance from the chosen one. The product of these distances divides \((2d-1)!\). The chosen entry belongs to one of the even and odd halves, so the other half has total order at most \(b\). At two, \(v_2(U)=d\le b\). The case \(d=0\) follows directly.

The lower endpoint contains a reserve of \((4d)!\) in \(C_m\), because \((4d)!\) divides every width-\(4d\) descending product. Thus \(v_p(C_m)\ge 2b\). If \(v_p(W)\le b\) this pays for \(W^2\). Otherwise \(v_p(U)\le b\). The upper descending product contains \(W\) and the width-\(3d\) descending product ending at \(m\). Its valuation is at least \(v_p(W)+b\). The recurrence therefore gives
\[
v_p(C_m)=v_p(W)+v_p(C_{m+d})-v_p(U)\ \ge\ 2v_p(W).
\]
This holds for every prime. Multiplication by \((m!)^2\) gives the stated factorial divisibility.

## Passing between the original problems

One pair at every width gives one factorial square at every width. Subwindows of a sufficiently wide square give arbitrarily many distinct starts for any fixed smaller width. Conversely a width-\(5d\) square at \(a\) gives width-\(4d\) squares at \(a\) and \(a+d\). A square gives the ordinary descending divisibility at its right endpoint, by the same binomial recurrence. The ordinary endpoints are \(a+4d\) and \(a+5d\), as required. The pre-existing formalization of subwindows and the implication from #727 to #396 builds on reductions by GlobalARB and mattdorman. [Earlier derivation and credits](https://github.com/kaleidoKurt/open-math-agents/blob/f24cca77cdec9c4d9d137b2313f5db3031a47d75/research/erdos396/hypothesis-h/formal/README.md)

For the registered density question the conclusion can be counted point by point. At \(d=k+2\ge19\), every pair yields \(a+i+1\mid C_{a+i+1}\) for \(0\le i<d\) at its lower member \(a\). A positive upper density of ordinary pairs at every prescribed distance therefore gives the registered moving-prime estimate. The population of pairs at these widths remains open. [Registered counting step](https://lefttosolve.com/p/Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R1.H2.R1.H2)
