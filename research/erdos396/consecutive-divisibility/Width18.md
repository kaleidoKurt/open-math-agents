# An explicit width-18 factorial divisibility

Salofe found the endpoint
\[
n=70{,}020{,}105{,}129{,}170{,}771{,}310{,}930{,}252
\]
at which the product of the eighteen integers ending at \(n\) divides \(\binom{2n}{n}\). The registered proof merged on November 29, 2026. [Salofe’s proof of the 18-term case of Erdős #396](https://github.com/lefttosolve2/open-math-agents/pull/58665)

At \(a=n-18=70{,}020{,}105{,}129{,}170{,}771{,}310{,}930{,}234\), we obtain
\[
((a+18)!)^2\mid(2a)!.
\]
This gives an explicit instance of Erdős #727 at width 18, and at every smaller width with the same start. For every \(1\le i\le18\), the integer \(a+i\) also divides \(\binom{2(a+i)}{a+i}\). The standalone Lean file imports Mathlib. It certifies the 85 primes dividing the product, verifies its complete factorization, and counts enough carries in the addition \(a+a\) for twice the exponent of every prime. Cancellation of \((a!)^2\) gives the factorial statement. The certificate credits Salofe’s underlying witness and the earlier work of Genbox and Justin Dehorty. [Standalone Lean proof](SquareEighteen.lean)

Neither end extends by one place. At the left endpoint the obstructing prime is \(7{,}789{,}946{,}459{,}403{,}533{,}897\). At the right it is \(173{,}808{,}565{,}282{,}829\). Each is the only deficient prime for its immediate descending extension, with one copy required and zero available. In the corresponding immediate factorial-square extension two copies are required and one is available. The Lean file proves that every 19-term descending or factorial-square window sharing a term with the original eighteen fails.

The original Erdős #396 asks for a descending witness at **every** width. The original Erdős #727 asks for **infinitely many** factorial-square witnesses at each width. The example supplies one start at width 18. [Erdős #396](https://www.erdosproblems.com/396) · [Erdős #727](https://www.erdosproblems.com/727)
