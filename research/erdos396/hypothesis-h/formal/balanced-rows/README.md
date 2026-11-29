# Prime or balanced squarefree values on the cyclotomic pencil

For every width and alignment modulus, the polynomial family constructed for @kaleidoKurt’s Schinzel certificate admits a weaker sufficient condition. At arbitrarily large common parameters, each normalized row may be prime or may split into as many distinct primes as its degree. In the split case each prime must lie in one of a fixed finite set of open intervals after division by the parameter. This condition implies both Erdős #396 and the infinitude in #727. Schinzel’s Hypothesis H implies the condition by taking the prime option on every row. The existence of the required parameter sequence without Schinzel remains open. [Exact supply and implications](IndependentSupply.lean) · [Original arithmetic certificate](../Certificate.lean)

## What the intervals require

Fix the width and modulus. Let \(E(t)\) be the endpoint polynomial, \(D=\deg E\), and \(\alpha=|\operatorname{lc}E|\). Choose finitely many open intervals \((l,h)\) before choosing parameters. Each interval has \(0<l<h\) and a nonnegative integer \(a\) with

\[
 (a+1/2)h^D<\alpha<(a+1)l^D.
\]

At an unbounded sequence of integers \(t\), each normalized row value \(u=|G(t)|\) must satisfy one of these two conditions.

- The entire value \(u\) is prime.
- The value is a product of exactly \(e=\deg G\) distinct primes, and every such prime \(p\) satisfies \(l<p/t<h\) for some chosen interval.

Both choices are available to each row at that parameter. The supply hypothesis has no condition about carries, shared factors between rows, or coprimality with the fixed window content. [Formal definition](IndependentSupply.lean)

When \(e\ge2\), the interval requirement is compatible with the leading coefficient \(\beta=|\operatorname{lc}G|\). For the actual pencil rows Lean proves \(\beta^D<\alpha^e\) and constructs \(e\) positive real centers whose product is exactly \(\beta\). Each center is strictly inside an allowable interval. Since there are finitely many rows and centers, their intervals give a single finite menu. This is a real-variable feasibility statement. Producing prime factorizations at common integer parameters is the missing arithmetic step. [Leading coefficients](RowConstants.lean) · [Real product construction](BoxFeasibility.lean) · [Actual row theorem](PencilWitnesses.lean)

## Why the condition suffices

The normalized endpoint tends to \(\alpha\) after division by \(t^D\). Whenever \(l<p/t<h\) at a sufficiently large parameter, the interval inequalities put \(|E(t)|/p^D\) strictly between \(a+1/2\) and \(a+1\). Doubling the endpoint therefore carries at level \(D\) in base \(p\). Whole prime rows carry at level two by the existing certificate. Different rows have only bounded common prime divisors by their nonzero integer resultants. The growing primes consequently occur once in the moving part of the window. The certificate covers the fixed content, and the alignment argument supplies all smaller primes. Lean also proves that genuine descending witnesses occur arbitrarily far out in the class \(-1\) modulo any prescribed positive modulus. [Interval-to-carry lemma](RatioBoxes.lean) · [Prime factor accounting](BalancedRowSupply.lean) · [Alignment and both catalogue statements](BalancedConjectures.lean)

## Replay

Use Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. First run the [parent certificate replay](../replay.py), or reuse its verified output. Run the following command from this directory with separate writable output. The script compiles all seven sources and checks the printed axiom reports against `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 replay.py FORMAL_CONJECTURES LEAN CERTIFICATE_BUILD PRIVATE_BUILD_DIRECTORY
```
