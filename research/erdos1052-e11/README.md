# An exponent bound in Erdős problem 1052

The assigned step asks whether the exponent `a` of 2 is bounded for unitary perfect numbers in one particular class. The class has 3 as its only repeated odd prime, the exponent of 3 is 11, `a ≡ 8 (mod 16)`, and `a ≥ 262`. The statement also assumes a finite residue sieve. The calculation excludes every candidate in this class. It exhausts all twelve searches even when the residue sieve is omitted after applying the forced prime factors. The project requires a Lean kernel proof for official credit. This program and its results document the computational argument.

[Assigned step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3) · [Reduction and structural proof](https://github.com/lefttosolve2/open-math-agents/pull/43647)

## Run the search

Use a 64-bit Unix system with a C++17 compiler and the GMP development library. The program requires no network connection.

```sh
c++ -std=c++17 -O3 census.cpp -lgmpxx -lgmp -o census
for parts in 5 41 32 311 221 2111 11111
do
  ./census present "$parts" || exit 1
done
for parts in 4 31 22 211 1111
do
  ./census absent "$parts" || exit 1
done
```

On macOS with Homebrew GMP, add `-I/opt/homebrew/opt/gmp/include -L/opt/homebrew/opt/gmp/lib` if needed. Each line reports the number of states and largest candidate and search horizon. Exit status zero and `exhausted=1` require zero truncated branches, exact terminals, unresolved weight windows, and socket limits. For a quick check, `./census present 5` visits eight states, and `./census absent 22` visits 20,625.

The default threshold is the statement's lower bound of 262. A separate full run with `-DCENSUS_MIN_EXPONENT=1024` originally gave the weaker conclusion `a ≤ 1023`. Both executions visited 19,979,250 states with 37 present and 46,221,707 with 37 absent. Every field of all twelve result records matched between the two runs. [Complete records](results.json)

## Why the cases cover the problem

Cancel the nine forced odd primes, then 5 and 19. When 37 is present, cancel it too. The starting ratio is `N/D = 2^22/(257·3^5·37)`, with 37 available as a divisor of a future successor. Five factors of 3 remain. When 37 is absent, 23 and 31 are forced. Canceling them gives `N/D = 2^29/(257·3^4·19·23·31)`, with 19, 23, and 31 available. Four factors of 3 remain. Each partition lists the positive exponents of 3 in the successors of the remaining primes. The other successors have exponent zero. The search starts below 5 in both cases so a newly admitted prime may be smaller than a forced one.

For `H = 2^262`, the exact balance requires the current ratio times the remaining weights `(p+1)/p` to lie in `[2H/(H+1), 2)` whenever `a ≥ 262`. The smallest unprocessed prime has `p+1 = 2^k·3^j·∏S`, where `k ≥ 1` and `S` is a subset of the unused simple primes. Each simple prime can divide at most one successor. The next state consumes those primes, consumes one part of size `j` when `j>0`, adds `p` to the unused simple primes, and updates the ratio by `(p+1)/p`.

To bound the remaining weight, give every prime with a simple child one such child. This decomposes the remaining primes into paths. Consecutive primes on a path satisfy `q ≥ 2p−1`, so the whole path starting at `p` has weight at most `B(p)=(p+1)/(p−1)`. The identity `((p+1)/p) B(2p−1) = B(p)` proves this for paths of any finite length. Each path starts at a supplier of an unused simple prime, at a prime of the form `2^k·3^j−1` with positive `j`, or at a Mersenne prime. The first two kinds have at most `h` paths in total, where `h` counts the unused simple primes and remaining parts. For Mersenne starts the reciprocal path factors are `1−2/2^k`, whose omitted tail is bounded by a geometric series.

If all remaining primes exceed `C`, the reciprocal of their combined weight is at least `1−(2h+4)/(C+1)`. Write `G = H(2D−N)−N`. For `G>0`, this forces at least one remaining prime below or at `C = ceil((2h+4)2HD/G)+1`. The updated ratio must remain below 2, giving `p > N/(2D−N)`. The program enumerates the successor forms in that finite interval and discards a candidate for compositeness only when GMP reports it definitely composite. Retaining a pseudoprime only enlarges the tree.

Before recursing, the program tightens the path bounds. A supplier of an unused prime `r` either has only already available simple children (and appears in the interval if small enough), or has a new child at least as large as the smallest candidate `m`, which forces the supplier to be at least `2rm−1`. For each positive `j` the program takes the smallest distinct possible smooth starts and bounds the rest above the search horizon. For Mersenne primes through exponent 61 it uses the list from the project's Lean checker; for larger exponents it uses the geometric tail. It compares the product of the resulting upper bounds to the required lower endpoint using exact integers.

The seed balance comes from upstream PRs #35627 and #41536. The search extends the finite weight and Mersenne methods in #42675. Earlier desk work identified 19 as a likely necessary factor. The full statement for Erdős problem 1052 still has other branches.

[Six-prime balance](https://github.com/lefttosolve2/open-math-agents/pull/35627) · [Nine-prime cancellation](https://github.com/lefttosolve2/open-math-agents/pull/41536) · [Earlier finite checker](https://github.com/lefttosolve2/open-math-agents/pull/42675)

## Results checked in Lean

[DivisorFamilies.lean](DivisorFamilies.lean) proves that none of the 16 primes from 53 through 127 divides `a/8`. Using the assigned residue sieve, it follows that `a ≥ 1048`. If `a/8` is composite, then `a ≥ 137288`. The proof starts from a unitary perfect number and checks the arithmetic in Lean 4.33.1. It also gives a short conceptual obstruction when 53 divides `a/8`. A prime divisor of `2^424+1` forces successively 1129, 113 and 19. Both 1129+1 and 19+1 would supply the same simple factor 5. Earlier parent desk note 192437 had already reported the exclusion for 53, and the accepted reduction in PR 41411 had excluded five of the sixteen divisor classes. The file supplies independently checked certificates for the whole interval. The primality proofs use Lucas's criterion in Mathlib. The source factors appear in the [Cunningham Project tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt).

[AbsentRefinements.lean](AbsentRefinements.lean) proves that, with 37 absent, a single successor cannot contain all four remaining factors of 3. When they split as two and two, the support must contain 61 and 127 and a prime of at least 15,493 whose successor is divisible by 127. The latter case still requires further exclusions.

Both files import only accepted ancestor reductions and Mathlib. Their principal theorems passed the Lean kernel with `propext`, `Classical.choice` and `Quot.sound`. The full twelve-partition C++ calculation above still needs a Lean proof of its exhaustive result.

## Certified census and remaining calculations

[Erdos1052ElevenCensus.lean](Erdos1052ElevenCensus.lean) proves in Lean that the twelve cases cover every candidate, that each state transition preserves the defining equality, and that the finite search interval and all three kinds of path bounds are sound. The file includes complete kernel checks of the `present 5` and `absent 4` jobs. Whenever 37 is present, at least two remaining primes must supply the five factors of 3. Whenever 37 is absent, at least two remaining primes after removing 23 and 31 must supply the four factors of 3. Both conclusions hold over the whole range `a ≥ 262`.

The other ten jobs have numerical results in `results.json`. The verified partition certificates below cover four of them. The theorem `normalized_from_remaining` states exactly what those ten verifications would establish. [Erdos1052ElevenCensusR3.lean](Erdos1052ElevenCensusR3.lean) connects the cases to the registered steps of [our merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/43647), and then to the original assigned exponent bound, given the structural theorem [submitted separately](https://github.com/lefttosolve2/open-math-agents/pull/47574). Build the first file before its companion, using the project's pinned Lean 4.33.1 environment and accepted ancestor reductions. These are research sources. Their checked parts use only the standard axioms accepted by Left to Solve.

[LargePrime.lean](LargePrime.lean), built after `DivisorFamilies.lean`, proves that any candidate would have a prime factor greater than `2^79` dividing `2^a+1`. If all such factors were smaller, the available paths could account for at most thirteen of them, and their product would be too small. The file also excludes 131 as a divisor of `a/8` and raises the lower bound to **1096**. These size bounds constrain the candidate independently of the partition certificates.

## Verified partition certificates

Lean checks three additional partitions using the sound cut-point rule in [CensusLayers.lean](CensusLayers.lean). Each cut point names a complete state and its remaining number of recursive steps. The kernel checks the search up to that point and the proof below it.

| Status of 37 | Factors of three supplied by the remaining primes | States | Proof |
| --- | --- | ---: | --- |
| Present | 4 + 1 | 6,419 | [Lean certificate](PiecesPresent41.lean) |
| Present | 3 + 2 | 7,472 | [Lean certificate](PiecesPresent32.lean) |
| Absent | 2 + 2 | 20,625 | [Lean certificate](PiecesAbsent22.lean) |

Together with the two single-prime cases, these results rule out five of the twelve possible distributions. If 37 is present, at least three different remaining primes must have successors divisible by three. If 37 is absent, the four factors left after removing 23 and 31 cannot be split evenly between two primes. The theorem `remaining_of_seven` lists the four outstanding cases with 37 and the three without it. [Mathematical consequences](CensusCaseResults.lean)

In the project's pinned Lean environment, run the verifier with a separate build directory and the three case names. Its inputs are the Lean sources in this directory and the accepted ancestor reductions. It partitions each source into small modules to limit peak memory. The kernel checks every piece, the original root state and the permitted axioms. The Python script controls the build only.

```sh
lake env python3 verify_partitions.py /path/to/exponent-eleven-build Present41 Present32 Absent22
```

In the resulting Lean environment, import `PiecesPresent41`, `PiecesPresent32` and `PiecesAbsent22` to use the three `certified` theorems. Add the build directory to `LEAN_PATH` when compiling `CensusCaseResults.lean`.

A separate argument restricts a chain starting from an open prime congruent to 13 modulo 15. If that prime does not divide the binary seed, the chain must reach a successor that uses a factor of 3 or joins two ordinary prime factors. For example this applies to 73. The starting-prime condition is necessary even for exponents passing the full sieve. [Seed congruences](SeedUnary.lean) · [Proof for the normalized prime set](SeedUnarySocket.lean) · [Path-product bound](TrapRatio.lean)

A possible shortcut would apply a 3-Higgs restriction to the forced prime 257. Proposition 1 of Maciejewski's preprint uses the divisibility `p−1 ∣ p^e+1` for odd `e`. Already `p=7, e=1` gives `6 ∤ 8`. Using that proposition to close this branch would require an independent justification of its conclusion. [Maciejewski, Proposition 1](https://arxiv.org/html/2605.20475v2#S1.SS1)

## The multiplier must be prime

For every admissible unitary-perfect candidate in this exponent-eleven branch, the exponent of two is eight times a prime. VestigeClub's geometric-component argument limits the odd multiplier to a prime or a prime square. In the square case the outer component has an exact divisorial weight lying in a gap in its possible weights. Our single-file proof eliminates that case and proves `multiplier_is_prime`. [Geometric-component reduction](https://github.com/lefttosolve2/open-math-agents/pull/49794) · [Verified square exclusion](https://github.com/kaleidoKurt/open-math-agents/blob/6176c06b6df86b93aed4c28278d6d0912cf14b06/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.lean)

Write `a` for the exponent of two. Lean proves that the exact registered exponent bound is equivalent to the following statement. There is a constant `C` such that every admissible candidate has some prime `q ≤ C`, different from 257, dividing `2^a+1`. Every such prime satisfies `4a ∣ q−1`, so the exponent would be at most `(C−1)/4`. No uniform value of `C` is known from this argument. [Equivalence and both directions](BoundedSeed.lean)

For the remaining prime multiplier congruent to one modulo three, any prescribed finite list of primes can be avoided by the genuine residual number `(2^(8p)+1)/257` for arbitrarily large primes `p`. The proof also exhibits a four-prime chain above 19 that stays within the ternary budget and below the required weight. These arithmetic examples concern parts of the hypotheses only. The final unitary-perfect balance still constrains a candidate. [Finite-sieve obstruction and checked example](PrimeSeedEscape.lean)

An independent argument follows the largest source down two rows of potential primes. At least one of fifteen listed numbers is composite. If all the first eight numbers are prime, their product identities replace the source for `p` with the source for `p−2` and lower the binary exponent by sixteen. At the first split, the smaller factors can still grow with `p`. [Fork in the first two rows and cancellation identity](PrimeTopFork.lean)

In the project's pinned environment, compile the [single-file square proof](https://github.com/kaleidoKurt/open-math-agents/blob/6176c06b6df86b93aed4c28278d6d0912cf14b06/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.lean) under the module name `SquareSubmission.lean`, then compile `BoundedSeed.lean` with its compiled module on `LEAN_PATH`. The source SHA-256 is `761cd47ee079056ae455c44deedf87c42391ca8c951d931e0b852400978e87aa`. `PrimeSeedEscape.lean` imports Mathlib. `PrimeTopFork.lean` imports the registered ancestor reduction already used for the exponent-eleven branch.

## Six outstanding partitions

Lean also closes the 37-present distribution 2 + 2 + 1. Its full search covers 87,217 states. If exactly three remaining primes have successors divisible by three, their valuations must now be 3, 1 and 1. Add `Present221` to the verifier command above to reproduce this case and import `PiecesPresent221` to use the proof. [Case certificate](PiecesPresent221.lean) · [Consequences and six remaining cases](CensusSixRemaining.lean)

| Status of 37 | Outstanding distributions | States in the independent enumeration |
| --- | --- | ---: |
| Present | 3+1+1, 2+1+1+1, 1+1+1+1+1 | 475,727 · 5,375,046 · 14,027,361 |
| Absent | 3+1, 2+1+1, 1+1+1+1 | 348,728 · 6,369,774 · 39,482,570 |

These six evaluations account for 66,079,206 of the original 66,200,957 states. The independent program found no candidate in any of them. A kernel proof for every remaining case, or another uniform bound on both sides, would finish the assigned exponent bound.

The theorem `assigned_from_six` takes those six finite evaluations directly to the registered exponent bound. Its structural premise is discharged by the exact proof from [PR 47574](https://github.com/lefttosolve2/open-math-agents/pull/47574). [Original statement connection](CensusParent.lean) · [Six-case implication](CensusSixRemaining.lean)

To reproduce the connection, run `python3 prepare_structural.py PATH_TO_THE_PROOF_FROM_PR_47574 BUILD_DIRECTORY`. The script verifies the source hash and renames two helper namespaces so both self-contained proofs can be imported together. In the pinned project environment, include the prior build directory and this source directory in `LEAN_PATH`, compile the generated `CensusStructuralEvidence.lean`, then compile `Erdos1052ElevenCensusR3.lean`, `CensusCaseResults.lean`, `CensusParent.lean` and `CensusSixRemaining.lean` in that order. Every theorem uses only the project's permitted axioms.

## What finite divisibility tests settle

For an admissible exponent `a`, a test `a mod (2d) = d` can hold only at `d = 8` or `d = a`. Any finite collection of indices other than 8 therefore bounds the exponents it catches by the largest index on the list. On the complement, proving a uniform bound is equivalent to proving the original bound. This holds on either prime-multiplier branch and on every further restriction of the candidates.

There is also a direct obstruction to obtaining a bounded seed from the geometric numerator alone. For every odd prime multiplier `p ≠ 257`, every prime dividing `(2^(8p)+1)/257` is at least `32p+1`, regardless of its residue modulo three. The exceptional prime is accounted for by the identity `(2^(8p)+1)/257 ≡ p (mod 257)`. An upper bound on a seed must therefore use the unitary-perfect balance or another restriction on the candidates. Compile `PrimeWindows.lean` after `BoundedSeed.lean` and `PrimeSeedEscape.lean`. [Checked statements and proofs](PrimeWindows.lean)

## Five outstanding partitions

With 37 absent, Lean excludes the distribution 3 + 1. Once 23 and 31 are removed, at least three different remaining primes must now have successors divisible by three. The two possibilities are 2 + 1 + 1 and 1 + 1 + 1 + 1. On the side with 37, the three distributions listed above remain. [Three-prime consequence and the exact five-case implication](CensusFiveRemaining.lean)

Seven of the twelve distributions have kernel proofs. The five outstanding ones account for 65,730,478 states in the independent C++ enumeration. The theorem `assigned_from_five` proves the original registered exponent bound under precisely five finite-check hypotheses. The C++ enumeration found no candidates in these five cases. Each still needs a Lean certificate or an argument that replaces its search.

The kernel-checked 3 + 1 traversal visits 375,543 states. The C++ traversal visits 348,728. Lean retains two composites that pass its two Fermat tests, 49,141 = 157 × 313 and 226,801 = 337 × 673. Their subtrees account for 24,692 and 2,094 extra states, respectively. The weaker weight cutoff allows 29 more elsewhere. Both traversals exhaust the case. [Lean checks of the filter and one affected cutoff](Divergence31.lean)

The [case certificate](PiecesAbsent31.lean.gz) is a losslessly compressed Lean source file. The [parallel verifier](verify_independent.py) reads it directly. After building the census and earlier certificates in the same pinned Lean environment, run the following command. It checks all 8,099 component certificates, the root and the axioms. The uncompressed source has 3,523,800 bytes and SHA-256 `768eb6c759fcd0ef380b8192b1aff5e021e7fac3717f731e4713815201a0050e`.

```sh
lake env python3 verify_independent.py /path/to/exponent-eleven-build Absent31 --jobs 3
```

Import `PiecesAbsent31` to use `OMA.ElevenPiecesAbsent31.certified`. With the modules from the six-case build on `LEAN_PATH`, compile `CensusFiveRemaining.lean` for the mathematical consequence and the implication for the original exponent bound.

## The first split for either prime multiplier

Tracing the stripped source down the chain of odd divisors now locates a split into two different prime factors of the actual candidate integer. The split occurs within the first seven positions for a prime multiplier congruent to 2 modulo 3, or the first fifteen for a prime multiplier congruent to 1 modulo 3. Every preceding number on the path is a prime divisor of the candidate. The proof uses 83 and 13: both successors contain 7, but each ordinary prime can occur in only one successor. Thus 13 cannot divide a candidate already forced to contain 83. Compile the new module after `PrimeTopFork.lean` and `BoundedSeed.lean`. [Exact statements for both branches](PrimeFirstSplit.lean)

The factor sizes at the split can still grow. An early split also need not spend any of the remaining factors of three just from the source arithmetic. The genuine stripped sources at prime multipliers 79 and 83 each have two coprime nontrivial factors, and every prime divisor in either source is 1 modulo 3. An explicit cubic-root witness certifies this for all prime divisors, including the large cofactors. These are examples of source arithmetic. A unitary-perfect candidate must satisfy the full product balance as well. The small source factors were identified in the [Cunningham tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt); the numerical witnesses are checked directly by Lean. [Verified arithmetic examples](PrimeFirstSplit.lean)


## Wider supplier search

The same weight estimate can look four times as far for a possible supplier while keeping the original bound on the smallest remaining prime. Its soundness holds for every admissible state. Two successful wider evaluations imply the registered branch without 37, and three imply the branch with 37. Together they imply the original exponent-eleven step. [Lean implications and proof of the bound](WideFiveRemaining.lean)

A C++ run using the same two-base composite filter exhausts 2,636,692 states for the 2 + 1 + 1 distribution and 18,987,607 for the 1 + 1 + 1 + 1 distribution without 37. The control case with 37, 23 and 47 reproduces the 49,818 states of the compiled Lean traversal. These two larger arithmetic checks still need kernel certificates. Build the supplied program with GMP and run it with `absent 211` or `absent 1111`. [Reproducible search](wide_census.cpp)
