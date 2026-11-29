# Finite prime-weight test for four consecutive factorial factors

In the largest exhaustive interval, the actual prime failures had mean **0.300257** per eligible parameter. The local cofactor calculation on the same divisors and carry signs gave **0.299654**. Their difference lies between 0.00059728 and 0.00060831. The proposed limiting inequality allows a signed difference of about 0.053061. All five finite comparisons were below it. Its asymptotic validity remains open. [Six-linear family](../LandSixLinear.md) · [Conditional 0.4011221 model](https://github.com/kaleidoKurt/open-math-agents/blob/b24ef2b6c812117c134f9e0248040630e6c50baf/research/erdos396/window-estimates/extraction/finite/four-sites/QuadraticPrimeAudit.md) · [Revised 0.4541831 allowance](../mixed-roots/IndependentAudit.md)

## Counts and sample selection

Take every integer a=39,191,040j+16,273 in X<a≤2X in each of the first four windows. Put m=(a²−14,185)/216, N=(m²−2,521)/840 and n=N−1. Each complete success satisfies ((n+4)!)² | (2n)!. The three residual rows are m−1 at N+3 and F±=m+108±a at N. The verifier counted each deficient prime once and checked that these rows exhausted the failures above X.

| X | Points checked | Passed all p≤X | Complete successes | Failures above X per point | Per small-prime survivor | Signed discrepancy |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2³² | 110 | 42 | 30 | 0.209091 | 0.285714 | [−0.073182, −0.073170] |
| 2³⁴ | 438 | 143 | 101 | 0.289954 | 0.342657 | [0.004412, 0.004423] |
| 2³⁶ | 1,753 | 607 | 441 | 0.292641 | 0.304778 | [0.004063, 0.004075] |
| 2³⁸ | 7,014 | 2,505 | 1,786 | 0.300257 | 0.320559 | [0.000597, 0.000609] |
| 2⁴², sampled | 1,024 | 394 | 275 | 0.304747 | 0.337642 | [−0.010244, −0.010231] |

At X=2⁴² the 112,221 eligible indices were divided into 1,024 contiguous strata of sizes 109 or 110. One index was drawn uniformly per stratum using seed 396727. Counts are actual sample counts. Means weight each observation by its stratum size. The signed interval bounds numerical error for the sample estimate. Sampling uncertainty remains.

## The comparison on actual divisors

For each raw row value F remove all powers of 2, 3, 5, 7 and the discriminant prime D, giving f. Here D=14,401 for m−1 and D=2,521 on the two other rows. For each b dividing f with u=f/b>X, the mark is one if the residues of the site q modulo both u² and u³ are below half the respective modulus. The first digit is zero and the higher levels are empty in these windows.

The signed discrepancy is the per-parameter sum of the marks times [Λ(u)−A(b)/C]/log u. The numerator Λ(u) equals log p at a prime power u=pᵉ and zero elsewhere. A(b) is the product of (ℓ−1)/(ℓ−2) over primes dividing b. For the quadratic character χ modulo D, put ν(ℓ)=1+χ(ℓ) at good primes and zero at removed primes. Then

    C = L(1,χ) ∏ℓ (1−1/ℓ)(1−χ(ℓ)/ℓ)/(1−ν(ℓ)/ℓ).

The verifier bounds the periodic character series by summation by parts. It uses all Euler factors through B=100,000, with the remaining product between (B−1)/B and (B−1)/(B−2). Integer intervals enclose all normalizations and reciprocal logarithms. There were no marked proper prime powers in the independent discovery replay. [Local weight derivation](../LandSignedSieve.md)

| X=2³⁸ row | Incident primes | Failed primes | Candidate divisors | Marked divisors | Prime mean | Local mean |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| m−1 | 3,996 | 411 | 28,315 | 2,559 | 0.058597 | 0.055094 |
| F+ | 4,007 | 748 | 24,588 | 4,129 | 0.106644 | 0.108739 |
| F− | 4,052 | 947 | 24,508 | 5,303 | 0.135016 | 0.135821 |

Only 13 of the 3,514 incidences above X³ᐟ² failed, all on m−1. On F+ the initial second-digit numerator residue is 700 modulo 840. The negative perturbation must exceed 280 to leave the upper half. On F− the positive perturbation must reach the next half boundary. Using those exact distances at the observed incident primes, and fair digits where they can still vary, gives 0.290597 per parameter. Using the actual second digits and randomizing only the cycling third digits gives 0.296550. Finite-size effects account for much of the difference from the asymptotic heuristic in this interval.

## Replay

Run `python3 -IBS verify.py` from this folder. The verifier regenerates the sample selection and checks every constituent factorization against the polynomial identities. It proves all prime labels with the published deterministic twelve-base test in its strict range, checks the factorial valuations, and recomputes the signed discrepancy by enumerating every divisor. It also checks a separate recursive Lucas certificate for the 35 support primes of the complete witness at n=9,637,275,309,089,536,141,319,505,653,504,747,592,254,051. The replay uses Python’s standard library and writes no files. [Verifier](verify.py) · [Certificate](certificate.json.gz) · [Sorenson and Webster’s pseudoprime bound](https://doi.org/10.1090/mcom/3134)
