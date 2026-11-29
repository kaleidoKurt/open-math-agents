# Independent audit of the mixed prime-square root estimate

I checked the real-quadratic argument for the three radicands of the six-linear family. The draft proves the shrinking-arc estimate needed for the carry calculation. Its extra prime sieve on the good coordinate also gives zero limiting mass in fixed neighborhoods as their length decreases to zero. The first assertion by itself would not establish the second.

## A shorter reciprocity identity

Let the fixed chart give positive coprime integers a,b comparable to √p and a²−db²=κp. Let r be the lifted root whose reduction annihilates a+b√d. Set n=a²+db², so 2abr≡−n modulo p². For θ=(A+Bp)r/p² define W=d(A+Bp)n. Additive reciprocity converts 2dθ into W times the inverse of p² modulo ab, divided by ab, minus W/(abp²). The two CRT factors at a,b have numerators

    Aκ²/b³ − Bdκ/b      modulo a
    dAκ²/a³ + dBκ/a     modulo b.

Here each slash is a modular inverse. Indeed κp≡−db² modulo a and κp≡a² modulo b. These identities never require inverting κ or d modulo a. Reciprocating the two b-terms gives the exact identity modulo one

    2dθ ≡ [−dAκ²/b + a²(Aκ²/b³−2Bdκ/b)] / a³
          − W/(abp²) + dAκ²/(a³b) + dBκ/(ab).

In the bracket inversion is modulo a³. The remaining terms are O(1/p) with the fixed chart and frequencies. The fixed scalar 2d sends a small arc into an arc of at most 2d times its length. Thus this identity can replace all fixed valuation truncations and fixed-denominator residue partitions in the derivation. Exclude the finitely many primes dividing the leading coefficient when selecting the medium prime factor. I checked the exact congruence with rational arithmetic on 3,864 cases, including all three application radicands, and checked both prime-power components of the fifth finite difference on 360 unit inputs.

## Checks on the proof

- The real unit can place the first embedding above twice the square root of the absolute norm and below a fixed multiple of it. Both coordinates are then positive and comparable to √p, even when the norm is negative. Multiplying by two clears the denominator in the maximal order for each squarefree radicand. Dividing by the common gcd costs only a fixed factor since its square divides κ. In each chart the norm recovers p and the residue modulo p recovers the lifted root.
- With a=ℓm and ℓ simple, the three m-shifts kill the m³ component. The ℓ-shifts turn the remaining phase into a second derivative modulo ℓ. The empty subset of the three m-shifts supplies a pole of order three at zero. All positive subset shift indices have sum less than ℓ and hence none place a pole at zero. Adding a linear term in completion preserves the pole. At ℓ>3 a nonconstant Artin–Schreier difference cannot have a pole of that order. The complete sums therefore satisfy the classical rational Weil bound uniformly in frequency. [Cochrane and Pinner, §1](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf)
- The five translated intervals intersect in an interval. Four unit tests modulo m suffice because the first three shifts are multiples of m. Expanding those four tests leaves at most τ(m)⁴ arithmetic progressions with steps prime to ℓ. The shift range S^(η/4) still gives total displacement o(S) when an optional sieve step ≤S^(η/4) is included. The resulting absolute power saving is relative to S, sufficient for a sieve restricted to a suitably smaller positive power.
- The prime-norm upper sieve for exceptional a must retain its 1/log S factor. Omitting sieve primes dividing a produces a multiplicative weight of bounded second moment. The exceptional coordinates with a very large prime factor, only very small factors, or a repeated medium factor have relative density O(η) in the limit. Cauchy–Schwarz transfers this to O(√η) on the prime scale. [Koukoulopoulos, chapter 21](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)
- The good-coordinate count among all integer pairs in arcs of length log⁻²P is o(P/log P), sufficient for the application. Outside the arc the normalized geometric sum is O(log²P·p/X), and the quadratic perturbation is O(X²/p³). Both tend to zero on a fixed interior exponent cell. Summing the dyadic exceptional-prime bounds with weights 1/p gives o(1). For fixed neighborhoods the additional short upper sieve on the good coordinates is essential to the proof. Its fixed-arc contribution is bounded by a constant depending on η times the arc length; send the length to zero before sending η to zero.

## Consequences

Each recovered old coordinate saves (log(5/4))/8+(log(6/5))/16 = 0.03928804121…. All three give the six-linear family a lower survivor bound above 0.4541831 for the previously truncated tests. On a relative proportion above 0.0013536, the earlier unconditional large-prime sieve then confines every failure to X<p≤X^1.507. The previously stated independent-digit model for the entire large-prime range would cost 0.4011221…, but a bound for the actual arithmetic incidences remains open.

The same calculation for the four factors with d=73,57,97,105 at center 2 and two with d=97,193 at center 6 raises their respective small-prime-survivor bounds above 0.222658 and 0.112200. The large-prime model for these families costs 0.261624…; the known unconditional checked bounds remain insufficient for full four-site infinitude.
