# A quantitative cutoff for the squared-window comparison

Fix a positive integer L. Write B(m) for binomial(2m,m) and W(a) for the product of a+1 through a+L. The target asks for positive upper natural density of starts satisfying vₚ(B(a)) ≥ 2vₚ(W(a)) at all primes p > 2L. Everything below holds for each fixed L, without using a previous witness.

If p > 2L divides m = a+i with 1 ≤ i ≤ L, it divides no other window term. Write e = vₚ(m). Multiplying the recurrence B(t)/B(t−1) = 2(2t−1)/t from a+1 through m gives vₚ(B(a)) = vₚ(B(m))+e. No numerator encountered is divisible by p because its odd factor is congruent modulo p to one of −1, −3, …, −(2i−1). The large-prime squared test is therefore equivalent to the individual test vₚ(B(m)) ≥ vₚ(m).

## The size of the omitted small-prime set

For integer r ≥ 2 and real X tending to infinity, let A(L,r,X) count starts 1 ≤ a ≤ X with at least one failed comparison at 2L < p ≤ X^(1/r). Define

    T(r) = sum over h ≥ r of 2^(1−h) log(1+1/h),
    J(r) = sum over h ≥ r of 2^(1−floor(h/2)) log(1+1/h).

Then

    L T(r) − L² J(r)² ≤ liminf A(L,r,X)/X
                         ≤ limsup A(L,r,X)/X ≤ L T(r).

In particular both bounds are asymptotic to L·2^(2−r)/r as r tends to infinity with L fixed. This approximation concerns the small-prime failure union on all starts. Its intersection with an independently selected set of starts can be different.

**Multiplicities.** Replacing a failed comparison at m by p dividing m and p not dividing B(m) changes the normalized first moment by o(1). For p > B, the difference requires p² dividing m, whose total incidence over all such primes is at most X times the sum of 1/p², up to bounded endpoints. For p ≤ B fixed, first discard vₚ(m) ≥ k at density at most p^(−k). If vₚ(m) < k, fewer than k carries are needed for a failure. In arbitrarily long fixed-length base-p blocks the count of digits greater than (p−1)/2 tends to infinity outside a set of vanishing density, by the elementary binomial count on complete residue blocks. First take X to infinity, then the block length and k to infinity, then B to infinity. The finitely many endpoint shifts make no difference to any limiting mean: at most O(L log X) incidences are changed per shift. The same argument removes the finitely many primes p ≤ 2L.

**One prime.** For fixed h ≥ 2 consider X^(1/(h+1)) < p ≤ X^(1/h). An integer m = pb has no carry in m+m exactly when all base-p digits of b are at most (p−1)/2. Write b = cp^(h−1)+v with 0 ≤ v < p^(h−1) and Y = X/pʰ. For η > 0 first restrict to X^(1/(h+1−η)) ≤ p ≤ X^(1/(h+η)). Thus p^η ≤ Y ≤ p^(1−η). For large X the top digit of every complete b-block is unrestricted, since c ≤ Y < p/2, and the number of complete blocks is asymptotic to Y. Each block has exactly ((p+1)/2)^(h−1) admissible residuals. The omitted partial block is negligible uniformly on this restricted band. Consequently the incidence is (1+o(1))·2^(1−h)X/p there. On the remaining edge intervals, the unrestricted bound X/p suffices. The prime harmonic sum on the full band tends to log(1+1/h), while the edge contributions disappear as η tends to zero. This yields the stated h-th summand in the limiting first moment.

**Uniform tail.** Throughout the full band Y ≥ 1. The total number of blocks, including the partial block, is at most 2Y. Thus the incidence at any odd p is at most 2(X/p)(2/3)^(h−1). The harmonic sum of the primes in every such band is bounded by an absolute constant, uniformly in X and h: the upper endpoint is at most the square of the lower endpoint, so Mertens' theorem suffices, with the finitely small endpoints handled directly. The sum over h ≥ H is consequently uniformly small. The first moment for all L shifts tends to L T(r).

**Two-prime overlaps.** Let p and q be distinct odd primes from bands h and j, and let them hit any specified two shifts, which may be the same shift. Put s = floor(h/2), t = floor(j/2). A no-carry hit implies zero at the units digit and allowed lower-half digits at the next s−1 positions for p, and simultaneously at the next t−1 positions for q. The modulus Q = pˢqᵗ is at most X. The Chinese remainder theorem and the bound X/Q+1 ≤ 2X/Q per residue class give joint incidence divided by X at most

    2/(pq) × ((p+1)/(2p))^(s−1) × ((q+1)/(2q))^(t−1).

For fixed bands the ratios tend to 1/2. The same Mertens and geometric-tail reasoning works uniformly with these halved digit budgets. Different shifts of the same p > 2L are disjoint. Summing over unordered pairs and L shifts bounds the normalized sum of pair intersections by L²J(r)² in the limit. The first two Bonferroni bounds give the displayed result. Finally, T(r) is asymptotic to 2^(2−r)/r and J(r) = O(2^(−r/2)/r) by summing a geometric series. In fact J(2r) = T(r) exactly by grouping adjacent bands.

## A sufficient condition at one finite cutoff

Let H(L,r) be the upper density along 1 ≤ a ≤ X of starts clearing all comparisons at p > max(2L,X^(1/r)). Let D(L) be the desired upper density clearing all p > 2L. Comparing the two sets for each X gives

    H(L,r) − L T(r) ≤ D(L) ≤ H(L,r).

Thus a single r with H(L,r) > L T(r) suffices. Equivalently D(L) = lim H(L,r) as r tends to infinity. The elementary upper bound T(r) < 2^(2−r)/r has no unspecified constant. For L=19 and r=64 the exact series gives L T(r) ≈ 6.293 × 10^(−20).

For fixed r the large-prime predicate can ignore p² dividing a window term at density cost o(1). It can also ignore primes with X^(1/r) < p ≤ (2X+2L)^(1/r), whose reciprocal sum tends to zero. It then needs only the cutoff positions 2 through r−1 in the Kummer test of each hit term m. A prime above sqrt(2X+2L) dividing any m is fatal, so a positive H(L,r) already requires positive upper density of length-L square-root-smooth windows, up to the negligible constant-factor band at sqrt(X). Neither the finite seed nor an unquantified infinite sequence of smooth windows supplies that density.

## Why starting with smooth windows and subtracting all small-prime failures fails

Fix L ≥ 2 and any real u ≥ 2. Let S(L,u,X) count starts for which every window term is X^(1/u)-smooth. Let A(L,u,X) count unrestricted starts with a failed prime at 2L < p ≤ X^(1/u). Then

    limsup S(L,u,X)/X < liminf A(L,u,X)/X.

Therefore the unconditional subtraction S−A cannot establish a positive lower bound at any exponent up to 1/2, even if the two individual densities were known exactly. This does not estimate A restricted to S.

The September 24, 2026 joint Dickman preprint gives the ordinary density ρ(u)² for two consecutive integers both smooth at exponent 1/u, with both thresholds based at the smaller integer. Changing their common threshold to X^(1/u) preserves the limit: discard the o(X) starts below X^(1−η) and sandwich the exponents between 1/u and 1/(u(1−η)), then use continuity. Thus limsup S/X ≤ ρ(u)². This argument uses only the first two shifts, and does not assume mutual independence for L terms. [Joint Dickman law, Theorem 1](https://github.com/openai/math/blob/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf)

For the opposite comparison, a single offset suffices. In the complete band X^(1/(s+1)) < p ≤ X^(1/s), an integer m ≤ X has at most s distinct such prime divisors. The one-prime calculation therefore gives the bad lower bound

    b(s) = 2^(1−s) log(1+1/s)/s.

Changing a shift by a bounded amount can be absorbed at the endpoints. With s = ceil(u), every prime in this band is ≤ X^(1/u). If s ≥ 4 then ρ(u)² ≤ ρ(s−1)² < b(s). At s=4 it suffices that ρ(3) < 0.05022, giving a square below 0.00253, whereas b(4) > 0.00697. For s ≥ 5 use ρ(k) ≤ 1/k!, from kρ(k) = integral of ρ on [k−1,k], and log(1+1/s) > 1/(s+1). The elementary inequality ((s−1)!)² > 2^(s−1)s(s+1) holds from s=5 by induction.

For 2 ≤ u ≤ 5/2 use the partial band X^(1/3) < p ≤ X^(1/u). With at most two such divisors, its bad lower density is at least log(3/u)/4. The derivative of log(3/u)/4−ρ(u)² on this interval is [2ρ(u)ρ(u−1)−1/4]/u. Its sign decreases through at most one zero, so the function takes its minimum at an endpoint. At u=2 the margin is log(3/2)/4−(1−log 2)² > 0. At u=5/2 use ρ(5/2) < 0.13311 and log(6/5)/4 > 0.0455. On 5/2 ≤ u ≤ 3, the full s=3 band already has b(3) > 0.02397, above ρ(5/2)².

The numerical Dickman upper bounds can be checked with rationals. For mesh M=64 assign U(j)=1 up to j=M and then U(j) = [sum of U(k) over j−M ≤ k < j]/j. Monotonicity of ρ and the integral identity give ρ(j/M) ≤ U(j). The accompanying density_check.py verifies the bounds by exact rational arithmetic.

There is a version independent of the recent two-shift paper for integer u=r ≥ 3: use ρ(r) as the smooth-set upper bound from the first offset alone. For r≥4 the one-band bound b(r) exceeds ρ(r), by the mesh at r=4 through 7 and the factorial bound for r≥8. For r=3 let λ=log(4/3). Single hits in the band (X^(1/4),X^(1/3)] contribute λ/4. For unordered prime pairs, keep the units digit at q and the first two digits at p. On a band trimmed at its upper endpoint, p²q=o(X), so the pair incidence is at most (1+o(1))X/(2pq). Its normalized sum is at most λ²/4 after returning the edge, by its vanishing harmonic measure. The bad union has lower density at least (λ−λ²)/4 > 0.05123, above the mesh upper bound 0.05022 for ρ(3).

Ford and Konyagin obtain a general small-prime tail in Proposition 1 and the limiting density for one index in Theorem 1. Balog and Wooley give infinitely many simultaneously smooth tuples. Neither statement gives H(L,r) at the strength required here. The positive density of the requested joint large-prime patterns is unresolved by this note. [Ford–Konyagin](https://arxiv.org/pdf/1909.03903) · [Balog–Wooley](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)
