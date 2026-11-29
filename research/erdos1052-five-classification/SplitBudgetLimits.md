# Two binary subforests and a budget floor

Let n be unitary perfect with 5 as its sole repeated odd prime, e=v₅(n)>2, e≡2 mod 4, and a=v₂(n). Write a=2m, m=2h+1. Denote the binary and five-rooted sets by F and G as in TwoSeed.Budget. Put s=Σ_{p∈F} v₅(p+1). The binary seed has exactly one factor of 5.

## Exact component identity

Put H±=2^m±2^{h+1}+1. These odd integers are coprime because their difference is 2^{h+2}, and their product equals 4^m+1. Under the unitary balance every simple prime has exactly one source in the seeds and the shifted primes. Assign its entire downward tree to the half containing its binary root. With F± these disjoint halves, B±=Σ v₂(p+1), t±=Σ v₅(p+1), δ±=v₅(H±), T±=t±+δ±, one obtains

    H± · ∏_{p∈F±}(p+1) = 2^{B±} 5^{T±} ∏_{p∈F±}p.

In particular T−+T+=s+1. The formally checked actual_halves statement includes the divisibility paths of every member. The arithmetic assertions follow by evaluating the split balance prime by prime at 2 and 5.

## A finite exclusion

The kernel-checked finite theorem proves s≥26 for a≥42. Every member of this family satisfies a≥42, as verified in [SmallBinaryExclusion.lean](SmallBinaryExclusion.lean). The unconditional statement is [UnconditionalFloor.lean](UnconditionalFloor.lean). Each H±/2^m lies in [511/512,513/512]. The full binary mass is at most 13/8 because G contains 7 and 13. The pure-half obstruction gives T±>0 on this range. If s≤25, each T≤26; write λ(t)=5^t/2^{floor(log₂(5^t))}. The finite one-variable check 1≤λ(t)<2·511/512 and the mass bounds force B±+floor(log₂(5^{T±}))=m. Thus λ(T±)=W(F±)H±/2^m, where W(S)=∏_{p∈S}(1+1/p).

The existing supplier theorem guarantees 3 divides n, since a≥42 and e≥6. If 3 belongs to F, at least one W(F±)≥4/3. Otherwise G contains 3,7,13 and W(F)≤39/32. For 1≤t,u and t+u≤26, the following three conditions have no simultaneous solution (the third is a disjunction).

- λ(t)λ(u) ≤ (13/8)(513/512)².
- Both indices are positive.
- max(λ(t),λ(u)) ≥ (4/3)(511/512), or λ(t)λ(u) ≤ (39/32)(513/512)².

The finite test of rational inequalities uses ordinary Lean kernel reduction. At the following total, t=2,u=25 already meets the limiting numerical requirements with 3 in the first forest. This test alone therefore cannot raise its conclusion beyond 26.

## Limits and the zero-budget exception

If a tends to infinity while s stays fixed, one may stabilize T± and the integers B±−m separately. In fact 1≤W(F±)≤13/8, H±/2^m→1, and 5^{T±} is fixed. The two coordinatewise limits of the forest memberships exist after a diagonal subsequence. The uniform terminal counting estimate in [the limiting-forest proof](FixedBudgetLimits.md) controls both tails. Their masses tend to λ±=2^{B±−m}5^{T±} in [1,13/8].

Every T±>0 makes B±−m negative, since 5^{T±}>13/8. Hence λ± has even denominator in lowest terms. If a half has t=0 but δ=1 the denominator is still even. If T=t+δ=0, its limiting mass would be exactly 1 and the even-denominator argument would fail. The checked pure_half_impossible excludes exactly this exception for either sign once m≥21. The checked reduced_half_impossible also rules out a zero t on the half containing the seed's factor of 5; it uses 7∉F, which follows from 7∈G.

Both limiting forests are infinite, since each finite product over odd primes has odd denominator. Apply the Graham counting and single-ray argument in [the limiting-forest proof](FixedBudgetLimits.md) to each certified, disjoint half. In each half either infinitely many Mersenne terminals occur or there are at least two disjoint infinite rays with eventual recurrence p_{j+1}+1=2^{u_j}p_j. In particular, finitely many Mersenne primes in their union would force at least four disjoint rays. To see the single-ray obstruction, a single remaining ray would have rational mass because its complement is finite. Telescoping the recurrence then makes Σ2^{−(u₁+⋯+u_j)} rational and its binary digits eventually periodic. One block of the periodic tail acts by x↦2^b x−c. This is a permutation modulo each odd prime at a block boundary, causing this prime to divide a strictly larger later prime.

The two subforest limits need not be numerically different from the identities alone. If λ−=λ+, equality of reduced forms forces T−=T+=T and B−=B+. Equality makes 3∈F impossible since (4/3)²>13/8, so λ²≤39/32. Exact inspection of T=1,…,18 excludes them, and T=19 gives λ=5^19/2^44 with λ²<39/32. Consequently equal mass requires odd s≥37; the displayed values meet these numerical inequalities, and do not assert existence of unitary perfect n.

## A one-mark refinement

A half cannot have T=1 for m≥21. In this case its normalized mass is exactly 5/4 by the independent one-variable bounds above. The band forces its actual mass <4/3, excluding 3. It also excludes 7 by disjointness from G. On choosing one ordinary child at each nonterminal prime, the path-product bound is β(p)=(p+1)/(p−1) per resulting terminal. Since t≤1, at most one terminal has 5 dividing p+1. Its smallest possible prime is 19 (2·5−1=9). The remaining terminals are Mersenne primes. Among these, 31 is the only one below 127 after excluding 3 and 7. Ordering the remaining Mersenne terminals gives q_{j+1}+1≥2(q_j+1), yielding the existing Graham bound (127+1)/(127−3) for this tail. Therefore the component's mass is at most (20/18)(32/30)(128/124)=1024/837. Its mass is at least (5/4)(512/513)>1024/837, which is a contradiction. In particular the half without a seed factor of five needs at least two shifted five units. This path estimate and the infinite-forest conclusions are proved here on paper; the Lean artifact verifies the exact two-half balances and the stronger uniform floor on the sum.
