# Joint gaps on finitely many unary rays

Let a fixed half-forest have a nonempty finite set I of infinite unary rays and a finite complement. The saved half-forest argument makes the product of the ray masses rational. The exact recurrence $p_{i,j}+1=2^{u_{i,j}}p_{i,j-1}$, with positive integral steps $u_{i,j}$, gives cumulative exponents $K_{i,0}=0$ and $K_{i,j}=u_{i,1}+\cdots+u_{i,j}$. Absorb the initial root vertices into the finite prefactor and take the ray products over $j\ge1$. Set Pᵢ=pᵢ,₀ and

    xᵢ = Pᵢ − Σⱼ≥1 2^(−Kᵢ,ⱼ).

For an actual prime root Pᵢ≥2, the total subtracted is at most one, so xᵢ≥1. The product of the ray masses is ∏Pᵢ/∏xᵢ, hence ∏xᵢ=C/D for positive integers C,D. The following argument only needs Pᵢ positive integral, xᵢ positive, and this last rationality.

## Denominator separation

Truncate every ray independently. Write kᵢ for its last included exponent, allowing kᵢ=0, ℓᵢ for its first omitted exponent, and yᵢ=pᵢ,ⱼ/2^kᵢ for its truncated value. Because all step exponents are positive, the remaining sum is positive and at most the geometric tail 2/2^ℓᵢ. Thus 0<xᵢ<yᵢ≤Pᵢ. Put S=Σkᵢ and W=Σᵢ ∏ⱼ≠ᵢ Pⱼ, with the empty product equal to one.

The product ∏yᵢ=N/2^S is strictly greater than C/D. Its cross-multiplied numerator ND−C2^S is a positive integer. Telescoping the difference of products one coordinate at a time and bounding every unchanged factor by its root gives

    1/(D 2^S) ≤ ∏yᵢ − ∏xᵢ ≤ Σᵢ (∏ⱼ≠ᵢ Pⱼ) · 2/2^ℓᵢ.

Consequently L=minᵢℓᵢ satisfies L≤S+A, where A=⌊log₂(2DW)⌋. This holds for every choice of cutoffs. If D=2^d D₀ with D₀ odd and S≥d, both products have the common denominator D₀2^S. The same argument then uses D₀ in place of D. No coprimality beyond that needed to specify the odd part is required for this improvement.

## A constraint on the chronological sequence of jumps

Order all cumulative jump times from all rays as t₁≤t₂≤⋯, counting simultaneous events separately in any order. Start each ray at time zero. After the first m events the most recent exponent on each ray is either an initial zero or a distinct entry of that prefix. The minimum of the next times is tₘ₊₁, including a tie where only some of the events at that time have been consumed. For r rays, padding the sequence by zeros at nonpositive indices gives

    tₘ₊₁ ≤ tₘ + tₘ₋₁ + ⋯ + tₘ₋ᵣ₊₁ + A.

For exactly two rays put uₘ=tₘ+A with t₀=0. Then uₘ₊₂≤uₘ₊₁+uₘ, t₁≤A, and uₘ≤2A Fₘ₊₁, with F₀=0 and F₁=1. In particular the number of combined jumps at or before T is at least log base φ of T minus a constant. For fixed r≥2, shifting t by A/(r−1) similarly gives growth O(ρᵣ^m), where ρᵣ is the unique real root greater than one of z^r=z^(r−1)+⋯+1. To verify this estimate, bound the first r shifted terms by Mρᵣ^m and use the recurrence inductively. This root is strictly less than two. All these counts include multiplicity.

## Why independently sparse rays survive the joint test

There is an elementary two-ray model in which each ray has arbitrarily superlacunary gaps. Even the normalized rational mass can have the half-forest form 5^t/2^b. Set P₁=31, P₂=61 and C=31·61·2^58/5^25. On the open interval 301/10<x<303/10, put y=C/x. Direct rational comparisons give 30<x<31 and 60<y<61. Thus the two deficits z₁=31−x and z₂=61−C/x lie strictly between zero and one. Their limit factors have product C, and the resulting mass is exactly 5^25/2^58.

For any positive integers m,N, every open interval of possible deficits contains a binary cylinder that forces a 1 at a position k≥N, zeros through position mk, and another 1 at a later specified position. Choose the first position after a binary prefix whose entire cylinder lies inside the interval. Taking the interior of the longer cylinder avoids ambiguity at dyadic endpoints. Both maps x↦zᵢ are homeomorphisms onto open intervals. At stage m, pass to a nondegenerate closed subinterval that forces such a gap for the first digit set, then to another such subinterval for the second, increasing N past all previously specified digits. The nested compact intervals have a common point. Its two digit sets have arbitrarily late 1s and arbitrarily long zero blocks, so neither has a terminating or eventually periodic expansion. Each one separately has unbounded ratios of consecutive occupied positions. Their large gaps cannot align in violation of the displayed separation inequality.

For each chosen digit set the recurrence pᵢ,ⱼ=2^(Kᵢ,ⱼ−Kᵢ,ⱼ₋₁)pᵢ,ⱼ₋₁−1 produces positive, strictly increasing odd integers, and telescopes to the specified x and y. Primality of every new vertex and the eventual prime congruence conditions are additional restrictions. The model shows why rationality and separately unbounded gap ratios cannot exclude two prime rays by themselves.

## Scope of the checks

DyadicRayGap.lean checks the dyadic tail, rational separation, product error, explicit joint logarithmic bound, and Fibonacci majorant for a chronologically merged pair with the stated cutoff updates. The odd-denominator refinement, chronology for r arbitrary, and nested-interval example are proved above. The prior single-prime-ray periodicity obstruction is recorded in [FixedBudgetLimits.md](../erdos1052-five-classification/FixedBudgetLimits.md) and was independently reported by nocluetoday in root board note 252488. The fixed-half rationality and four-ray alternative are in [SplitBudgetLimits.md](../erdos1052-five-classification/SplitBudgetLimits.md).
