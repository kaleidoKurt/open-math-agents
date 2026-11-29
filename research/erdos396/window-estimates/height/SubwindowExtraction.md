# Extracting squared rising windows from long descending witnesses

Let B(n) = binom(2n,n), Dₖ(n) = n(n−1)…(n−k+1), and Wₗ(a) = (a+1)…(a+L). Suppose Kₛ → ∞ and Dₖₛ(nₛ) divides B(nₛ). In particular nₛ ≥ Kₛ and nₛ → ∞.

## Exact obstruction for each fixed shift

Pass to a common subsequence on which nₛ converges in every ℤₚ, by diagonal compactness. Call an odd prime p singular when its limit equals jₚ+1/2 for some nonnegative integer jₚ, necessarily unique. By another diagonal extraction, the sequence vₚ B(nₛ−jₚ−1) converges to a value cₚ in ℕ ∪ {∞} at each singular prime. Terms before nₛ exceeds jₚ+1 can be discarded. Convergence to a finite integer means eventual equality. Put

    E₀ = {singular odd primes p with cₚ=0}.

Fix t ≥ L and consider aₛ = nₛ−t. A prime can obstruct Wₗ(aₛ)² | B(aₛ) eventually only when it is singular and jₚ < t. Write b = t−jₚ−1 for such a prime. Its local condition is eventually equivalent to

    2 vₚ(∏_{i=1}^L |2b−2i+1|) ≤ cₚ + vₚ B(b).

In particular infinitely many primes are never at issue for any fixed t. If p is singular and jₚ < t, a failure requires p ≤ max(2t−3, 2L−1). Call t good if every displayed inequality is satisfied. Every good t gives Wₗ(nₛ−t)² | B(nₛ−t) for every sufficiently large s, so even one good t gives infinitely many squared-window starts.

**Proof.** Put Oₜ(n)=∏_{j=0}^{t−1}(2(n−j)−1). The rational recurrence gives

    B(n−t) = B(n) Dₜ(n) / (2ᵗ Oₜ(n)).

Here W=Wₗ(n−t) divides both Dₜ and Dₖ when K≥t. Consequently the local surplus after squared demand is at least

    vₚ(Dₖ/W) + vₚ(Dₜ/W) − t vₚ(2) − vₚ(Oₜ).

The first quotient contains K−t consecutive factors and hence has valuation at least vₚ((K−t)!), tending to infinity for fixed p. At 2 the odd product Oₜ is always a unit. For an odd p whose limit is not j+1/2 for any j<t, vₚ(Oₜ) remains bounded. For uniformity over the remaining primes, if p divides both W and Oₜ then p divides some nonzero odd 2(k−j)−1 with t−L ≤ k ≤ t−1 and 0 ≤ j ≤ t−1. Its absolute value is at most max(2t−3,2L−1). All other odd primes already pass.

At a singular p with jₚ<t set xₛ=nₛ−jₚ−1, so xₛ → −1/2 in ℤₚ and aₛ=xₛ−b. The rational function B(x−b)/B(x)=D_b(x)/(2ᵇ O_b(x)) has nonzero numerator and denominator at x=−1/2. Its value there is B(b)/16ᵇ, including b=0. Each factor of Wₗ(x−b) is likewise nonzero at x=−1/2, and its product there has valuation vₚ(∏|2b−2i+1|). Continuity gives the claimed stable valuation comparison.

## A density criterion for the singular primes

Write π_E(x) for the number of primes in E₀ up to x and let

    θ = limsup π_E(x)/π(x),
    T(1) = ∑_{h≥1} 2^(1−h) log(1+1/h) = 1.0156678457…

For every fixed L the lower natural density, in t, of good shifts is at least

    1 − L θ T(1).

Thus θ < 1/(L T(1)) is sufficient for infinitely many squared-window starts of length L. One descending subsequence with θ=0 suffices simultaneously at all L. Reciprocal summability ∑_{p∈E₀} 1/p <∞ also suffices for every L, separately from the θ criterion. For instance summability allows a set with large relative density on a sequence of very widely spaced short prime intervals. These conditions concern the residue behavior of a sequence of descending witnesses. Their existence does not follow here merely from existence of such witnesses.

For a family with nₛ converging profinitely to an ordinary integer, there are no singular primes. Every fixed t≥L then works eventually. This includes families satisfying nₛ≡r modulo an expanding factorial or least common multiple for fixed r. A common rational limit away from its finitely many denominator primes suffices for density one whenever the rational is unequal to j+1/2 for every nonnegative integer j.

**Fixed primes.** For one fixed singular p, let b=t−jₚ−1 range over nonnegative integers. Each linear term 2b−2i+1 has valuation ≥k in one class modulo pᵏ. Thus except for at most L/pᵏ in upper density, the squared demand is ≤2Lk. Almost all b have vₚ B(b) ≥2Lk: in arbitrarily many fixed low base-p digits, the number of digits exceeding (p−1)/2 already tends to infinity in probability under the uniform distribution on the residue block. Each such digit forces a carry. Let k tend to infinity. A fixed prime's exceptional shifts have density zero.

**Repeated factors.** For p>2L at most one factor 2b−2i+1 is divisible by p. If its valuation is e≥1, then for every q=pʰ, 1≤h≤e, the residue of b modulo q is (q+2i−1)/2, strictly above q/2. Thus vₚ B(b)≥e. In particular cₚ≥1 and e=1 always passes. For any large M the repeated hits at p>M among t≤T have normalized count at most

    L ∑_{p>M} 1/p² + L π(2T+2L)/T.

This follows by counting at most T/p²+1 hits per factor and observing that the odd factors have magnitude ≤2T+2L. Combined with fixed-prime density zero this removes all e≥2 *failures*. It also removes all failures at cₚ≥1. A remaining failure requires p∈E₀ and e=1.

**Direct summability proof.** For p∈E₀, even ignoring all the digits, failure requires one of L residue classes of t modulo p, with jₚ < t and p ≤2T+2L. For p>M the normalized count is at most L∑_{p∈E₀,p>M}1/p + Lπ(2T+2L)/T. Take limsup in T and then M to infinity. Together with the preceding two paragraphs this proves density one if the reciprocal series converges. The endpoint error is included before taking limits, so no countable subadditivity of upper density is being used.

**Quantitative proof.** For a remaining simple hit p>2L and coordinate i write

    b = (p+2i−1)/2 + pd,  with d ≥0.

There is one carry from the units digit. Failure requires no further carry. In particular every digit of d is at most (p−1)/2, since any larger digit forces an additional carry. For one p and one i, the shift jₚ only shortens the range b<T and thus d≤T/p. Primes between T and 2T+2L cost o(T) by counting at most two t per residue. On the band T^(1/(h+1)) < p ≤ T^(1/h), with fixed h≥1, set Y=T/pʰ. Restrict first to T^(1/(h+1−η))≤p≤T^(1/(h+η)) with 0<η<1/2. Then Y≥p^η tends uniformly to infinity. Cover the d interval by at most Y+1 consecutive blocks of length p^(h−1) starting at 0. Within each block at most ((p+1)/2)^(h−1) choices of the lower digits are allowed. This bounds incidence by (1+o(1))·2^(1−h)T/p uniformly on this interior. At the edges it is at most T/p+1, and Mertens' theorem shows their reciprocal prime mass tends to zero with η.

By partial summation and the prime number theorem, the E₀ reciprocal prime mass of the complete fixed band has limsup at most θ log(1+1/h). Indeed the boundary terms π_E(x)/x vanish and the remaining integral is bounded using π_E(x) ≤(θ+ε)π(x) for large x. To sum over h, on each full band Y≥1 and the bound per p is at most 2(T/p)(2/3)^(h−1). Each full band's reciprocal prime mass is uniformly bounded by an absolute constant, since its lower endpoint squared is at least its upper endpoint, and intervals below 2 contain no odd primes or are bounded. The geometric tail vanishes uniformly. Sum over the L coordinates and use the preceding removal of fixed and repeated-prime failures. This proves the stated lower density.

## A deterministic transfer at width two

If D₆(n) divides B(n), choose t=2 when 3 does not divide n and choose t=3 otherwise. In both cases W₂(n−t)² divides B(n−t). For p≥5 every possible common prime of W₂ and Oₜ would divide an odd integer of absolute value ≤3. At p=3, a hit with 3∤n and t=2 means n≡1 modulo 3, where both odd numerator factors are units. When 3|n and t=3, neither n−1 nor n−2 is divisible by 3. At p=2 and t=2, releasing the unused factors gives v₂((n−2)(n−3)(n−4)(n−5)) ≥3, more than the recurrence cost of 2. At t=3 the available surplus is 2v₂(n)+v₂((n−3)(n−4)(n−5)) ≥3. For even n use n−4 as the additional even factor. For odd n the two even factors n−3 and n−5 include a multiple of 4.

The companion AdaptiveWidthTwo.lean proves the theorem for all n in pinned Lean 4.33.1. Its reported axioms are propext, Classical.choice, and Quot.sound. Independent factorization and Kummer checks also verified all twelve tabulated A375077 endpoints that clear width six. Nine used t=2 and three used t=3.

## Lower bound on how far a local argument must look

Let p=3, fix K, and choose E large. At n=(3ᴱ+1)/2 the carry valuation v₃ B(n) is E. Once 3ᴱ>2K one has v₃ Dₖ(n)=∑_{0≤j<K} v₃(|2j−1|). Taking E at least this finite sum clears the whole width-K descending test at 3, with arbitrarily large surplus available by increasing E further.

For L≤t≤K write b=t−1. At q=3ʰ≤3ᴱ, the residue of n−t is (q−1)/2−b modulo q. Reflection across (q−1)/2 preserves each of the lower and upper halves of the residue interval. Consequently the Kummer indicator for n−t equals that of b. At q>3ᴱ both additions have no carry when E is chosen with n>2K. Hence v₃ B(n−t)=v₃ B(t−1) exactly. Every consecutive L-window has valuation at least v₃(L!). Therefore all shifts with

    L ≤ t ≤ min(K, (3^(2v₃(L!))+1)/2)

fail at 3: the number of possible carry levels in doubling t−1 is then strictly below 2v₃(L!). For L=18 and L=19 a single prime blocks every t from L through 21,523,361. These n certify an obstruction to methods using local descending information at that prime. Divisibility of the complete descending product at all primes is not claimed for this family.
