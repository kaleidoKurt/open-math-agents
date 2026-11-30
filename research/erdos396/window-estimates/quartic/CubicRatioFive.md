# Two rational split cubic fibers cannot have ratio five

For rational A and nonzero B, the polynomials `x³−Ax−B` and `x³−Ax−5B` cannot both split over the rationals. Repeated roots are allowed.

## The Eisenstein cube class

Work in `K=Q(ω)`, with `ω²+ω+1=0`, and put π=1−ω. The split fibers give norm-one elements u,v such that `(u³−5)(v³−5)=24`. Indeed for roots x,y,−x−y put z=x−yω; then z z̄=A and z³−z̄³=3√−3 B. Taking the corresponding z′ at 5B gives u=z′/z and v=−u z/z̄. In particular u³ or v³ equal to ±1 forces B=0: the equation forces the other cube to have the opposite sign, and z′³=±z³ cannot multiply the nonzero imaginary part by five.

The elements u,v are units at the inert prime 2 and the ramified prime π, since conjugation preserves each of those valuations. In the residue field of size four, nonzero cubes equal one. Thus the two positive 2-adic valuations of u³−5 and v³−5 sum to three. At π any local unit cube is congruent to ±1 modulo π⁴; the six global units represent all units modulo π², and cubing a principal unit 1+π²t gives 1 modulo π⁴. At least one of u,v is −1 modulo π, by the product equation. Orient the pair so u≡−1. Then u³−5 has π-valuation two, and

    v³−1=4(u³+1)/(u³−5).

First this gives v≡1 modulo π, then v³≡1 modulo π⁴, and finally u³≡−1 modulo π⁶.

Write u=a/b in coprime Eisenstein integers. Only primes above 2 and 3 can divide both `N=5a³−b³` and `D=a³−5b³`, since their linear combinations give 24a³ and 24b³. The ratio N/D=v³ is a cube. The π-valuation of N is two and its 2-valuation s is 1 or 2. Unique factorization gives `N=−3·2ˢ ε c³`, with ε a global unit. Since `N/b³≡−6 modulo π⁶`, one has `ε(c/b)³≡2^(1−s) modulo π⁴`. The local cube is ±1 modulo π⁴. Modulo π², only the global units ±1 have rational unit residues. At s=2, 1/2 differs from both signs modulo π⁴=(9), a contradiction. Thus s=1, and the sign can be absorbed in c.

Put U₀=b/a and C=c/a. We have `U₀³=5+6C³`, with norm U₀=1. The positive rational `S=C C̄` satisfies

    18S³ = f(t) = 13+15t−20t³

for all three `t=Re(ωʲ U₀)`, j=0,1,2. This follows by taking norms of U₀³−5 and using Re(U₀³)=4t³−3t. The three t lie in [−1,1], sum to zero, and are distinct unless U₀³=±1.

## Three collinear points on a rank-one elliptic curve

With U=2t+5 and V=10t+1 the identity `5U³−V³=48 f(t)=864S³` gives

    Z=5UV/(36S²),        Y=5(5U³+V³)/(432S³),
    Y²=Z³+100,           Y=rZ+(64/75)r³−65/6,        r=5/(2S).

For the line equation expand `5U³+V³−30UV=1152−52 f(t)`. The three Z are distinct when the t are, since equal values of `UV=20t²+52t+5` at two different t require their sum to be −13/5, outside [−2,2].

The elliptic curve E has group `Z G ⊕ (Z/3) H`, with `G=(−4,6)` and `H=(0,10)`. The free indices nᵢ of the three points sum to zero by collinearity, so their smallest absolute value is at most half their largest N. [LMFDB curve 900.d2 and generators](https://www.lmfdb.org/EllipticCurve/Q/900/d/2)

Write h for the base-two naïve rational height. Bézout identities in the two integral charts give the following inequalities. The attached verifier multiplies out all six identities using exact integers, using the height argument in the centered cubic proof.

| rational map | bound |
|---|---|
| `Z(2P)=(Z⁴−800Z)/(4Z³+400)` | `|h(Z(2P))−4h(Z)|≤27` |
| `S³=f(t)/18` | `|3h(S)−3h(t)|≤9` |
| `Z³=125(UV)³/(144f(t)²)` | `|3h(Z)−6h(t)|≤51` |

Telescoping gives `|λ(P)−h(Z)|≤9` for the base-two x-coordinate canonical height. Common S implies that the h(t) differ by at most 6, the h(Z) by at most 46, and the λ(P) by at most 64. The ordinary multiplicative height of Z(8G) is 32098147450225824, exceeding 2⁵⁴. Thus `λ(G)>(54−9)/64>2/3`. The height spread is at least `(3/4)N² λ(G)>N²/2` if N>0; in particular N≤11. [Height comparison and verification lemma](./CenteredCubicFourth.md)

There are 68 finite points nG+kH with |n|≤11. Exact enumeration of their nonvertical secants gives just one slope satisfying the stated intercept, namely r=5/2. Then S=1 and `(t+1)(2t−1)²=0`. Hence Re(U₀³)=−1, and as U₀ has norm one its cube is −1. This proves the contradiction. [Exact certificate](./cubic_ratio_five.py)

If a four-level progression with three split fibers contains a pair of opposite levels, an integral location of the inflection gives a centered case. At a half-integral location the two possibilities up to reflection/rescaling are −3B,−B,B,3B and −B,B,3B,5B. In the first case the third split fiber forces all four to split, contrary to the ratio-three theorem. In the second, B must split by symmetry. Ratio three forbids splitting at 3B, so 5B would have to split, which the result above excludes. Thus any off-center mixed candidate whose inflection is outside the listed levels has four distinct absolute levels.
