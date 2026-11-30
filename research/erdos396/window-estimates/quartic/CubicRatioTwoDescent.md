# Two fully split cubic fibers cannot occur at levels B and 2B

For any rational A and nonzero rational B, the cubics `X³−AX−B` and `X³−AX−2B` cannot both split over the rationals. There is no square hypothesis on A, and repeated roots are allowed. The descent also determines every point over `K=Q(√−3)` on the auxiliary curve.

## Points over the Eisenstein field

Let ω be a primitive cube root of unity, and let `π=1−ω`. On the smooth curve

    u³v³−2(u³+v³)+1=0

the complete list of K-points is the set of 18 pairs with `(u³,v³)=(1,−1)` or `(−1,1)`. In particular, imposing norm one on each coordinate leaves the same list.

The six Eisenstein units represent all six invertible classes modulo π². Indeed the six are distinct modulo π² and the residue field has size three. Cubing any local unit therefore gives +1 or −1 modulo π⁴, since π² is associated to 3 and `(1+π²t)³≡1 mod π⁴`.

Write `v³=(2u³−1)/(u³−2)`. No projective boundary point is defined over K, because such a point requires 2 (or 1/2) to be a cube, whereas 2 is inert in K and has valuation one at (2). For a positive π-adic valuation of u, the identity

    v³−1/2 = 3u³/[2(u³−2)]

would force a unit cube to be 1/2 modulo π⁵. This contradicts its reduction modulo π⁴, since the differences from +1 and −1 have valuations zero and two. Simultaneously inverting u and v preserves the equation, so negative valuations are impossible too. In the norm-one application the valuation-zero condition is immediate.

If u≡−1 modulo π, then u³≡−1 modulo π⁴ and `v³−1=(u³+1)/(u³−2)` has valuation at least two. Thus v≡1 modulo π. Interchanging the coordinates if necessary, take u≡1 modulo π. Now u³≡1 modulo π⁴.

Write u=a/b in coprime Eisenstein integers. Put `N=2a³−b³`, `D=a³−2b³`. Every common prime divisor of N and D divides 3, by taking linear combinations to obtain 3a³ and 3b³. Both are units at π since u³≡1 there and a,b are units there. Hence N,D are coprime. Their quotient is a cube, so unique factorization gives `N=εc³` with ε an Eisenstein unit. But `N/b³≡1 mod π⁴`. The local cube of c/b is ±1 modulo π⁴, forcing ε to be ±1, and either sign is a global cube. Absorb the sign to obtain

    b³+c³=2a³.

This is a progression of three cubes with nonzero middle term. Over K every such progression is constant. Hence `b³=a³`, giving `u³=1` and `v³=−1`. Conversely all the asserted 18 pairs work. The classification of progressions, including the midpoint-zero exception, is in González-Jiménez, Propositions 4–5 and the proof of Theorem 6. [Published paper](https://doi.org/10.1007/s00013-010-0166-5) · [Author’s manuscript](https://arxiv.org/abs/0909.0227)

For a direct point count, the smooth cubic `b³+c³=2a³` has elliptic model `E: y²=x³−27`. With a=1, coordinates off b+c=0 are `x=6/(b+c)` and `y=9(b−c)/(b+c)`. The rational curve has rank zero, and the −3 twist is isomorphic over Q to `y²=x³+1`, which is 3-isogenous to E. Hence E(K) has rank zero. The two good split primes 7 and 13 both give 12 points under reduction, bounding the entire torsion order by 12 using prime-to-residue-characteristic injectivity. The nine affine pairs (b,c)∈μ₃² and the three points with a=0 exhaust the smooth projective cubic. [Rational rank and equation](https://www.lmfdb.org/EllipticCurve/Q/36/a/3) · [Isogeny and quadratic rank formula, Proposition 5](https://doi.org/10.1007/s00013-010-0166-5)

With a prescribed coordinate order, the two possible numerator cube classes are 1 and −3. In the branch u≡−1, the unit cube v³ is +1 modulo π⁴. Since u³−2 has valuation 2, the identity for v³−1 shows u³+1 is divisible by π⁶. It follows that `2u³−1=−3(1+O(π⁴))`. Away from π the multiplicities of N are multiples of three; at π the multiplicity is two. Write `N=(−3)εc³`. Its local class forces ε=±1 as above. Equivalently −3=ω²π². Interchange always selects the cube class 1.

The unswapped diagonal `b³−3c³=2a³` has positive rank even over Q. Its Jacobian is `y²=x³−432·6²`, which scales to `y²=x³−243`. The point (7,10) has double with nonintegral abscissa 16009/400, hence infinite order by Nagell–Lutz; the diagonal has the rational point (b,c,a)=(−1,−1,1). Coordinate interchange removes this positive-rank branch from the descent on the original curve. [Fisher, diagonal cubic Jacobian formula, Lemma 3.1](https://www.dpmms.cam.ac.uk/~taf1000/papers/ceselmer.pdf)

## Return to cubic fibers

For rational roots x,y,−x−y of the first polynomial, let `z=x−yω`. Then `z z̄=A` and `z³−z̄³=3√−3 B`. With z′ defined using two roots of the second polynomial, `z′ z̄′=A` and `z′³−z̄′³=2(z³−z̄³)`. Nonzero B makes both z and z′ nonzero. Set `u=z′/z` and `v=−uz/z̄`. The equal norms give norm one and direct substitution yields the equation above. In particular `u³=±1`, making the second cubic difference equal to ± the first. Its required factor two forces B=0. This proves the assertion.

## Four consecutive levels

No rational cubic can have three fully split fibers and a rational root in the fourth at four distinct equally spaced levels that include its inflection value. Translate to the inflection point, subtract the inflection value, and make the polynomial monic. After reflecting the levels if needed, they contain 0, B and 2B for some nonzero B. If the fiber at 0 is the only one that does not split fully, the fibers at B and 2B both split, which the preceding theorem excludes. If the fiber at 0 splits fully, its roots are 0 and ±r. Here r is nonzero, since a translate of a cube cannot have a fully split nonzero fiber. Rescaling by r gives the normalized polynomial X³−X. Both the B and 2B fibers have rational roots and at least one splits fully, contradicting the rank-one height calculation in the companion proof. [Normalized-fiber proof and certificate](CenteredCubicFourth.md)

If the inflection value instead lies halfway between the middle two levels, reflection pairs all four fibers. Three fully split fibers would give four, including the split pair at heights B and 3B already excluded by the ratio-three theorem. The possibility of an off-center cubic outside these configurations remains open. [Ratio-three proof](CubicFour.md)
