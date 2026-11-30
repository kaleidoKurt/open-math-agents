# An asymmetric pencil with three completely split levels

Put `c=4/(1−T)`, with T rational and different from one. The cubic

    F(z)=z+c z(z−1)(z−3)

has rational roots 0,1,3 in the fibers at the respective levels 0,1,3. Dividing each `F(z)−i` by `c(z−i)` leaves a monic quadratic. Its discriminant at i=0,1,3 is respectively `T+3,T+8,T`. Thus all three fibers split precisely when those three numbers are rational squares.

Let `E: y²=T(T+3)(T+8)`. The rational group is infinite cyclic plus its full two-torsion. A free generator is `G=(−4,4)`; the LMFDB model uses the shifted abscissa T+4. The usual full-two-torsion descent says that for points with nonzero ordinate, all three differences from the 2-torsion abscissas are squares exactly on 2E(Q). None of the abscissas 0,−3,−8 itself satisfies all three square tests. Doubling G gives P=(1,6), so the slope-normalized parameters in this pencil are exactly the abscissas of nP, up to negation of n and excluding T=1 and the point at infinity. In particular infinitely many distinct parameters work for the three split levels. The inflection value is `4/3−20c/27`; only finitely many parameters can place it at one of the four levels or halfway between any two. [LMFDB, 240.a3, model and generators](https://www.lmfdb.org/EllipticCurve/Q/240/a/3) · [Silverman, The Arithmetic of Elliptic Curves, X.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)

For T=529/144, the abscissa of 2P, one gets c=−576/385 and inflection value 188/77. The explicit factors are

    385F(z)     = −z(24z−79)(24z−17),
    385(F(z)−1) = −(z−1)(24z−77)(24z+5),
    385(F(z)−3) = −(z−3)(24z−35)(24z+11).

The fourth row in this example is irreducible, as follows also from the finite sieve below.

## Exact fourth-root condition

The value F(2)=2−2c differs from 2. Away from 2, a rational fourth root w amounts to the single condition

    T=4v²+8v−3−8/v,       v=w−2 ≠ 0.

The three square tests now cut out a genus-13 curve. Indeed the required squares have numerators `4v³+8v²+hv−8` over the common denominator v, for h=−3,0,5. The numerators have discriminants 3568,−11264,−34704. Their pairwise differences are nonzero multiples of v and none vanishes at zero. Each cubic therefore has three private simple zeros, giving independent square classes over the algebraic closure. The degree-eight cover of the v-line ramifies at those nine zeros and the common pole zero, always with index two. The pole at infinity has even order and does not ramify. Riemann–Hurwitz gives `2g−2=−16+10·4=24`. The obvious affine v=−2,−1,1 all give T=1, corresponding to the excluded denominator.

An exact modular test rules out every nondegenerate index `|n|≤1,000,000`. For each good prime p>5, reduce P and enumerate all its multiples, indexed modulo the order of its reduction. If T is finite modulo p, a rational v must be a unit there, since both v=0 and v=∞ map to the pole of T. Test the image of all nonzero residues by the formula above; always allow reduction of nP to infinity. Intersecting the resulting periodic subsets for primes through 277 leaves only n=0,1 in the stated nonnegative range. The existence of a rational point beyond this bound remains open. [Integer-only sieve](./asymmetric_cubic_family.py)

## Rational critical points

The derivative discriminant is `4c(7c−3)=c²(25+3T)`. The extra square condition is impossible over Q₅. If T is 5-integral, the squares T and T+3 force T≡1 modulo 5. Then 25+3T≡3. If T has negative 5-valuation the quotient (25+3T)/T has residue 3. Both alternatives contradict the required square classes. Thus this entire pencil is excluded from a construction requiring rational critical points.
