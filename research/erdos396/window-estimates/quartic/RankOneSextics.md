# A rank-one family of four consecutive sextic values

Every nondegenerate rational point of this pencil gives an integral progression on which four consecutive positive numbers factor into integer polynomials of degrees at most two, up to fixed denominators. The second explicit shape contains full width-four passes. For this shape the two frozen upper carry levels leave potentially adverse prime residue classes at no fewer than nine quadratic branches on every progression.

## Rational shapes

Write `f(z)=z³−Az`, normalize a rational root of `f=2B` to 1 and take the four levels `−B,0,B,2B`. Then `B=(1−A)/2`. If `f(x)=B`, the other two roots at B are `(-x±sqrt(4A−3x²))/2`, and `A=(2x³−1)/(2x−1)`. With `u=1/x` the square condition becomes

    s²=(u−2)(4u³−3u−2),       s=u(2−u)sqrt(4A−3x²).

The substitutions `Z=15+24/(u−2)`, `Y=24s/(u−2)²` and `u=2+24/(Z−15)` give `Y²=Z³−99Z+414`. The point `G=(15,48)` has infinite order since `3G=(7/9,496/27)` violates the integral-coordinate condition for rational torsion on this integral short Weierstrass model. The rational map to A has finite fibers. This proves infinitely many distinct normalized shapes, after discarding its finite exceptional set. The plane cubic given by the sum and product of the split roots satisfies `w³−w(x²+xy+y²)+2xy(x+y)=0`. [Elliptic curve 162.a1](https://www.lmfdb.org/EllipticCurve/Q/162/a/1)

| point | A | B | roots at B |
|---|---|---|---|
| 2G | 31/16 | −15/32 | −3/2, 1/4, 5/4 |
| 3G | 2689/225 | −1232/225 | −11/3, 7/15, 16/5 |
| 4G | 977089/1517824 | 540735/3035648 | −65/112, −59/176, 141/154 |

Write `D=1+16A/9` and substitute `z=3(a²−D)/8`. For the central pair `z=±sqrt A`, the two values `D+8z/3` are `(1±4sqrt(A)/3)²`. For the pair at `2B`, `z=−1/2±sqrt(A−3/4)`, the corresponding squares are `(1±4sqrt(A−3/4)/3)²`. Consequently each of the two partial quadratic fibers gives two rational quadratic factors after substitution. The remaining eight original rational roots give even quadratics, some of which may split even further. For `2G`, setting `X=3a` gives `(32/15)f((X²−40)/24)=P(X)−2` exactly, where `P` is the previously checked sextic. Its upper-prime guarantee is already counted. In the former asymmetric cubic pencil, the cases `c=−9/10,−9/40` have inflection levels 2 and 3/2, respectively. The cases `225/56,−64/945` are the two genuinely asymmetric ones. [Earlier sextic](./AsymmetricSextic.md)

## Integral progressions on every shape

Let d be the minimal positive common denominator of the three split roots. Let `r₁,r₂,r₃` be the integer roots after scaling. Put `A₀=d²A`, `B₀=d³B=r₁r₂r₃=d(d²−A₀)/2`, `W=9d²+16A₀`, `X=3da`, and `m=(X²−W)/(24d)`. Both `A₀=r₁²+r₁r₂+r₂²` and B₀ are integers. Assume `B₀≠0`. We seek integral m with `B₀ | m³−A₀m`. Let `J=24d|B₀|`. Locally at each prime of J, choose `m₀=0` or `m₀=d` and solve `X²≡W+24d m₀ (mod p^{v_p(J)})`. Since both m₀ satisfy the divisibility, CRT gives the desired progression modulo J.

* For odd `p|d`, at least one old root is a unit by minimality. Their product is 0 modulo p and their sum is 0, so two are opposite units. Then `A₀` is their common nonzero square modulo p and `W≡16A₀` lifts.
* For odd `p|B₀` with `p∤d`, the two targets are `25d²` and `49d²` modulo p. At least one is a unit square and lifts.
* If `p=3` divides neither d nor B₀, only one power of 3 is needed and `W≡A₀≡(r₁−r₂)² (mod 3)`.
* If d is odd, `W≡1 (mod 8)` is a 2-adic square. If `k=v₂(d)>0`, exactly two old roots are odd. Then `A₀` is odd and the sole even root has order `v₂(B₀)=k−1`, so `k≥2`. For `k≥4` that root is divisible by 8, giving `W/16≡A₀≡1 (mod 8)`. For `k=3` the root is 4 modulo 8, so `A₀≡5` and `9(d/4)²≡4 (mod 8)`, with the same result. For `k=2` we have `A₀≡3 (mod 4)` and `9(d/4)²≡1 (mod 4)`. Thus `W≡0 (mod 64)` and 64 is exactly the 2-part of J.

As `X→+∞`, the resulting `(m³−A₀m)/|B₀|` tends to positive infinity. Subtracting the four normalized levels gives four consecutive positive integer positions. All their prime divisors are `O(X²)` away from a fixed finite set, on every such progression.

## The new 3G sextic

Take `L=18480·360³`, `V=X²−45049` and `R=(V³−2689·360²V)/L`. Here `d=15`, `A₀=2689`, `B₀=−18480`. The class `X≡64843 mod 6652800` is one sufficient integral progression. The factors of the numerator of position `R+i` are as follows.

| i | factors |
|---:|---|
| −1 | (X²−64849)(X²−42529)(X²−27769) |
| 0 | (X²−90X−40999)(X²−45049)(X²+90X−40999) |
| 1 | (X²−62329)(X²−47569)(X²−25249) |
| 2 | (X²−90X−38299)(X²−50449)(X²+90X−38299) |

All twelve quadratics are irreducible, and in every case the quadratic splitting field has a conductor prime outside L. Take `n=R−2`. Exact finite checks give `((n+4)!)² | (2n)!` at the following parameters.

| X | n |
|---:|---:|
| 2063 | 86599016 |
| 4363 | 7943545779 |
| 4943 | 16824010082 |
| 5623 | 36504064995 |
| 13777 | 7925181380021 |

The checker factors all four integers `n+1,…,n+4` and applies Legendre's formula to every prime in their union. All other primes already satisfy the factorial inequality because `binom(2n,n)` is an integer. [Exact shape and finite-witness checks](./rank_one_sextics.py)

## Signed upper-prime tests

For each branch `f=X²+gX+h`, exact division gives `L(R+i)=f³+(AX+B)f²+(CX+E)f` with branch-specific coefficients. Put `u=p⁻¹ mod L`. For `p|f`, the second and third levels of the doubling test have respective frozen numerator classes `S₂u²` and `S₃u³ mod L`, where `S₂=f²(f+AX+B)` and `S₃=f³`. Take the second perturbation sign from `CX+E` and the third from the first nonzero coefficient in `(A,B,C,E)`. At half a positive perturbation supplies a carry. At zero a negative perturbation supplies a carry. As in the previous sextic, for sufficiently large fixed C*, the second test applies at `p>C* X^(3/2)` and the third at that cutoff for the even branches. Both tests apply to all branches for `p>C* X^(5/3)`. At those primes each occupied position has p-order one, since `f<p²` and pairwise polynomial resultants are fixed. [Derivation of perturbation bounds](./AsymmetricSextic.md)

The primary factors of L are `2¹³,3⁷,5⁴,7,11`. Direct reduction at each shows the raw joint residues and the integrality condition have periods `256,27,25,7,11`, with `40,6,6,5,6` admissible classes. Therefore there are exactly 43,200 integral classes of period `13,305,600`, and each joint residue pair reduces to a fraction with denominator dividing `147840`. The checker exhausts them all. Its orbit reduction multiplies a residue pair by `(u²,u³)` for a unit chosen separately at each primary factor. This preserves the exact joint distribution by CRT. An independent direct enumeration checks both extremal progressions. All units of the phase modulus occur among compatible prime classes because each quadratic splitting character has a conductor prime outside L.

At `X≡260363 mod 13305600`, the aggregate fractions of potentially adverse prime classes achieve the global minima `163/60` in the lower range and `32/15` in the higher range. In either range at least nine of the twelve branches have positive adverse fractions in every integral class. The class `X≡426377` attains nine. These are obstructions to eliminating branches with the specified two frozen tests. For the higher range, the signed complementary-cofactor sieve gives upper mean `−(64/15)log(1−β)` for deficient primes above `T^(2−β)` on `T<X≤2T` in the minimizing class, for fixed `0<β<1/3`. Thus at least `1+(64/15)log(4/5)>0.04792` in lower limiting proportion pass all primes above `T^1.8`. Infinitely many complete width-four passes on these families remain unproved. [Exact all-class exhaustion](./rank_one_sextic_exhaust.py) · [Signed cofactor sieve](https://github.com/kaleidoKurt/open-math-agents/blob/0e1997eacf026219480cf45ddaa52e6af14aa1b9/research/erdos396/window-estimates/extraction/finite/four-sites/LandSignedSieve.md)
