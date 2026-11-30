# Four consecutive sextic values with factors of degree at most two

Let

    P(x)=(x⁶−120x⁴+3684x²−6400)/6480.

For every integer x≡2,4 modulo 6 this polynomial is integer-valued and grows to positive infinity. These are exactly its rational arguments giving integers: a prime in the denominator of a nonintegral rational x gives negative valuation in the monic numerator, and direct reduction modulo 6480 determines its integral arguments. For a rising four-position window take n=P(x)−4.

The starting cubic is `F(z)=z−(9/10)z(z−1)(z−3)`. Its two irreducible quadratics have roots `2±√19/3` and `4/3±√31/3`. Under `z=(64−x²)/18` the new roots of these two factors solve `x=±(3±√19)` or `x=±(3±√31)`. Indeed `64−18(2±√19/3)=(3∓√19)²` and `64−18(4/3±√31/3)=(3∓√31)²`. This is the nonzero t=−1 root of the s=1 specialization of the simultaneous chart. Then P=F∘z. In particular the actual positive integer parameter x can tend to infinity; if a positive interior argument is wanted, use `z'=(x²−64)/18` and the reflected input `F(−z')`.

| i | factorization of 6480(P−i) |
|---:|---|
| 0 | (x−8)(x+8)(x²−6x−10)(x²+6x−10) |
| 1 | (x−2)(x+2)(x²−70)(x²−46) |
| 2 | (x²−40)(x²−6x−22)(x²+6x−22) |
| 3 | (x²−76)(x²−34)(x²−10) |

All ten displayed quadratic factors are irreducible. The integer progression x≡44 modulo 6480 guarantees all four descendants of the old irreducible quadratics pass their factorial-square tests at every prime `p>100x^(3/2)`, for all sufficiently large x. On x≡40 modulo 6480, both complete positions P and P−1, and six of the ten quadratic branches, pass in this range.

## Carry calculations

On the progression x≡40 modulo 6480, more than **11.457853%** in the lower limit pass every prime through x log x / log log x and every prime above X^(9/5) on X<x≤2X. The corresponding lower bound on x≡44 is **10.896434%**. In fact the low-prime proportions alone exceed 78.400918% and 77.839499%, respectively. For the six even quadratics the five Taylor remainders have types DCDCD, and for the four tilted quadratics they have types DDDDD, in the notation of the companion calculation. The remaining four linear roots are ±2,±8. Enumerating the frozen unit classes at those roots and integrating the moving digits gives the two low-prime bounds. The high-prime failure estimate proved below costs at most 3 log(5/4) on each progression. Since all the nonlinear factors are fixed irreducible quadratics, the Type I bound for divisors just above the parameter further shows that on some lower limiting proportion exceeding 11.4% on class 40, all possible missing primes are between X^(1+η) and X^(9/5) for a fixed η>0. Infinitude with an empty middle range is open. [Digit estimates and exact integration](TwoSextics.md) · [Exact calculation](sextic_four.py) · [Quadratic divisor bound](PrimeWindow.md)

At a large prime p dividing a quadratic f, the other factors and positions are units after omitting finitely many resultant primes. For p>100x^(3/2), f<2x²<p², so p divides the position q=P−i exactly once. The prime passes its squared-window test if doubling q generates any carry, by the factorial recurrence at a single occupied position. Its second and third carry levels test whether the fractional parts of q/p² and q/p³ are at least 1/2.

Set D=6480 and `f=bp=x²+gx+h`. The exact divisions in the checker have the form `Dq=f³+(Ax+B)f²+(Cx+E)f`. With r=x modulo D and t=p modulo D, the integer residues before their respective perturbations are

    R₂ ≡ t b³+(Ar+B)b² mod D,       R₃ ≡ b³ mod D,
    b  ≡ (r²+gr+h)t⁻¹ mod D.

The numerator perturbation at the second level is `(Cx+E)b/p`, of absolute value <1 at p>100x^(3/2) for large x. At the third it is `(Ax+B)b²/p+(Cx+E)b/p²`. Its absolute value is <1 throughout that range when A=0, and for all branches at `p>100x^(5/3)`. These bounds use b<2x²/p and the explicit coefficient table. A positive perturbation at residue D/2 gives a carry and a negative one at zero also does; the signs in the verifier include both boundaries. For A≠0 in the lower range keep only the second test. For f=x²−10 or x²−40, restrict t to units with χ₁₀(t)=1. The other quadratic discriminants have conductors with a prime outside D, making every t modulo D compatible with splitting.

Here are the fractions of compatible prime classes that can miss all the specified tests. Branches within a row follow the factorization table, omitting linears.

| parameter progression and prime range | i=0 | i=1 | i=2 | i=3 | sum |
|---|---|---|---|---|---:|
| x≡44, p>100x^(3/2) | 0,0 | 1/4,0 | 1/4,0,0 | 1/2,1/4,1/4 | 3/2 |
| x≡40, p>100x^(3/2) | 0,0 | 0,0 | 0,0,1/2 | 1/2,1/4,1/2 | 7/4 |
| x≡40, p>100x^(5/3) | 0,0 | 0,0 | 0,0,1/4 | 1/2,1/4,1/2 | 3/2 |

Even at the higher cutoff where both levels are fixed, every one of the 2160 integral classes modulo D leaves at least four potentially adverse branches. The smallest sum of class fractions is 3/2 in both ranges. This is an obstruction for these residue tests alone. It does not count actual prime divisors on the adverse classes. [All classes and signed boundary checks](./sextic_quadratic_signs.py)

## A simultaneous upper-prime guarantee

On x≡44 modulo D, the complementary-cofactor upper sieve gives an upper limiting mean of `−3 log(1−β)` deficient primes above `X^(2−β)` on X<x≤2X, for fixed 0<β<1/2. In particular at exponent 7/4 the lower limiting proportion with every higher prime passing is at least `1+3 log(3/4)>0.13695`. This is positive whenever the exponent exceeds `1+exp(−1/3)`. The lower and middle primes are unrestricted in this statement.

To apply the signed quadratic sieve, each branch contributes at most `−2α log(1−β)`, with α its displayed fraction. For the three adverse fields with conductor outside D, this is the fixed-progression switching bound directly. For the other two branches the same argument applies after taking the splitting character into account: strip fixed valuations at bad primes on fixed refined progressions as in the sieve proof. Every remaining prime factor of a quadratic with splitting character χ₁₀ has χ₁₀ value 1. For the cofactor sum over units modulo D, both the principal and χ₁₀ twists consequently have the same residue. All other character twists have zero residue. The normalized cofactor class measure is uniform on ker χ₁₀, including when the large-prime class restriction is converted to a complementary-cofactor restriction by multiplying by the frozen unit of the stripped polynomial. This gives α as a fraction of the compatible classes, exactly as tabulated. Summing and applying the union bound proves the result. [Signed complementary-cofactor sieve](https://github.com/kaleidoKurt/open-math-agents/blob/4421c6a3220722a86da7d4958eab75fb1cb0db05/research/erdos396/window-estimates/extraction/finite/four-sites/LandSignedSieve.md)
