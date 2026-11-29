# Which quartic substitutions split three of Land's old factors?

Fix $D=-839$ or $2521$ and put $m=(a^2-s^2-D)/(2s)$ for a positive rational $s=u/v$ in lowest terms. This splits $m^2-D$ into $(m+s-a)(m+s+a)$. The additional old factor $m+c$, for $c\in\{1,-1,29,-29,41,-41\}$, splits into two rational linear factors in $a$ precisely when $s^2-2cs+D$ is a rational square.

**Complete finite classification.** For every positive rational center with denominator at most 30,000, the following are all centers with at least three such additional splittings. There is no numerator cutoff.

| $D$ | $s$ | Old shifts $c$ that split |
| ---: | ---: | --- |
| $-839$ | 38 | $1,-29,-41$ |
| $-839$ | 172 | $29,41,-41$ |
| 2521 | 30 | $-1,29,41$ |
| 2521 | 52 | $-1,29,41$ |
| 2521 | 108 | $29,-29,41$ |

For one required sign $c$, the integer square condition is

$$
(w-u+cv)(w+u-cv)=(D-c^2)v^2,\qquad w\ge0.
$$

The constants on the right have absolute value 840, 1680 or 2520. For each denominator the enumeration factors this integer, solves for $u$ using every signed divisor pair, and tests all six values by integer square root. If an odd prime dividing $v$ divided both factors then it would divide $u$, which justifies pruning those pairs. Taking each of the first four signs in turn covers every three-sign subset. An independent rectangular enumeration through $u<12000,\ v\le100$ recovered the same five examples. [Exhaustive C++ program](rational_centers.cpp)

For each center in the table, we also enumerated the possible $a\bmod 1680s$ with integral $m$ and $m^2\equiv1\bmod840$. At a prime above the range where the perturbation changes the second digit's half, count the adverse residue classes for each remaining quadratic separately and sum the counts. Units are taken modulo 840. At an integral or half-integral digit value, the sign of the perturbation decides the actual carry. A quadratic character whose conductor divides 840 excludes incompatible prime classes. The minimum summed bad-class counts are respectively 96, 128, 96, 96 and 64 out of the 192 classes per factor. At $s=108$, eight parameter classes attain the minimum, including $a\equiv16273\bmod181440$. Two residual quadratics still admit an adverse top digit on that class. These are residue counts, not occurrence probabilities. [Complete unit-class calculation](rational_classes.py)

There is also a qualitative restriction with no denominator limit. For any three distinct old shifts, a center splitting all three gives a rational point on $y^2=\prod_c(s^2-2cs+D)$. Each quadratic is separable, and no two share a root because $D\ne0$. This smooth projective curve has genus two. Faltings' theorem gives finitely many rational points, so only finitely many rational centers split three or more old factors for either $D$. It supplies no effective height bound. The classification above leaves denominators above 30,000 open. [Faltings, Endlichkeitssätze für abelsche Varietäten über Zahlkörpern](https://doi.org/10.1007/BF01388432)
