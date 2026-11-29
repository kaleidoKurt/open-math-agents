# Rank zero by direct Hilbert reciprocity

This replaces the Cassels pairing in [the rank-zero proof](./RankZero193.md). It uses the ordinary quadratic Hilbert reciprocity law and three finite calculations in $\mathbb Z[\sqrt{-6}]/2^k$. It proves directly that none of the three remaining 2-coverings has a rational point over $K=\mathbb Q(\omega)$, $\omega^2=-6$.

Write $e=(36,-37,78-12\omega)$ and use projective coordinates $(U,z_1,z_2,z_3)$. The cover attached to $d=(d_1,d_2,d_3)$ is the equality of the three expressions $d_i z_i^2+e_i U^2$. The independently verified 2-descent leaves sixteen squareclass triples. The four torsion triples and their translations by $A=(2,1,2)$, $B=(-2,-2,1)$, and $AB=(-1,-2,2)$ account for all sixteen. For example, the first coordinate of each nonidentity torsion triple has odd valuation at a prime above 73, whereas no difference between two of these four representatives does. A global point in a torsion translate would give a global point in its representative by subtracting the torsion point. [Independent local descent verifier](local_certificate.py)

For each named conic omit $z_i$ and write its equation in the other two coordinates $z_j,z_k$, in increasing index order, and $U$. Its coefficients are $(d_j,-d_k,e_j-e_k)$. The table gives two rational points of tangency on the indicated conics and a rational number $b$.

| Cover | $b$ | First conic and point $(z_j,z_k,U)$ | Second conic and point |
|---|---:|---|---|
| $A$ | $-2$ | omit 1, $(3,1+3\omega,1)$ | omit 2, $(1,1,0)$ |
| $B$ | $2$ | omit 1, $(2+3\omega,3-2\omega,1)$ | omit 3, $(1,1,0)$ |
| $AB$ | $-2$ | omit 1, $(1+6\omega,3+2\omega,2)$ | omit 2, $(2-\omega,2+2\omega,1)$ |

Given a diagonal conic $\sum a_i X_i^2=0$ and tangent point $Q$, its tangent form is $L=\sum a_i Q_i X_i$. A sign switch in coordinate $i$ gives another tangent $L'$ with the identity

$$
L L'=-a_j a_k(Q_jX_k-Q_kX_j)^2,\qquad \{i,j,k\}=\{1,2,3\}.
$$

Consequently $L$ and $(-a_j a_k)L'$ represent the same squareclass wherever both are nonzero. This gives several choices of tangent at each local point, including near the zero of the original tangent. Ratios of any two corrected choices are squares in the conic function field. At a point where those two choices are nonzero their ratio is still a square, even if the original choice vanishes there: a square root of a regular unit in the function field has valuation zero in the local ring of the smooth conic and can be evaluated. At least two sign choices give distinct tangents to the conic, and distinct tangents cannot both vanish on it.

If a global point existed, choose global corrected tangent values nonzero there and put $G=L_1L_2$ for their product, using the two conics from its row of the table. Scaling its projective coordinates changes $G$ by a square. We now compute every symbol $(G,b)_v$.

**Odd and complex places.** At 73 and 193 both $2$ and $-2$ are squares already in $\mathbb Q_p$. At 3 the same holds for $-2$. For the row $B$ with $b=2$, the two conics used have right-hand constants $115-12\omega$ and $73$ up to sign, both units at 3. At every remaining odd place the two conics in that row have smooth reduction, with primitive integral tangent points and unit coefficients. Indeed the only additional right-hand constant, $42-12\omega=6(7-2\omega)$, is a unit away from 2, 3 and 73. Correction constants from sign switches are units at the same places. The conic coordinates projected from a primitive projective covering point are primitive, since their simultaneous vanishing in the residue field forces the omitted coordinate to vanish as well. A primitive smooth tangent on a smooth conic has even valuation at any primitive point with nonzero tangent value. In integral coordinates putting the tangent point at $(1:0:0)$ and its tangent at $Z=0$, the equation reads $Z(aX+bY+cZ)=uY^2$ with $a,u$ units. This proves the parity at the tangent point of the reduction. Away from it the valuation is zero. Therefore $(G,b)_v=+1$ at every odd place and at the complex place.

**The place above 2.** The Hilbert-symbol norm identity gives $(z,b)_{K_2}=(N z,b)_{\mathbb Q_2}$ because $b$ is rational. Write $N z=2^v u$ with $u$ odd. For $b=-2$ the symbol is positive exactly when $u\equiv1,3\bmod8$; for $b=2$ it is positive exactly when $u\equiv1,7\bmod8$. These are the standard rational dyadic formulas.

The finite check normalizes the first unit projective coordinate to 1. An element $a+b\omega$ is a unit exactly when $a$ is odd. In each of the four resulting charts, one freely chosen ring residue determines $U$ and one $z_i$, hence the common expression $d_i z_i^2+e_i U^2$. A table of all ring square roots enumerates the other two coordinates. Every dyadic point occurs in a normalized residue.

For a tangent value $z=a+b\omega$ known modulo $q=2^k$, remove its common power $2^h$ from the two coefficients. This leaves its Hilbert sign unchanged. Once $q/2^h\ge8$, the primitive coordinates determine the norm modulo 16. Its valuation is zero when the real coefficient is odd and one otherwise, so the odd norm part modulo 8 is determined. The verifier tries the sign-switched and corrected forms whenever more precision would be necessary. Here are the complete counts, including all projective residues that satisfy the equations modulo $q$ whether or not they lift.

| Cover | $q$ | Negative | Positive | Undetermined |
|---|---:|---:|---:|---:|
| $A$ | 32 | 65,536 | 0 | 0 |
| $B$ | 16 | 16,384 | 0 | 0 |
| $AB$ | 32 | 65,536 | 0 | 0 |

Thus for each proposed global point $\prod_v(G,b)_v=-1$, in contradiction to Hilbert reciprocity. All three non-torsion cosets and their torsion translates are excluded. This proves rank zero without a Cassels–Tate pairing computation. Run `python3 -I -S -B reciprocity193.py` for the self-contained finite certificate. [Verifier](./reciprocity193.py)
