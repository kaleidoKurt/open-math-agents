# Local conditions on a further quadratic split of the fixed 193 orbit

Let \(P=1177191677, Q=72502724, r=\sqrt{97}, L=\mathbb Q(r)\), and put
\[
 k=73\cdot193,\quad u=73P,\quad a=73\cdot7093 Q^2,\quad b=73\cdot180Q^2,
 \quad w_0=\sqrt{73(7093+180r)},\quad w=Qw_0,\quad K=L(w_0).
\]
In the original coordinate \(v\), the monic associates of the residual irreducible octic have roots \(\beta\) with \(\beta^2=(u+w)/k=(P+(Q/73)w_0)/193\). Write \(G(v)=((kv^2-u)^2-a)^2-97b^2\).

## A denominator obstruction specific to factorization

Suppose \(G(CU^2+D)\) factors over \(\mathbb Q\), where \(C\ne0\) and \(D\) are rational. If \(D=m/n\) in lowest terms with \(n>0\), then
\[
  15\,565\,836=4\cdot3\cdot11\cdot13\cdot47\cdot193\mid n,
  \qquad |m|>49\,795\,109\,364.
\]
The numerator bound concerns the center of the new substitution in the fixed \(v\)-coordinate. The full-descent sieve below also gives a height restriction for arbitrary rational square values of the octic.

Indeed the extension \(\mathbb Q(\beta)/K\) is quadratic by the established irreducibility of the octic. If \((\beta-D)/C\) were nonsquare in \(\mathbb Q(\beta)\), a square root would have degree sixteen over \(\mathbb Q\) because it generates \(\beta\). Thus \((D-\beta)/(-C)\) is square. Taking the relative norm shows that
\[
 D^2-\beta^2=(kD^2-u-w)/k \quad\text{is square in }K.
\]
Its norm to \(L\) shows \((kD^2-u)^2-a-br\) is square in \(L\). This also forces a splitting of the original quartic \(F_{97}\) under the change \(T=(193D^2-P)/Q-(193/Q)U^2\), because the square in \(K\) is exactly the squared preimage under this reflected substitution of a root of \(F_{97}\).

* **At 2**, \(97\) is square in \(\mathbb Q_2\), and \(73(7093+180r)\equiv1\pmod8\) for both local roots \(r\). The embeddings with \(w_0\) and \(-w_0\) give \(\beta^2\equiv1,9\pmod{16}\), since \((P,Q/73,193)\equiv(13,4,1)\pmod{16}\). No square modulo 16 differs from both 1 and 9 by a square. If \(v_2(D)=-1\), then \(1-\beta^2/D^2\equiv5\pmod8\). Both alternatives contradict the relative norm. Thus \(4\mid n\).
* **At 3**, \(G\) has roots in \(\mathbb Q_3\) in every residue class. At 1 the valuations of \(G,G'\) are 5 and 2. At 3 they are 9 and 3. Hensel's lemma and evenness give all three residues. For integral \(D\), two embeddings give units \(D-\beta\) with opposite residues in \(\mathbb F_3^\times\). They cannot be in the same squareclass \(-C\).
* **At 11**, the primitive polynomial \((w_0^2-73\cdot7093)^2-97(73\cdot180)^2\) has four simple local roots congruent to 24, 45, 76, 97 modulo 121. Their \(\beta^2\) residues are 40, 66, 41, 67. The four tests that \(D^2-\beta^2\) is a square allow only \(D\equiv\pm1\pmod{11}\) among integral \(D\). One branch has \(\beta^2\equiv66\pmod{121}\), of valuation one. Its ramified quadratic completion has residue field \(\mathbb F_{11}\), and the unit \(D-\beta\) reduces to \(D\). The branch with \(\beta^2\equiv1\pmod{11}\) has a \(\mathbb Q_{11}\) root with \(\beta\equiv-D\), so \(D-\beta\) there reduces to \(2D\). A unit representing the rational squareclass \(-C\) has the same residue character at both places. The character of 2 is negative, a contradiction.
* **At 13 and 47**, the polynomial of \(w\) has distinct monic factors \(f\) modulo \(p\). Every integral \(D\) would satisfy \(k^{\deg f} f(kD^2-u)\in\mathbb F_p^2\) for every factor, by taking the residue norm of \((kD^2-u-w)/k\). Allow zero among the square residues. At 13 the factors are \(w^2+5w+5\) and \(w^2-5w+5\). The respective allowed \(D^2\) are \(\{1,3,4,12\}\) and \(\{0,10\}\). At 47 the first three factors \(w+8,w+15,w-15\) leave only \(D^2=9\), which fails for \(w-8\).
* **At 193**, the quartic in \(w\) reduces to \(w^2(w^2+76)\), with \(w^2+76\) irreducible and simple. It yields an unramified completion of degree two. As \(u\equiv17\pmod{193}\), the numerator \(kD^2-u-w\) is a unit for integral \(D\) at this place. The denominator \(k\) has valuation one, contrary to being square.

Finally \(D^2\ge (P+(Q/73)w_0)/193\) for the largest positive root by the real square condition. The inequality \(r>49/5\) gives \(w_0>804\), hence \(|D|>3199\). This proves the stated numerator bound. The two points at infinity still give local solutions near infinity, so these denominator restrictions do not establish global nonexistence.

## The exact Richelot Selmer groups

The genus-two quotient in the coordinate \(x=73Qh\) has model
\[
 C_0:\ y^2=k(x+u)N_{L/\mathbb Q}(x^2-a-br).
\]
Use the three factors \(G_1=k(x+u),G_2=x^2-a-br,G_3=x^2-a+br\). Their determinant in ascending coefficient order is \(2kbr\). The three Richelot brackets are \(4brx,\ k(x^2+2ux+a-br),\ -k(x^2+2ux+a+br)\). The dual equation is their product divided by the determinant. After translating its variable by \(t=x+u\), it is
\[
 C_1:\ y^2=-2k(t-u)N_{L/\mathbb Q}(t^2-(u^2-a)-br).
\]
Swapping the conjugate factors exchanges the last two brackets with a minus sign. The Richelot correspondence itself descends since on its quadratic in the target coordinate \(G_2 L_2=-G_3 L_3\). Equivalently, the Galois-stable partition defines the rational isogeny. [Yan, Proposition 2.1 and the correspondence in §2.2](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1259.pdf)

On each side, the nonrational pair classes form a permutation basis for the dual isogeny kernel. Its first Galois cohomology identifies by Shapiro and Kummer theory with \(L^\times/L^{\times 2}\). The boundary map on \([R-\infty]\) is evaluation of the corresponding monic quadratic above. Its divisor is twice the pair divisor, and its leading value at infinity is square. The conjugate value supplies the other coordinate after base extension. This function description applies to Galois-stable Richelot kernels. [Schaefer, §§2 and 4](https://arxiv.org/abs/1507.08325)

Both curves have good reduction away from the real place and the positive primes in
\[
 S=\{2,3,5,7,11,73,79,97,193,449,244393,M,N\},
 \quad M=661834286881,\quad N=423590335374787252513.
\]
Indeed the possible odd bad primes divide \(k b\cdot97(a^2-97b^2)((u^2-a)^2-97b^2)\), and the displayed primes exhaust these factors. At every other finite prime the unramified local group is the full local condition for a prime-to-residue-characteristic isogeny of abelian schemes.

The real quadratic field has class number one. Its Minkowski bound is \(\sqrt{97}/2<5\), and \((69+7r)/2\) and \(10+r\) have norms 2 and 3. Its units modulo squares are generated by \(-1\) and \(\epsilon=5604+569r\) since the latter has norm \(-1\). As a result \(L(S,2)\) has dimension 25. For each split prime in \(S\), the certificate specifies a generator of norm \(p\) paired with the rational prime. For 2 the listed element represents the same class as the norm-two generator. The inert primes are 5 and 7, and \(r\) supplies the prime over 97.

For each local field, the verifier supplies rational abscissae of points on both curves. It checks local squareness of the ordinate, evaluates the monic quadratic, and verifies independence. The sums of the exhibited dimensions are exact by the isogeny exact sequence. In detail, for \(\phi:J_0\to J_1\), the sum of the two local quotient dimensions is
\[
 \dim J_0(F)/2J_0(F)-\dim J_0[2](F)+\dim J_0[\phi](F)+\dim J_1[\hat\phi](F).
\]
The first difference is 0 at odd primes, 2 at \(\mathbb Q_2\) by the open 2-adic Lie subgroup of dimension two, and \(-2\) at \(\mathbb R\) by the connected real torus of dimension two. Each kernel has local dimension two at split places and one elsewhere. The table gives the two resulting local dimensions in the order original and dual curve.

| Place | Original | Dual |
|---|---:|---:|
| Real | 1 | 1 |
| 2 | 3 | 3 |
| 3 | 4 | 0 |
| 5 | 2 | 0 |
| 7 | 0 | 2 |
| 11 | 3 | 1 |
| 73, 79 | 1 | 3 |
| 97 | 1 | 1 |
| 193, 449, 244393 | 1 | 3 |
| \(M,N\) | 3 | 1 |

Imposing membership in the exhibited local span on the 25 global generators gives dimension **five on each side**. Both global kernels have one rational dimension. The same exact sequence over \(\mathbb Q\) gives \(\operatorname{rank}J_0(\mathbb Q)\le5+5-2=8\). This is an upper bound. The calculation determines neither whether a non-torsion point exists nor whether a candidate square center yields an actual split.

More specifically, the original-side Selmer group has basis \(-1,2,3,365,\omega\). The fifth generator is given in the verifier, and its norm class is \(3\cdot11MN\). Thus the norm-square condition for an affine rational point on the genus-three cover leaves the sixteen classes in \(\langle-1,2,3,365\rangle\). The preceding relative norm argument forces the identity class for an actual next split.

## The class-group contribution to full 2-descent

The ordinary quartic ideal class group has \(|\mathrm{Cl}(K)[2]|=4\). Inverting the primes above 3 and 11 already makes the ideal class group have odd order. In particular, the \(S\)-localized class group contributes no two-torsion to full descent.

Write \(\pi=1891+192r,\ \rho=119-12r,\ \sigma=5459+552r\). The identities \(\pi\bar\pi=73\) and \(\rho\sigma=7093+180r\) make \(K=L(\sqrt{\pi\bar\pi\rho\sigma})\). These four elements generate distinct prime ideals of norms \(73,73,193,244393\). Each is totally positive and is 3 modulo 8 at both places over 2. Thus exactly those four odd primes ramify. The unit \(-1\) is locally a norm everywhere, since every ramified residue field has size 1 modulo 4. The unit \(\epsilon\) has nonsquare residue 44 at the prime above 73 where \(r\equiv30\). Therefore the unit norm index is two by the Hasse norm theorem. Chevalley's ambiguous class number formula gives \(2^{4-1}/2=4\) ambiguous classes. Conjugation acts by inversion on ideal classes since the base has class number one. The ambiguous classes are therefore exactly the two-torsion. [Li and Yu, the Chevalley–Gras formula](https://arxiv.org/abs/2001.11413)

Adjoining \(\sqrt{73}\) and \(\sqrt{\pi\rho}\) gives an everywhere-unramified biquadratic extension of \(K\). At the odd primes their valuations in \(K\) are even, at 2 they are 1 modulo 8, and at infinity they are positive. Their valuation vectors on \(\pi,\bar\pi,\rho,\sigma\) are independent modulo the all-ones vector of the radicand, proving degree four over \(K\). It is therefore the maximal unramified elementary 2-extension with real places split. At the primes over 3 and 11 with \(r\equiv1\pmod3\) and \(r\equiv3\pmod{11}\), the quartic field has residue degree one. The signs on \((73,\pi\rho)\) are \((+,-)\) and \((-,-)\), respectively. Artin reciprocity shows that the two ideal classes span \(\mathrm{Cl}(K)/2\). This proves the asserted localization result. Full 2-descent still requires representatives of the quartic \(S\)-unit squareclasses and the full local Kummer intersection.

Run `python3 -IBS descent_certificate.py` to verify the numerical assertions using Python's standard library.

## Full 2-descent gives dimension seven

The full answer is \(\dim_{\mathbb F_2}\operatorname{Sel}^{(2)}(J_0/\mathbb Q)=7\), so **the rational Mordell–Weil rank is at most six**. The calculation avoids finding a generator for one global squareclass by using the parity supplied by the two Richelot Selmer groups.

The odd-degree quintic has splitting algebra \(\mathbb Q\times K\), so the norm-square subgroup identifies with \(K^\times/K^{\times2}\). The first, rational component is determined by the quartic norm. For a finite point of abscissa \(x=m/n\), the quartic component of the Kummer map is \(k(x-Qw_0)\). This follows either by the change to the monic quintic with horizontal coordinate \(kx\), or by evaluating on the point minus infinity. The finite point \(x=-u\) has a nonzero quartic component and uses the same formula. For the trace of a quadratic point the component is the norm of this element. [Schaefer, §3](https://arxiv.org/abs/1507.08325) · [Stoll, *Implementing 2-descent for Jacobians of hyperelliptic curves*](https://www.impan.pl/shop/publication/transaction/download/product/83397)

In the order of \(S\) displayed above, the numbers of local field factors of \(K\) are
\[
 4,4,2,2,4,2,3,2,2,2,2,3,3.
\]
Their sum is 35. The quartic field is totally real and its \(S\)-class group has odd order. The \(S\)-unit theorem and the exact sequence for squareclasses of even valuations outside \(S\) therefore give \(\dim K(S,2)=35+4=39\). A list of 38 elements with \(S\)-supported absolute norms in `full_descent_certificate.py` has independent images already in the product of the completions at \(S\) and infinity.

The same verifier lists points that give exact full local Kummer images. At an odd prime with \(d\) quartic field factors, the rational local two-torsion has dimension \(d\) by the branch partition of the odd-degree quintic. Hence the local Kummer image has dimension \(d\). At 2 the dimension is \(4+2=6\), and at the real place it is \(4-2=2\). The exhibited elements span these dimensions. Three generators are traces of points over unramified quadratic extensions. At 2 their abscissae are \((-8+8\sqrt{-3})/2\) and \(-12+24\sqrt{-3}\), and at 7 the abscissa is \(7\sqrt{-1}\). The verifier checks local square roots of their ordinates by reduction of the normalized units and Hensel's lemma. All other witnesses have rational abscissae.

The linear map from the 38 exhibited global classes to the product of the local squareclass groups modulo the local Kummer images has rank 31. Its kernel therefore has dimension seven. Each kernel element satisfies the good-prime conditions outside \(S\), where both the isogeny and the multiplication-by-two local condition are unramified. A 39th generator can increase the kernel dimension by at most one. Consequently \(7\le\dim\operatorname{Sel}^{(2)}J_0\le8\).

For completeness, the parity argument applies without assuming that rational two-torsion is split or that the Tate–Shafarevich group is finite. The standard sequence for \([2]=\hat\phi\phi\) gives
\[
 0\longrightarrow J_1[\hat\phi](\mathbb Q)/\phi J_0[2](\mathbb Q)
 \longrightarrow \operatorname{Sel}^{\phi}J_0
 \longrightarrow \operatorname{Sel}^{(2)}J_0
 \longrightarrow \operatorname{Sel}^{\hat\phi}J_1.
\]
The first term has dimension one, as \(J_0[2](\mathbb Q)=J_0[\phi](\mathbb Q)\). The last arrow has image the radical of the Cassels–Tate pairing pulled back from \(\Sha(J_1)\) to \(\operatorname{Sel}^{\hat\phi}J_1\). This is the dual-isogeny case of the general isogeny-composition exactness theorem. The principal polarization of \(J_1\) is induced by a rational theta divisor because \(C_1\) has a rational point at infinity. Its Cassels–Tate pairing is therefore alternating. Since the group carrying this restricted pairing has dimension five and exponent two, its radical has odd dimension. The full Selmer dimension is \(5-1\) plus that odd dimension, which selects seven. The quotient \(J_0(\mathbb Q)/2J_0(\mathbb Q)\) injects into this group and has dimension \(1+\mathrm{rank}\,J_0(\mathbb Q)\). [Morgan and Smith, §6.1](https://arxiv.org/pdf/2103.08530#page=40) · [Poonen and Stoll, *The Cassels–Tate pairing on polarized abelian varieties*](https://arxiv.org/abs/math/9911267)

In particular the seven known passing classes span the whole 2-Selmer group. Rational generators and the contribution of \(\Sha[2]\) remain undetermined. Run `python3 -IBS descent_certificate.py` and then `python3 -IBS full_descent_certificate.py` with both scripts in the same directory.

## Every rational square center lies in the trivial full 2-cover

Suppose \(v=m/n\) in lowest terms, \(n>0\), and \(G(v)\) is a rational square. Put \(x=kv^2-u\). The class of \(k(x-Qw_0)\) is **trivial in \(K^\times/K^{\times2}\)**. In particular
\[
 471\,692=4\cdot13\cdot47\cdot193\mid n,\qquad |v|>3199,
 \qquad |m|>1\,508\,942\,708.
\]
These conclusions now hold for every affine rational point on the genus-three cover. The stronger denominator multiple \(15\,565\,836\) above uses an actual quadratic factorization. The rational existence question remains open.

For the proof, the induced point on \(C_0\) has abscissa \(x\), since \(k(x+u)=k^2v^2\) and \(N(x^2-a-br)=G(v)\). Its full 2-Kummer image is \(k(x-Qw_0)\), whose absolute norm is square. Among the 128 classes of the full Selmer group, 64 have square rational norm. All are represented by products of the 38 explicit \(S\)-units in the preceding section. The verifier imposes necessary finite residue conditions on those 64 classes.

| Local condition | Remaining global classes |
|---|---:|
| Square norm | 64 |
| Modulo \(2^{10}\) | 12 |
| Modulo 31 | 8 |
| Modulo 47 | 4 |
| Modulo \(7^2\) | 2 |
| Modulo \(79^2\) | 1 |

For integral \(v\) at a prime, set \(v=t\) and evaluate \(k(kt^2-u-Qw_0)\) at each residue \(t\). For a pole, set \(t=1/v\in p\mathbb Z_p\) and evaluate \(k(k-(u+Qw_0)t^2)\), which differs by a square. At 31 and 47 the primitive quartic of \(w_0\) splits into four distinct linear factors, so quadratic characters in four prime fields suffice. At 2 there are four \(\mathbb Q_2\) factors. At 7 both factors are unramified quadratic fields, and at 79 there are one unramified quadratic and two rational factors. For an unramified quadratic field of odd residue characteristic the valuation is given by the minimum of the two coordinate valuations in a residue-field basis. The quadratic character of a unit is the character of its residue norm. The enumeration allows every possible class for a zero residue and every compatible unit class when a 2-adic residue has insufficient precision. Thus no actual point is discarded by a failure to lift. Run `python3 -IBS square_center_sieve.py` in the same directory as the other two certificates.

The sole survivor is the identity. This makes \((x-Qw_0)/k\) square in \(K\), so the 2-, 13-, 47-, 193-adic and real arguments above apply. Equivalently, every rational square center on this fixed orbit would already split the original quartic under \(T=(193v^2-P)/Q-(193/Q)U^2\). This last assertion concerns the original quartic under that reflected substitution. The stronger problem of splitting the degree-eight polynomial after a further quadratic substitution still imposes the square condition in \(\mathbb Q(\beta)\).
