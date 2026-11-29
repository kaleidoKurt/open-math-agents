# The complementary Jacobian on the fixed 193 orbit

Write \(P=1177191677,\ Q=72502724,\ T(v)=(193v^2-P)/Q\), and
\[
 H(h)=(73h^2-7093)^2-180^2\cdot97.
\]
A square value of the remaining octic gives \(y^2=H(T(v))\). The square scaling by \(180^2\) preserves precisely the rational-square condition.

**The integral case is completely excluded.** The only rational \(h\) for which \(Qh\in\mathbb Z\) and \(H(h)\) is a rational square are \(h=\pm12331/1106\). To prove this, set \(u=Qh,\ L=73u^2-7093Q^2\). The rational square \(L^2-180^2\cdot97\,Q^4\) is an integer, hence its square root \(z\) is an integer. The two integers \(L\pm z\) have the same sign and fixed product
\[
  180^2\cdot97\,Q^4
 =2^{12}3^4 5^2 7^4 73^4 79^4 97\cdot449^4 .
\]
For every positive divisor \(l\) and its complementary divisor \(r\ge l\) of the same parity, test the two possible values \(73u^2=7093 Q^2\pm(l+r)/2\). The product has exactly 243750 positive divisors. The two signed values of \(u/Q\) above exhaust the square tests. Their values of \(v^2=(Qh+P)/193\) are \(368845303/193,\ 1985538051/193\), respectively in increasing order of \(h\), each with odd valuation at 193. An integer \(v\) gives integral \(Qh\), so this rules out every integer \(v\) without a height cutoff. [Exact divisor and reduction verifier](./fixed_orbit.py)

## The genus-two quotient

The curve \(y^2=H(T(v))\) has genus three. The quartic \(H\) has distinct roots and none is \(-P/Q\), as can also be checked at 13. The involution \((v,y)\mapsto(-v,y)\) gives the elliptic quotient \(y^2=H(h)\). Multiplying this involution by the hyperelliptic involution instead gives the genus-two quotient
\[
 C:\quad z^2=193(Qh+P)H(h),\qquad (v,y)\longmapsto (T(v),193vy).
\]
This square scaling gives \(C\) a single rational point at infinity and the rational branch point \(W=(-P/Q,0)\). Write \(J=\operatorname{Jac}(C)\).

**The rational torsion is exactly \(J(\mathbb Q)_{\mathrm{tors}}=\{0,[W-\infty]\}\).** For odd primes in this table, the derivative of the quartic, the nonzero leading coefficient and the resultant with \(Qh+P\) give smooth reduction. In detail one checks that the prime divides none of \(2\cdot73\cdot97\cdot180\cdot193\cdot Q\), \(7093^2-180^2\cdot97\), and \((73P^2-7093Q^2)^2-180^2\cdot97\,Q^4\).

| \(p\) | \(\#C(\mathbb F_p)\) | \(\#C(\mathbb F_{p^2})\) | \(\#J(\mathbb F_p)\) |
|---:|---:|---:|---:|
| 13 | 8 | 194 | 116 |
| 23 | 22 | 562 | 500 |
| 41 | 42 | 1674 | 1678 |

To reproduce the first two columns, sum \(1+\chi(g(x))\) over the finite field for the displayed quintic \(g\), then add the point at infinity. In the quadratic extension evaluate the character by applying the prime-field character to the norm. The last column is \((\#C(\mathbb F_p)^2+\#C(\mathbb F_{p^2}))/2-p\). Prime-to-\(p\) torsion injects at good reduction. Since \(\gcd(116,1678)=2,\ 13\nmid1678,\ 41\nmid116\), the global torsion has order at most two. The class \([W-\infty]\) is nontrivial and killed by two, since \(h+P/Q\) has divisor \(2W-2\infty\) and a positive-genus curve has no degree-one map to the projective line.

**Its full geometric endomorphism ring is \(\mathbb Z\).** At 13 and 23 the Frobenius polynomials calculated from the first two point counts above are respectively
\[
 Z^4-6Z^3+30Z^2-78Z+169,\qquad
 Z^4-2Z^3+18Z^2-46Z+529.
\]
For a root \(\gamma\), \(s=\gamma+p/\gamma\) equals a conjugate of \(3+\sqrt5\) at 13 and \(1+\sqrt{29}\) at 23. Put \(R_p=\mathbb Q(s)\). The two respective conjugates of \(s^2-4p\) are \(-38\pm6\sqrt5\) and \(-62\pm2\sqrt{29}\). They are negative at both real embeddings, and their products are \(16\cdot79\) and \(16\cdot233\). Neither product is a square in the corresponding quadratic field. Thus \(K_p=R_p(\sqrt{s^2-4p})\) has degree four and fails to contain the square root of the conjugate radicand. In particular \(K_p/\mathbb Q\) is non-Galois, and its unique quadratic subfield is \(R_p\).

No positive power of \(\gamma\) belongs to the real field \(R_p\). Otherwise \(\gamma/\bar\gamma\) would be a root of unity. Its sum with its inverse equals \(s^2/p-2\), whose rational trace is \(-24/13\) at 13 and \(-32/23\) at 23. This is incompatible with algebraic integrality. Since \(R_p\) is the only quadratic subfield, every \(\gamma^n\) still has degree four. Consequently the characteristic polynomial of every Frobenius power is separable and irreducible. Its centralizer on a prime-to-\(p\) rational Tate module has dimension four.

Every geometric reduction endomorphism is defined over a finite field extension. One extension suffices for generators of the endomorphism ring, so all their Tate actions commute with a common Frobenius power. The faithful Tate-module representation and the four-dimensional subfield \(\mathbb Q[\mathrm{Frob}_p]\) now identify the full reduction endomorphism algebra with \(K_p\). Specialization at good primes embeds \(\operatorname{End}^0_{\overline{\mathbb Q}}(J)\) into both fields. A nontrivial subfield common to these quartics would give them isomorphic quadratic subfields, whereas \(\mathbb Q(\sqrt5)\ne\mathbb Q(\sqrt{29})\). Thus the geometric algebra is \(\mathbb Q\) and its endomorphism ring is \(\mathbb Z\). In particular \(J\) remains simple over \(\overline{\mathbb Q}\). It has no elliptic quotient over any number field. [Lombardo, *Computing the geometric endomorphism ring of a genus 2 Jacobian*](https://arxiv.org/abs/1610.09674) · [Tate, *Endomorphisms of abelian varieties over finite fields*](https://pazuki.perso.math.cnrs.fr/index_fichiers/Tate66.pdf)

Any affine rational solution \((v,y)\) gives a nontorsion point of \(J(\mathbb Q)\). The value \(v=0\) has already been excluded by the divisor test, and the irreducible quartic \(H\) has no rational root. Thus its image on \(C\) is distinct from \(\infty,W\). The Abel–Jacobi map \(S\mapsto[S-\infty]\) is injective on the geometric curve, and the two torsion classes have already been accounted for. A certified rank-zero computation for \(J(\mathbb Q)\) would therefore exclude all remaining rational \(v\).

## Data needed for a rational rank bound

For the standard full 2-descent the quintic splitting algebra is \(\mathbb Q\times K\), where
\[
 K=L\bigl(\sqrt{73(7093+180\sqrt{97})}\bigr),\qquad L=\mathbb Q(\sqrt{97}).
\]
Both embeddings of the radicand in \(L\) are positive, so \(K\) is totally real of unit rank three. Its absolute discriminant is
\[
 97^2 73^2\cdot193\cdot244393=2365022410023289 .
\]
Indeed \(N_{L/\mathbb Q}(7093+180\sqrt{97})=193\cdot244393\), a product of distinct primes. In \(K/L\) the odd ramified primes are both primes over 73 and the primes dividing \(7093+180\sqrt{97}\); each has odd radicand valuation. At 2, \(97\equiv1\bmod8\) splits the base, and the radicand is \(1\bmod8\) at both local embeddings, so the relative discriminant is odd. The discriminant formula follows by taking its norm. The standard quartic Minkowski bound is \(4559202\) after rounding down.

Besides the splitting-field data, the bad-prime support contains the primes from the linear/quartic resultant. In lowest terms the numerator of \(H(-P/Q)\) is
\[
 3^5\cdot11\cdot661834286881\cdot423590335374787252513 .
\]
A sufficient finite set for full descent consists of the primes dividing these factors, \(2\cdot3\cdot5\cdot7\cdot73\cdot79\cdot97\cdot193\cdot449\cdot244393\), and the real place. The local squareclass calculation must intersect the explicit Kummer images with \(K(S,2)\). The latter needs units modulo squares in the localization and its ideal-class 2-torsion, or an independently certified superset giving the same final kernel. The two large primes are certified by recursive factorizations of their predecessors in the verifier. Neither that group computation nor the local intersection has been certified here. [Schaefer, *Computing a Selmer group of a Jacobian using functions on the curve*](https://arxiv.org/pdf/1507.08325)

There is also a rational Richelot kernel, given by the branch pairs \(\{-P/Q,\infty\}\) and the two pairs with \(h^2=(7093\pm180\sqrt{97})/73\). Thus a move to the quartic field is specific to full 2-descent. Isogeny descent through this kernel would require certified local and global images for both isogenies. The Frobenius calculations determine the torsion and endomorphisms, and leave the rational Mordell–Weil rank open.
