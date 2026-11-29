# Pairing and removal of the 193 discriminant

Let \(w^2=-6\), \(K=\mathbb Q(w)\), and take the ordered roots \((36,-37,78-12w)\) of the elliptic cubic. Use the two full-descent classes \(A=(2,1,2)\), \(B=(-2,-2,1)\). Their Cassels pairing is \(-1\).

## Tangents and local products

On the 2-cover of \(A\) put \(d=21-6w\), \(e=115-12w\), \(c=1+3w\). The three conics, in the order omitting \(z_1,z_2,z_3\), are
\[
 z_2^2-2z_3^2=e t^2,\quad z_1^2-z_3^2=d t^2,\quad z_2^2-2z_1^2=73t^2.
\]
Use the tangent \(L_1=3z_2-2c z_3-e t\) at \((z_2,z_3,t)=(3,c,1)\), valid since \(9-2c^2=e\). On the second conic the rational point at infinity \((z_1,z_3,t)=(1,1,0)\) gives \(L_2=z_1-z_3\). The third conic has point \((z_2,z_1,t)=(9,2,1)\); its Hilbert parameter is 1. The local product is therefore \((L_1L_2,-2)_v\). The common denominator in the tangent functions occurs squared. Changing either tangent normalization by a scalar in \(K^\times\) has product 1 globally by reciprocity. Values can be evaluated away from the zero divisors, perturbing the local point if needed. [Fisher, Schaefer and Stoll, §3 and Theorem 5.1](https://www.dpmms.cam.ac.uk/~taf1000/papers/casselspairing.pdf)

At an odd place outside 3,73,193 both \(d,e\) are units since their norms are 657 and 14089. Scale a local point to primitive integral coordinates. With \(U=3z_2-2c z_3\), \(V=c z_2-3z_3\), the identities
\[
 (U-e t)(U+e t)=2V^2,\qquad (z_1-z_3)(z_1+z_3)=d t^2
\]
show that both tangent valuations are even. For the first, if both factors vanished modulo the place then \(t=U=V=0\) in the residue field. The determinant of the matrix sending \((z_2,z_3)\) to \((U,V)\) is \(-e\), giving \(z_2=z_3=0\) and then \(z_1=0\). For the second, simultaneous vanishing gives \(z_1=z_3=t=0\) and likewise \(z_2=0\). Both contradict primitivity. Thus the odd-place symbol is 1. At 3,73,193 the element \(-2\) is a square already in \(\mathbb Q_p\); the infinite place is complex.

There is one dyadic place, with uniformizer \(w\) and \(v(2)=2\). Put \(t=1,z_1=0\). Solve \(z_2^2=73\) near 29 and \(z_3^2=-21+6w\) near \(15+13w\). The two squared errors are \(768\) and \(-768+384w\), of valuations 16 and 15, and both derivatives have valuation 2. Hensel's lemma gives both specified congruences modulo 32. Consequently
\[
 L_1\equiv26+24w,\quad L_2\equiv17+19w,\quad L_1L_2\equiv10+6w\pmod{32}.
\]
Its norm is 28 modulo 32. Norm compatibility of the Hilbert symbol for a second argument from \(\mathbb Q_2\) reduces the computation to \((N(L_1L_2),-2)_2\). The norm has 2-adic valuation 2 and its odd part is 7 modulo 8, giving \(-1\). This is the sole nontrivial contribution.

## The descent inputs and rank

I replayed the [full 2-descent](full_descent.py) for these exact roots. It gave successive upper counts 128,64,64,32,16,16,16 at the dyadic place, 3, inert 37, the two places above 73 and the two above 193. Both displayed classes occur in the final list. Its calculation uses all local images at these places: the sample of attained Kummer classes reaches the group order 16 at 2 and 4 at the odd places. The squareclass computations at the dyadic place use squares of units modulo 8, sufficient since any 1 modulo 8 is a square by Hensel. At good odd places only unramified classes occur and the unramified subgroup is precisely the local Kummer image, both of order four. Hence the displayed two classes are Selmer classes.

The upper enumeration is supported by the ordinary class group of \(K\), of order two. The imaginary quadratic Minkowski bound is \((2/\pi)\sqrt{24}<3.12\). The only nonprincipal small ideals are the ramified primes over 2 and 3, both in the same order-two class because their product is \((w)\). Nonprincipality follows from the norm \(a^2+6b^2\). Outside primes dividing the root differences, the Kummer coordinates have even valuations. The possible supporting odd principal primes away from 3 are the associates of \(7\pm2w,13\pm2w\), of norms 73 and 193 respectively. The class group and units supply the additional generators \(2,w,-1\); allowing the inert prime 37 in a superset is harmless. For each individual coordinate the code further permits just primes dividing the product of its two root differences. The good-reduction counts below exclude rational 4-torsion, so the displayed cubic 2-torsion maps injectively into the Selmer radical and gives dimension at least two. A nonzero alternating pairing on the at-most-four-dimensional group has radical dimension at most two. Hence the Mordell–Weil rank is zero. At the primes \((5,w-2),(7,w-6)\), good reduction has order four in both cases. Prime-to-residue-characteristic torsion injects at each, so \(E(K)=E[2]\). No assumption on finiteness of the full Tate–Shafarevich group is needed.

## Passage to the untwisted curve

For a hypothetical simultaneous split one has a rational \(X>36\) for which \(X,X-36,X+37,(X-78)^2+864\) are squares. Set \(g=X-78+12w\). Its norm is the fourth square. Above 2 and 3 (ramified, residue degree one) the even rational norm valuations give even valuations of \(g\). Away from these primes, at a pole of \(X\) its even valuation dominates. At an integral place, the two conjugate factors differ by \(24w\), a unit. Their product is a square, giving even valuations there as well. A principal ideal with even valuations has generator squareclass among \(1,-1,2,-2\) by the class group calculation. If \(X\) is integral at 5, testing its possible square residues \(0,1,4\) gives no common square residues for \(X-36,X+37\). Thus it has a pole and \(g/X\) is a square at both split places over 5, excluding \(2,-2\). At the prime over 3, if \(v_3(X)\le0\), then \(g/X\equiv1\pmod w\). Otherwise \(v_3(X)\ge2\), and \(g/w^2=(X/3-26+4w)/(-2)\equiv1\pmod w\). This excludes \(-1\), so \(g\) is a square in \(K\). We obtain a \(K\)-point of the untwisted cubic with rational \(X>36\), contradicting its computed torsion coordinates. The obstruction excludes even a rational square \(B^2-193\) for common outside splittings.


## Pinned Lean boundary

[Discriminant193.lean](Discriminant193.lean) proves absence of the third constant-term square. [Irreducible193.lean](Irreducible193.lean) proves literal irreducibility over the rational polynomial ring and independently guards the fully unfolded type. The squareclass deduction and the Mordell–Weil point classification appear as explicit hypotheses, implemented using rational coefficients in the basis 1, w. The conventional argument above supplies them. The pinned kernel checks the other steps and reports only propext, Classical.choice, and Quot.sound. Compiling the module prints the axiom audit.
