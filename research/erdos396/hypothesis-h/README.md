# Schinzel’s Hypothesis H implies the consecutive binomial divisibilities of Erdős

**@kaleidoKurt, November 29, 2026.** Write $C(n)=\binom{2n}{n}$. For any fixed length $L\ge1$, Hypothesis H implies that infinitely many positive integers $n$ satisfy both
$$
\left(\prod_{i=1}^L(n+i)\right)^2\mid C(n),\qquad
\prod_{i=1}^L(n+i)\mid C(n+L).
$$
The second divisibility gives the descending product in Erdős #396 at the endpoint $n+L$. The first gives $((n+L)!)^2\mid(2n)!$, exactly the infinitude in Erdős #727. The argument proves an implication from an open conjecture. It gives no unconditional all-width conclusion or numerical bound for the first witness. [Catalogue statement for #396](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/396.lean) · [Catalogue statement for #727](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/727.lean)

**Theorem.** Fix finite nonempty sets $I,J\subset\mathbb Z$, a positive integer $r$, and a residue $n_0\bmod q$ with $q\ge1$. Under Hypothesis H, infinitely many $n\equiv n_0\bmod q$ satisfy
$$
W(n)^r\mid C(n+j)\quad(j\in J),\qquad W(n)=\prod_{i\in I}(n+i).
$$
All arguments of $C$ and all factors of $W$ can be taken positive. If $j<\min I$, the same construction gives $W(n)^{r+1}\mid C(n+j)$ for those $j$. Thus the two introductory assertions already follow by taking $r=1$, $I=\{1,\ldots,L\}$ and $J=\{0,L\}$. The proof of that case uses only a sign choice in the step that prescribes residues.

Hypothesis H says that a finite family of positive-leading, nonconstant irreducible integer polynomials takes simultaneous prime values at infinitely many natural numbers if no prime divides their product at every natural number. The polynomial construction below uses the method of Balog and Wooley for making several consecutive integers factor into cyclotomic values of controlled degree. We add a common denominator and prescribe the residues of the normalized factors so that their large prime values give Kummer carries at every target. Erdős, Graham, Ruzsa and Straus discuss the factorial problem. Ulas gives the descending-window questions as Conjectures 3.5 and 3.6, and Schinzel’s appendix treats powers of a single affine divisor under H. [Schinzel and Sierpiński, *Sur certaines hypothèses concernant les nombres premiers*](https://doi.org/10.4064/aa-4-3-185-208) · [Balog and Wooley, Lemma 2.2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf#page=4) · [Erdős, Graham, Ruzsa and Straus](https://fanchung.ucsd.edu/ron/papers/75_03_prime_factors.pdf) · [Ulas with an appendix by Schinzel](https://doi.org/10.1142/S1793042112501497)

## 1. Factoring every site

For each $i\in I$ choose an odd squarefree $\gamma_i$ such that the $\gamma_i$ are pairwise coprime and $\varphi(\gamma_i)<\gamma_i/(r+1)$. Disjoint finite blocks of odd primes suffice since their reciprocal sum diverges. Put $D=\prod_i\gamma_i$ and $m_i=D/\gamma_i$. The factors of $f_i(Z)=Z^{\gamma_i}+1$ are $H(Z)=\Phi_{2h}(Z)$ for $h\mid\gamma_i$. Each is monic, has constant term 1 and has degree $d=\varphi(h)\le\varphi(\gamma_i)$. For each factor and each $k=2,\ldots,r+1$, divide in $\mathbb Z[Z]$,
$$
 f_i=Q_{i,H,k}H^k+R_{i,H,k},\qquad \deg R_{i,H,k}<kd.
$$
The quotient is monic of degree $\gamma_i-kd$. In particular $HQ_{i,H,k}$ has degree strictly less than $\gamma_i$.

Choose a distinct prime $\ell_{i,H,k}\equiv1\bmod 4D$ for each triple, avoiding $q$, and let $M$ be their product. Such primes can be chosen above any fixed bound required in §3. For example, take a prime divisor of a sufficiently large value of $\Phi_{4D}(x)$ with $x$ divisible by $4D$ and all primes below the bound. Its multiplicative order for $x$ is exactly $4D$, by simple cyclotomic reduction away from $4D$. Modulo its designated $\ell$, all $\gamma_i$ roots of $f_i$ are distinct. At one such root $z$, both $H(z)$ and $Q_{i,H,k}(z)$ are nonzero by the degree inequality. Raising to the $m_i$th power maps the $2D$th roots of unity onto the $2\gamma_i$th roots. Choose $\tau^{m_i}=z$ at this prime. Then $\tau^D=-1$. Make these choices simultaneously by CRT to obtain $\tau\bmod M$.

Choose private primes $\rho_i$ away from $2DMq$ and larger than every $|i-i'|$ for $i,i'\in I$. Choose a positive integer $c$ satisfying
$$
c\equiv1\pmod M,\quad c\equiv Mn_0\pmod q,\quad c+Mi\equiv\rho_i\pmod{\rho_i^2}.
$$
Make every $a_i=c+Mi$ positive. The prime $\rho_i$ divides exactly $a_i$ among these numbers and has valuation one. Choose positive $e_i$ equal to 1 modulo $\gamma_i$ and 0 modulo every other $\gamma_{i'}$. Define
$$
 A=\prod_i a_i^{e_i},\qquad
 B_i=\prod_{i'}a_{i'}^{(e_{i'}-\delta_{ii'})/\gamma_i},\qquad
 z_i(t)=B_it^{m_i},\qquad N(t)=(At^D+c)/M.
$$
All displayed exponents are nonnegative integers, $A=a_iB_i^{\gamma_i}$, and $A,B_i\equiv1\bmod M$. For $t\equiv\tau\bmod M$, $t\equiv0\bmod q$, the integer $N(t)\equiv n_0\bmod q$ has
$$
 M(N(t)+i)=a_i f_i(z_i(t))=a_i\prod_H F_{i,H}(t),\qquad F_{i,H}(t)=H(B_it^{m_i}).
$$

Every $F_{i,H}$ is irreducible over $\mathbb Q$. Take $\theta^{m_i}=\zeta/B_i$ for a primitive $2h$th root $\zeta$. The field $\mathbb Q(\theta)$ contains $K=\mathbb Q(\zeta)$. At a place of $K$ above $\rho_i$ the valuation of $\zeta/B_i$ equals $-(e_i-1)/\gamma_i$, since $\rho_i$ is unramified in $K$. This integer is coprime to $m_i$, as $e_i\equiv0\bmod m_i$ and $\gcd(\gamma_i,m_i)=1$. Taking norms to $K$ shows $m_i\mid[K(\theta):K]$. The reverse inequality follows from the binomial equation, so the total degree is $m_i\deg H$. This also covers $m_i=1$. Within a site the factors have disjoint roots by cyclotomic order. Across sites a common root would make both $At^D+a_i$ and $At^D+a_{i'}$ vanish. Their constant difference is nonzero.

## 2. Handling every fixed prime

We will restrict $t$ to a progression, then divide each $F$ by its fixed prime-power content on that progression. First take $S_0$ to be the primes dividing $2DAMq$. At $p\in S_0$, work in the initial $p$-adic parameter ball specified above, taking the whole of $\mathbb Z_p$ if there was no condition. Choose a nonzero integer $t_0$ there avoiding the finitely many zeros of $F$ and $N+i$. Refine the ball so that all their valuations are constant. Integrality of $N$ holds on the whole ball when $p\mid M$. At other primes $M$ is a unit.

The image of a sufficiently small ball about $t_0$ under $N$ contains a ball about $N(t_0)$. Indeed, $N'(t_0)\ne0$. After scaling $t-t_0=p^su$ and dividing $N(t)-N(t_0)$ by $p^sN'(t_0)$, the linear term is $u$ and all higher coefficients belong to $p\mathbb Z_p$ for sufficiently large $s$. Hensel’s lemma gives every value in $\mathbb Z_p$ for this rescaled polynomial. Choose an ordinary integer $b$ in the image ball with $b+j<0$ for all $j\in J$. The digits of each $b+j$ in base $p$ are eventually constantly $p-1$ in $\mathbb Z_p$. Fix a common block of more than $(r+1)v_p(W)$ such digits, and take a parameter subball about a preimage fixing the block. Every sufficiently large nonnegative integer value $N+j$ on that ball has a carry out of each of those positions when doubled. Thus its central binomial coefficient contains the full fixed-prime demand, including the extra power claimed for $j<\min I$. This uses Kummer’s identity
$$
 v_p C(s)=\#\{k\ge1:\ 2(s\bmod p^k)\ge p^k\}.
$$

Let $\beta_F$ be the product of $p^{v_p(F(t))}$ over $p\in S_0$ using these fixed valuations. At every prime designated for $F$, the value of $F$ is a unit. For a fixed $F=F_{i,H}$ put
$$
 A_k=a_i\beta_F^k Q_{i,H,k}(z_i(\tau))\pmod M.
$$
The $\ell_{i,H,k}$ coordinate of $A_k$ is nonzero.

## 3. Prescribing a residue at every carry level

For $r=1$, $A_2$ is nonzero modulo the odd number $M$. Its least positive residue or that of $-A_2$ is strictly between $M/2$ and $M$. Since $-1$ is a square modulo each $\ell\mid M$, choose a unit $u_F$ with $A_2u_F^2$ in that interval. The resulting distance from its endpoints is positive for this fixed family.

For general $r$, we can choose a unit $u_F\bmod M$ so every coordinate $\{A_k u_F^k/M\}$ lies in $(5/8,7/8)$. Here $\{x\}$ is the fractional part. To see the uniformity needed before $a_i,\beta_F$ have been chosen, consider a nonzero fixed integer Fourier vector $(b_k)$. The mean of $\exp(2\pi i\sum_k b_k A_ku^k/M)$ over units factors by CRT into means over $\mathbb F_\ell^\times$. For any $k$ with $b_k\ne0$, use its designated prime. For $\ell>|b_k|,r+1$, the resulting phase polynomial is nonconstant modulo $\ell$, since its $k$th coefficient is nonzero. The CRT denominator contributes a common unit to its coefficients.

A normalized complete additive-character sum for a nonconstant polynomial of degree $d<\ell$ is $o(1)$ uniformly in its coefficients for bounded $d$ and growing $\ell$. A linear phase has mean zero. For $d\ge2$, $d-1$ applications of differencing and Cauchy–Schwarz bound the $2^{d-1}$th power of the absolute mean by the mean of the absolute linear sums. Their slopes are $d!$ times the leading coefficient times the product of the $d-1$ differences. Unless a difference vanishes these linear sums average to zero, giving the upper bound $(d-1)/\ell$. Removing 0 from the averaging domain costs at most $2/(\ell-1)$. All other CRT factors have absolute value at most one. A nonnegative continuous function of positive integral supported inside the desired box has a uniform trigonometric approximation. Only finitely many Fourier vectors are required to make its average positive. This proves the asserted choice uniformly in the later coefficients and justifies the original lower bound on the primes.

For each $F$ we can realize the chosen unit by the prime divisors of a single explicit polynomial value. At **every** $\ell\mid M$, $F$ has a simple root. Indeed $B_i\equiv1\bmod\ell$, $2D\mid\ell-1$, and the roots of $H(t^{m_i})$ are distinct $2D$th roots there. Choose an integer $E$ supported away from $M$ and divisible by every prime outside $M$ in $S_0$, every such prime dividing a pairwise resultant, and all earlier auxiliary primes. Take $E=1$ if there are none. For each $\ell\mid M$ lift a simple root to a residue $T\bmod\ell^2$ with $F(T)\equiv M u_F\bmod\ell^2$. The first Taylor term has unit derivative modulo $\ell$, so there is exactly one such lift of the chosen root. Impose also $T\equiv0\bmod E$. By CRT take $T$ arbitrarily large and positive. Since $M$ is squarefree, we obtain the positive integer
$$
 b_F^*=F(T)/M\equiv u_F\pmod M.
$$
It is prime to $M$ and to $E$, the latter because $F(0)=1$. For each prime $p\mid b_F^*$ the parameter $T$ is a root of $F$ modulo $p$ and the other factors are units there by the resultant condition. On $t\equiv T\bmod p^{1+v_p(b_F^*)}$ the valuation of $F(t)$ is exactly $v_p(b_F^*)$. Apply the fixed-prime construction of §2 on this ball too. These sets of auxiliary primes are disjoint as $F$ varies. The final fixed cofactor is $b_F=\beta_F b_F^*$. This construction needs only CRT, a first-order Taylor congruence and integer factorization. The positive normalized cofactor, avoidance of any prescribed finite support, exact specialized valuations and exclusion of other polynomial roots have Lean proofs. [CRT construction](QuotientSupply.lean) · [Resultant and root checks](ExclusiveRoots.lean)

## 4. Applying H and counting the carries

Write the final progression as $t=t_*+Vx$, $V>0$, with prime factors precisely $S=S_0\cup\{p:p\mid\prod_F b_F^*\}$ and valuations large enough for $b_F\mid V$ for every $F$. Set
$$
 G_F(x)=F(t_*+Vx)/b_F.
$$
These are nonconstant integer polynomials because $b_F$ divides the constant value at $t_*$ and $V$ divides every coefficient of positive degree in the numerator. They remain irreducible over $\mathbb Q$ by the invertible affine substitution there. They have positive leading coefficients. At each $p\mid V$ all $G_F(x)$ are units by construction. At $p\nmid V$, choose $x$ with $t_*+Vx\equiv0\bmod p$. All $F(0)=1$, and each $b_F$ is a unit there. Thus the product has no fixed prime divisor. Each member is primitive and hence irreducible in $\mathbb Z[x]$.

Apply H once to this finite family. Along an unbounded sequence of $x$, each $p_F=G_F(x)$ is prime. These values tend to infinity and are pairwise distinct eventually, since the polynomials are nonproportional. From §1, the prime divisors of $W$ outside $S$ are precisely these moving primes, each of valuation one. For the prime belonging to site $i$, and for each $j\in J$ and each $k=2,\ldots,r+1$,
$$
 \frac{N+j}{p_F^k}
 =\frac{a_ib_F^k}{M}Q_{i,H,k}(z_i(t))
 +\frac{a_ib_F^k}{M}\frac{R_{i,H,k}(z_i(t))}{H(z_i(t))^k}
 +\frac{j-i}{p_F^k}.
$$
The fractional part of the first term is fixed on the progression and lies strictly between $1/2$ and 1 by §3. The remaining terms tend to zero by the remainder-degree inequality and $p_F\to\infty$. Thus $2((N+j)\bmod p_F^k)\ge p_F^k$ eventually at all $r$ distinct levels. If $j<\min I$, there is also a level-one carry since $N+j\equiv j-i\bmod p_F$ and $p_F>2|j-i|$ eventually. Kummer’s identity and the fixed-prime inequalities prove all the asserted divisibilities. The positive-leading polynomial $N(t)$ tends to infinity, yielding infinitely many distinct centers. $\square$

## What is checked, and what remains open

### The two inputs of the proposed reduction

For the aligned endpoint step of @weed1231, take $I=\{1,\ldots,L\}$, $n=N+L$, $r=1$ and choose the starting class so $n\equiv-1\bmod d$. The endpoint $E(x)=N(t_*+Vx)+L$ has integer coefficients after increasing the exponents of $V$ to ensure $M\mid V$. The $G_F$ have distinct positive values eventually, even without primality. On the final progression the descent product is exactly $K\prod_F G_F(x)$, where $K=(\prod_i a_i)(\prod_F b_F)/M^L$ is a positive integer. To see integrality, its denominator is supported on $M$, and at those primes the product of the $G_F$ is a unit while the integer descent product has nonnegative valuation. Every prime of $K$ belongs to $S$, so its entire valuation is covered at the endpoint. For every candidate value $u=G_F(x)>K$, the level-two inequality $2(E(x)\bmod u^2)\ge u^2$ holds for every sufficiently large $x$ by the quotient calculation, which is an inequality between ordinary integers whether or not $u$ is prime. These are exactly the arithmetic data required by the second formal hypothesis. The first formal hypothesis is the catalogue type of Schinzel’s conjecture. [Catalogue statement of H](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Schinzel.lean)

To replay, put a writable build directory first on your Lean module path and use Lean 4.33.1 with the compiled libraries of formal-conjectures revision 9097e2f90e66. The [replay script](replay.py) takes that checkout, the matching Lean binary and a private output directory as arguments. It compiles the exact catalogue inputs, the registered ancestor sources and all the new arithmetic theorems, checks the axioms and runs the Python prime certificates. The two earlier formal branches credit @weed1231, @GlobalARB, @mattdorman and their predecessors. WindowTransfers credits Pomerance, Plasma AI and @mijuny’s registered proof of the weighted recurrence.

The proof through the admissibility of the family and the numerical carry inequalities for its full factor values is unconditional. For each $L$, simultaneous primality for the one constructed family at arbitrarily large parameters suffices for both original conclusions. The proof gives no unconditional production of those parameters. In particular, knowing only that the factors have few prime divisors does not give the correct carries at each of those primes.

The Lean theorem [both_originals](Originals.lean) proves that the two exact formal hypotheses imply both complete catalogue statements, including infinitude in #727. Their arithmetic certificate has the conventional proof above. The accompanying Lean files also check the signed residue inequality with its endpoint cases, the monic polynomial division limit, and how distinct levels and repeated prime powers contribute to both window divisibilities. The cyclotomic construction and local choices are given in §§1–3. Run the arithmetic examples with Python's standard library. The prime certificates include a 68-digit prime furnishing the desired carry and a semiprime example in which one actual prime divisor has zero carries. [Machine-checked arithmetic](verify.py) · [Prime certificates](primes.json) · [Quotient-to-carry theorem](PolynomialCarry.lean) · [Window divisibilities](WindowBridge.lean)

