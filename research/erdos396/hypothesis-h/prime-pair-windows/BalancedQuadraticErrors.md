# Uniform discrepancy in the quadratic cofactor strip

Let $R\in[x^{.999},x^{1.001}]$, $Q=x^u\le x$, $p\le2x^{.001}$, $1\le d,e\le x^{.001}$, and $h=2pd$. Let $a,b$ range over primitive integer pairs with $b>0$, $b\asymp\sqrt R$, $|a|\ll\sqrt R$, and $R<N(a,b)=a^2-ab+b^2\le2R$. The implied constants are absolute. Impose additionally $e\mid N(a,b)$, $\gcd(N(a,b),h)=1$, and any fixed finite collection of sector/annulus cuts that give a bounded number of intervals in $a$ for each $b$. For $\lambda=1$ or $-1$ and a fixed bounded interval $J$ of positive length write $r=N(a,b)$. Then
$$
 \sum_{a,b}\#\{v\in (Q/d)J:\; hb v\equiv\lambda a-b\pmod r\}
 =\frac{|J|Q}{d}\sum_{a,b}\frac1r+O(x^{.98}).
$$
The main term retains the actual rectangle width. The error is uniform in all the displayed moduli. The result requires only Weil's Kloosterman bound for complete classical sums and completion of an interval. For the unbalanced family, $G\ge10^4$ and sufficiently large $x$ put every intersected balanced dyad into the displayed $R$ range.

**Proof.** Primitivity gives $\gcd(b,r)=1$. Let $\gamma=(\lambda a-b)\overline{hb}\bmod r$. For either endpoint $V$ of the interval, the sawtooth expansion for the number of integers in a residue class requires the exponential sum with phase $k(\gamma-V)/r$. The sawtooth upper and lower approximants of degree $K=\lfloor x^{1/32}\rfloor$ give discrepancy at most
$$
 O\left(R/K+\sum_{1\le k\le K}\frac1k\left|\sum_{a,b}e(k(\gamma-V)/r)\right|\right)
$$
for each endpoint, where $e(t)=\exp(2\pi i t)$. This follows also by applying the circle discrepancy inequality to the points $(\gamma-V)/r$ and integrating an interval indicator to obtain a sawtooth. The bound covers an endpoint equal to an integer by the same one-sided approximation.

Reciprocity for the coprime integers $r,hb$ transforms the phase $k\gamma/r$ into
$$
 -\frac{k(\lambda a-b)\overline r}{hb}
 +\frac{k(\lambda a-b)}{hbr}\pmod1.
$$
Write $b=b'b_1$, where $b_1$ contains all prime-power factors of $b$ supported on $he$. For $b_1>x^{1/16}$, the total number of admitted pairs is at most $R x^{-1/32+o(1)}$. Indeed sum $O(\sqrt R/v)$ multiples of $v\le C\sqrt R$ over $v>x^{1/16}$ supported on $he$, and allow every $a=O(\sqrt R)$. The resulting sum of $1/v$ is at most $x^{-1/32}\prod_{\ell\mid he}(1-1/\sqrt\ell)^{-1}=x^{-1/32+o(1)}$, uniformly. The last estimate follows, for example, by ordering the $O(\log x)$ distinct prime factors and using $\sum_{n\le C\log x}n^{-1/2}=O(\sqrt{\log x})$.

At a remaining $b$, partition among classes of $a\bmod L$, $L=\operatorname{lcm}(e,h b_1)\le ehx^{1/16}$. The restrictions $e\mid r$, $\gcd(r,h)=1$ and $\gcd(a,b_1)=1$ are constant on each class. Since $b'$ is coprime to $L,hb_1$, split the additive character modulo $h b$ by CRT. Its component modulo $hb_1$ is constant on the class. The component modulo $b'$ equals
$$
   e_{b'}\big(-k\lambda\overline{h b_1}\,\overline a\big),
$$
because $r=a^2\bmod b'$ and the remaining primitivity condition is $\gcd(a,b')=1$. Along $a=a_0+Ln$ the interval has length $O(\sqrt R/L)$, spanning only $O(1)$ complete periods modulo $b'$, as $b'\asymp\sqrt R/b_1$ and $L\ge b_1$. Completing each partial period by discrete Fourier expansion gives a bound $O(\tau(b')\sqrt{b'\gcd(k,b')}\log(2b'))$ for the sum over any subinterval. Indeed the nonzero Fourier coefficients lead to complete classical Kloosterman sums after the invertible change from $n$ to $a$, and the Weil estimate bounds every coefficient by $\tau(b')\sqrt{b'\gcd(k,b')}$. The trivial zero-frequency Ramanujan sum obeys the same bound. Thus the whole incomplete sum costs $O(x^{o(1)}R^{1/4}\sqrt{k})$ per class.

Partial summation restores the real weight from $-kV/r+k(\lambda a-b)/(hbr)$. Its total variation on an $a$-interval costs $O(1+kQ/(dR)+k/(hR))$: $r\asymp R$, $dr/da=O(\sqrt R)$, $|a|,b\asymp O(\sqrt R)$ and $b\gg\sqrt R$. Alternatively the reciprocity correction contributes an additive Fourier error $O(k/h)$ after summing all pairs. Summing over $O(\sqrt R)$ choices of $b$ and at most $L$ classes gives
$$
 \left|\sum_{a,b}e(k(\gamma-V)/r)\right|\ll
 Rx^{-1/32+o(1)}+R^{3/4}ehx^{1/16+o(1)}\sqrt{k}(1+kQ/(dR)+k/(hR)).
$$
The discrepancy is consequently $O(x^{.98})$. Indeed the first two costs in its bound are $O(x^{1.001-1/32+o(1)})$, and the last is $O(x^{(3/4)1.001+.003+1/16+(3/2)/32+.001+o(1)})$. These estimates allow the summation over the small prime-sieve weights after fixing a rectangle prime $p$.

**Application.** Eisenstein factorization represents every prime $r>3$ in either quadratic row with an ideal generator $a+b\omega$, $\omega^2+\omega+1=0$. A unit multiple can be chosen in sectors having $b\asymp\sqrt R$, and the root for $z$ satisfies $bz=\lambda a\pmod r$. A bounded overcount by such primitive pairs suffices when the targets are all possible bad incidences. For $d\mid q$, write $q=dv$, recovering the congruence above. To upper-sieve $qr$ simultaneously, allocate each squarefree divisor $D$ with primes outside $6p$ as $D=de$, $d\mid q,e\mid r$. The allocation is unique since $\ell>3$ cannot divide both: $q=0\bmod\ell$ implies $H(z)=H(1)=1$ or 3 modulo $\ell$. Any occurrence with $d\mid q$ has $\gcd(r,2pd)=1$ once $r$ shares no prime with $6p$. In applying the sieve to composite norm values one can restrict $\gcd(r,6p)=1$ from the start. The extra 3 restriction is fixed on the same argument's congruence classes after replacing $e$ by $3e$ in the coprime-support partition and period; it leaves the discrepancies unchanged.

At $\ell>3$ among primitive norm lattice pairs the probability of $\ell\mid r$ equals $t_\ell=2/(\ell+1)$ for $\ell=1\bmod3$, and zero for $\ell=2\bmod3$. The split case consists of two lines meeting at the omitted origin. The combined density of $\ell\mid qr$ is $t_\ell+(1-t_\ell)/\ell$.

Here are uniform lattice details. For disjoint squarefree $d,e$ avoiding $6p$, set $S_0=6pde\le x^{.004}$. Put $I_\Omega=\int_\Omega r^{-1}\,da\,db\ll1$. Fold primitivity at the primes dividing $S_0$ into a set of allowed residue pairs, along with $e\mid r$ and $\gcd(r,6pd)=1$. Möbius inversion detects primitivity elsewhere using $(k,S_0)=1$, $k\le C\sqrt R$. For each allowed pair modulo $S_0$, imposing $k\mid a,b$ gives one translated lattice of step $kS_0$. In $\Omega$ the sum of $1/r$ on it is
$$
 I_\Omega/(kS_0)^2+O(1/(kS_0\sqrt R)+1/R).
$$
To see this count grid squares meeting the boundary of each nested region $\Omega\cap\{r\le v\}$, made from a bounded number of arcs of total length $O(\sqrt R)$, and use partial summation on $R\le v\le2R$. Sum over at most $S_0^2$ residue pairs and all $k$. The aggregate error is $O((S_0\log R+S_0^2)/\sqrt R)$, including the $O(R^{-1/2})$ tail for extending the main coefficient's absolutely convergent Möbius series. The weighted main sum becomes
$$
 I_\Omega\zeta(2)^{-1}\prod_{\ell\mid6p}(1-t_\ell)
 \prod_{\ell\mid e}t_\ell\prod_{\ell\mid d}(1-t_\ell),
$$
where the harmless factors at $2,3$ use their actual primitive-pair densities. The discrepancy lemma multiplies this by $|J|Q/d$. Hence on summing the allocations $de=D$ the local multiplier at $\ell\mid D$ is exactly $g_\ell=t_\ell+(1-t_\ell)/\ell$. It equals $3/\ell+O(1/\ell^2)$ on the split classes and $1/\ell$ otherwise.

Upper-sieve the product $qr$ with squares of ordinary Selberg weights supported on $d_1,d_2\le x^{1/2000}$, so $D=[d_1,d_2]\le x^{.001}$. Sieve only $\ell\nmid6p$. Both primes exceed the sieve level because $q\asymp x^u$ and $r\asymp x^{1+O(1/G)}$. The dimension-two Euler estimate and elementary truncated product proof in `SwitchedQuadratics.md` give the upper main contribution $O(|J|Q/(\log x)^2)$ per dyad. The factor omitting the single sieve prime $p$ is bounded uniformly. Summing over all weight pairs, their divisor allocations and dyads loses at most $x^{.001+o(1)}$; the discrepancy error $O(x^{.98})$ and lattice error $O(Qx^{-.48})$ are negligible compared with $Q/\log x$ for each fixed $G$ and rectangle. There are $O(1+G^{-1}\log x)$ dyads in the balanced strip. Dividing by the actual number $\sim |J|Q/(u\log x)$ of long primes gives upper limiting relative loss $O(1/G)$, uniformly in the choice of the short prime $p$. Sum over all rectangle short primes. This cost counts all candidate quadratic incidences in the strip, including repeated valuations. The constants in the limiting main estimate are absolute and independent of the narrow rectangle widths.

Combining this estimate with `SwitchedQuadratics.md` and `OuterRange.md`, both full quadratic rows and both signed linear rows pay at both window endpoints on a positive proportion of the same rectangle as the smooth middle site for all sufficiently large fixed $G=165^t$. The argument does not pay all the remaining nonlinear rows. The next possible orders are 5 and 10. For any fixed full frozen pencil, the independent bound for all primes through the parameter scale in `ParameterDigits.md` is a positive lower limiting proportion with its displayed error; it makes no density-one claim.
