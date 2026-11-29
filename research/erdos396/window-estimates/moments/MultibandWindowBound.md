# An upper density bound for long descending windows

Let $D_L$ be the **upper natural density** of $n\ge L$ for which $n(n-1)\cdots(n-L+1)\mid C_n$, where $C_n=\binom{2n}{n}$. The same estimates hold for upper relative density on any fixed arithmetic progression and for the weaker requirement that every prime $p>B$ dividing any term has at least one carry when doubling that term, with $B$ fixed while $n\to\infty$. Write $c=\log2$ and $y=\log L$. Then as $L\to\infty$,
$$
 \log D_L\le-\frac{y^2}{8c}+\frac{3y\log y}{8c}+O(y).
$$
Interpret $\log0=-\infty$. In the registered cofinal-density statement $\exists B\ \forall L\ \exists C\ldots$, this implies $\log C\ge y^2/(8c)-3y\log y/(8c)-O(y)$. Its quantifiers permit such growth.

## Integer events and finite moments

Choose fixed positive integers $h$. In the prime band $X^{1/(h+1)}<p<X^{1/h}$, count ordered site-prime incidences with $p\mid t=n-i$ and $p\nmid C_t$, $0\le i<L$, first trimming both endpoints by fixed positive exponent widths. When $X$ grows these primes exceed $B,2L$. For a successful descending endpoint such an incidence cannot occur: if $p\mid t$, the exact ratio
$$
 C_{t+i}/C_t=2^i\prod_{j=1}^i (2t+2j-1)/(t+j)
$$
is a $p$-adic unit, since $p>2L$. Hence $p\mid n^{\underline L}$ forces $p\mid C_t$. A zero-carry incidence also directly violates the weaker test: writing $t=pa$, it says $v_p(C_a)=0$, or $2(a\bmod p^d)<p^d$ for every $d\ge1$. The last equivalence follows by Legendre's formula at each level.

For any fixed finite collection of bands, the arithmetic joint falling-factorial moments of their counts $Z_h$ agree, after $X\to\infty$ and then removing endpoint trimming, with independent Poisson variables of means
$$
 \lambda_h=L\,2^{1-h}\log(1+1/h)
$$
at every multiindex $\beta$ with $\sum_h\beta_h/h\le1$. The strict margin for the fixed-width CRT lemma holds before the trimming limit even if equality occurs. Only boundedly many prime divisors at any of these fixed positive exponents can divide one site, so the finite polynomial moments pass to that limit. For a fixed progression modulo $q$, large assigned primes are all coprime to $q$. The zero-frequency progressions have length $X/(q\prod p_i)+O(1)$, and the affine Fourier increment has the extra constant factor $q$. In the derivative proof neither the power saving nor the strict exponent budget changes. Normalization by the size of the progression restores the same moments. This convergence holds for each fixed $q$, which may be chosen after fixing $L$. [Affine torus and moment proof](WindowMoments.md)

## A polynomial which is one at zero

For $Y\sim{\rm Pois}(\lambda)$, define $C_j(x)$ by the Taylor coefficients $e^{-\lambda t}(1+t)^x=\sum_j C_j(x)t^j/j!$. The expectation of the product of two such generating functions with parameters $t,s$ is $e^{\lambda ts}$. Thus $E C_i(Y)C_j(Y)=1_{i=j}j!\lambda^j$, and $C_j(0)=(-\lambda)^j$. For independent Poisson variables, the products of their normalized polynomials form an orthonormal family indexed by multiindices $\alpha$; their squared values at zero are $\prod_h\lambda_h^{\alpha_h}/\alpha_h!$.

Choose any finite collection of $\alpha$ with $\sum_h\alpha_h/h\le1/2$. For every pair of these indices, the product involves only moments with weighted degree $\le1$; ordinary and falling powers are interconvertible without increasing any exponent. The limiting arithmetic inner products therefore equal their independent-Poisson values. Dividing the reproducing kernel at zero by its value there gives a polynomial which equals one at zero and whose limiting squared norm is $1/K$, where $K$ is the sum of these squared values. Since the arithmetic zero indicator is bounded above by this polynomial's square, the desired upper density is bounded by $1/K$. One can use the limiting polynomial coefficients on the initially trimmed bands; their moments depend continuously on the harmonic masses and then converge to the stated inner products. Taking increasing finite collections gives
$$
 D_L\le1/K_L,\qquad
 K_L=\sum_{\sum\alpha_h/h\le1/2}\prod_h\frac{\lambda_h^{\alpha_h}}{\alpha_h!}.
$$
The nonnegative infinite sum is finite since it is at most $\exp(\sum_h\lambda_h)$. A single band $h=2m$ gives $\sum_{j\le m}\lambda_{2m}^j/j!$, proving the proposed one-band result.

## Asymptotic size of the whole kernel

Take $H$ to be a nearest integer to $y/(2c)$, $w=\lfloor\sqrt H\rfloor$, and $k=\lfloor H/4\rfloor-1$. For large $L$ select $k$ pairs of bands $H-j,H+j$, allowing repetitions, $1\le j\le w$. Their total reciprocal-degree cost is at most
$$
 k\frac{2H}{H^2-w^2}\le\frac{2k}{H-1}\le\tfrac12 .
$$
For every such $j$, $\lambda_{H-j}\lambda_{H+j}\gg (L\,2^{-H}/H)^2$ by $\log(1+1/h)\ge1/(h+1)$. Grouping by the multiplicities $a_1+\dots+a_w=k$ gives
$$
 K_L\ge \left(c_0 L\,2^{-H}/H\right)^{2k}
 \frac{w^{2k}}{(k!)^2\binom{k+w-1}{w-1}}
$$
with an absolute constant $c_0>0$. The last factor follows by Cauchy–Schwarz from $\sum_{|a|=k}1/\prod a_j!=w^k/k!$. Its binomial denominator has log $O(\sqrt H\log H)$. Since $2k=H/2+O(1)$, taking logs gives
$$
 \log K_L\ge \tfrac H2\big(y-cH-\tfrac32\log H\big)-O(y)
 =\frac{y^2}{8c}-\frac{3y\log y}{8c}-O(y).
$$

## Consequences for the factorial progression in R5.H3

Fix $L=k+1$, $B>k$, $M=(B!)^{L^2}$. If certificates as in the exact R5.H3 exist for arbitrarily large $T$ at those **fixed** $L,B$, its proved digit-sieve step leaves a subset of more than $L\lfloor T/B\rfloor$ parameters with every required prime above $B$ having a carry. This applies for any certificate cutoffs and digit counts, which may vary with $T$. The fixed progression $M(t+1)-1$ thus has upper relative density at least $L/B$ for the simple-carry window. The polynomial upper bound forces
$$
 B\ \ge\ L K_L.
$$
The registered statement asks for one finite $T$. It has no cofinal condition from which this conclusion could be inferred. [Hankyone, actual R5 source and digit-sieve implication](https://github.com/lefttosolve2/open-math-agents/pull/54530/files)

One temptation is to obtain this aligned family by padding an unaligned successful run to width $W\ge M+L$. In upper density, the aligned parameters actually contained in any such certified width-$W$ descending run occupy at most $MWD_W$ of the progression: there are only $W$ possible offsets to the source endpoint, translation preserves upper density, and restricting to one class costs at most $M$ in relative density. Since the quadratic upper bound in $\log W$ dominates $\log M+\log W+\log B$ uniformly for $W\ge M$ and $B\to\infty$ at fixed $L$, this supply is $o(L/B)$. The elementary padding route cannot meet the cofinal counting requirement. It leaves directly aligned constructions and exceptional finite scales available.

## Matching upper bound for the polynomial kernel

The expansion for $\log K_L$ is sharp up to $O(y)$ for this family of moment polynomials. For $\sigma=(y-\tfrac32\log y)^2/(4c)$, the exponential tilt of the same index constraint gives
$$
 K_L\le\exp\left(\sigma/2+\sum_{h\ge1}\lambda_h e^{-\sigma/h}\right).
$$
Set $H_*=\sqrt{\sigma/c}$. The identity
$$
 ch+\sigma/h-2\sqrt{c\sigma}=c(h-H_*)^2/h
$$
implies $\sum_{h\ge1}e^{-c(h-H_*)^2/h}/h\ll H_*^{-1/2}$. For $H_*/2\le h\le2H_*$ this is the usual Gaussian sum with width $O(\sqrt{H_*})$; below that range one has $O(e^{-cH_*/2}\log(2H_*))$, and above it a convergent tail in $e^{-ch/4}$. Using $\lambda_h\le 2Le^{-ch}/h$, the tilted mean is $O(Le^{-2\sqrt{c\sigma}}/\sqrt y)=O(y)$. Expanding $\sigma/2$ proves the matching upper bound for $\log K_L$. The sharpness concerns the kernel, rather than $D_L$. Each $X$-limit is taken at fixed $L$, including the finitely many selected bands and degrees.
