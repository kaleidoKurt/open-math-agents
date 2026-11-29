# A rigorous enclosure for the Ford–Konyagin density

Ford–Konyagin Theorem 1 gives `c₁=F(1)` for the following product over the uniform stick-breaking parts `Y_i`. Put `f(0)=1`, `f(t)=1−2^(1−floor(1/t))` for `0<t≤1`, and `F(x)=E[∏ᵢ f(xYᵢ)]`. All factors lie in `[0,1]`, so finite products decrease to a well-defined limit. Both `f` and `F` are nonincreasing. [Primary paper](https://arxiv.org/pdf/1909.03903)

Condition on the first break, a uniform random variable `U`. The remaining parts are an independent copy of the stick-breaking sequence scaled by `1−U`. Hence `xF(x)=∫₀ˣ f(t)F(x−t)dt` for `x>0`, and `F(0)=1`.

For `0<t≤1/M` let `k=floor(1/t)≥M`. Since `1/t<k+1`, `(1−f(t))/t ≤ (k+1)2^(1−k) ≤ (M+1)2^(1−M)`. The total mass of the broken parts is at most one. The inequality `∏ᵢ(1−dᵢ)≥1−Σᵢdᵢ`, first for finite products and then by a limit, gives `F(1/M)≥1−(M+1)2^(1−M)/M`.

Write `F_j=F(j/M)` and `f_i=f(i/M)`. On the `i`th grid cell both monotonicities imply

```
f_i F_{j+1−i} ≤ f(t)F(j/M−t) ≤ f_{i−1} F_{j−i}.
```

Integrating the lower side and isolating the term at `i=1` gives `(j−f₁)F_j≥Σ_{i=2}^j f_i F_{j+1−i}`. Replacing all the `f` values by lower bounds preserves the inequality (including `f₁`, for which this increases the left side). The upper side gives `jF_j≤Σ_{i=1}^j f_{i−1}F_{j−i}`. The resulting triangular bounds need no smoothness estimates. At dyadic scale `S`, round lower coefficients and each division down and upper coefficients and each division up. Induction on `j` proves every reported interval.

`python3 -I -S fk_density_bound.py 256 2048` uses only Python integers and the standard library. The small check `bound(180,12)` has lower endpoint `457/4096 > 1/9`, as `4113>4096`. An independent exact-fraction recurrence at `M=180` gave lower bound `0.1118895363` after rounding down to ten decimal places, in 3.7 seconds.

`clang++ -std=c++17 -O2 fk_density_fast.cpp -o fk_density_fast` builds the grouped version. It adds the same terms using prefix sums on runs of equal coefficients. It matched the Python endpoints bit for bit at 256 and 2048. For `./fk_density_fast 4194304`, the resulting rigorous interval is

```
490688348 / 4294967296 ≤ c₁ ≤ 490690519 / 4294967296.
```

Its width is `2171/4294967296 < 5.06×10⁻⁷`. This certifies `0.11424` when truncated to five decimal places. The calculation took 0.35 seconds on this Mac with about 64 MiB for its two prefix arrays. The C++ size guards imply prefix sums fit in 58 unsigned bits and their weighted sums in 90 unsigned bits. Exact outputs use 64- and 128-bit unsigned integers.

For $k$ distinct fixed powers of two, the simultaneous success density is the $k$-th moment of the conditional one-site probability. [Proof from the Fourier bounds and a limitation for adjacent integers](dyadic_marks.md). The same recurrence uses $f^k$ in place of $f$ and multiplies the one-cell initial error estimate by $k$. The optional second C++ argument selects $k$ between 1 and 64. Python evaluates each rational coefficient power directly. C++ iterates directed multiplication. Both gave identical bounds at $M=256$ for $k=1,2,3$.

At $M=4194304$ the numerators over the common denominator $4294967296$ are $[199384386,199385714]$ for $k=2$ and $[88349880,88350675]$ for $k=3$. In particular, the arithmetic set of $n$ for which exactly one of $n,2n$ divides its own central binomial coefficient has natural density between $0.13564835$ and $0.13565000$. This proves failure of multiplicative stability for the full set of successful indices.
