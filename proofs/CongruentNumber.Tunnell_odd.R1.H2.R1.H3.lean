import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H2_R1
import Mathlib

/- This proof combines Daniel Veljjanoski's Fermat descent at one,
@ysanatomic's twice-square and twice-prime-five arguments in the merged even
Tunnell reduction, and a new direct primitive-triangle descent for every prime
three modulo eight. The same point-to-triangle argument works for all four
families. -/
/-
Copyright (c) 2026 Daniel Veljjanoski. Released under the MIT license.
-/

/-!
# 1 is not a congruent number

A proof of `CongruentNumber.not_congruentNumber_1` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures): there is no right
triangle with rational sides and area $1$ (Fermat).

**Reduction.** Let $a^2 + b^2 = c^2$ and $ab = 2$ with rational $a, b, c$. Clearing denominators
gives integers $A, B, C$ and $D > 0$ with $A^2 + B^2 = C^2$ and $AB = 2D^2$, and then
$$C^4 - (2D)^4 = (A^2 + B^2)^2 - 4A^2B^2 = (A^2 - B^2)^2.$$
Here $C \neq 0$, since otherwise $A = B = 0$, contradicting $AB = 2D^2 > 0$. Also
$A^2 \neq B^2$: $a = b$ would give $a^2 = 2$, and $2$ is not a rational square, while $a = -b$
would give $-a^2 = 2$. So it is enough to prove Fermat's right triangle theorem in the form:
$x^4 - y^4 = z^2$ has no solution in nonzero integers.

**Descent.** Use strong induction on $|x|$. If $x$ and $y$ have a common factor $g > 1$, then
$g^2 \mid z$ and dividing gives a smaller solution. Otherwise $(z, y^2, x^2)$ is a primitive
Pythagorean triple, so $x^2 = m^2 + n^2$ with $m, n$ coprime of opposite parity, and one of two
cases holds.

* $z = 2mn$ and $y^2 = m^2 - n^2$. Then $m^4 - n^4 = (xy)^2$, with $m, n \neq 0$ because
  $z \neq 0$, is a solution with $|m| < |x|$.
* $z = m^2 - n^2$ and $y^2 = 2mn$. Say $m$ is even. Then $(m/2) \cdot n$ is a square with coprime
  factors, so $m/2 = \pm u^2$ and $n = \pm v^2$, and $(2u^2, v^2, x)$ is again a primitive
  Pythagorean triple, with $v$ odd. Since $v^2$ is odd, $v^2 = 2MN$ is impossible, so $u^2 = MN$
  and $v^2 = M^2 - N^2$ with $M, N$ coprime. Then $M = \pm R^2$ and $N = \pm S^2$, and
  $R^4 - S^4 = v^2$ is a solution with $|R| < |x|$.

Mathlib has the analogous statement for $a^4 + b^4 = c^2$ (`not_fermat_42`), proved by a similar
descent.
-/

namespace CongruentNumberOneProof

/-- Descent step. From `y ≠ 0`, `x ^ 2 = m ^ 2 + n ^ 2` and `y ^ 2 = 2 * m * n` with `m` even,
`n` odd and `m`, `n` coprime, we get a solution of `R ^ 4 - S ^ 4 = v ^ 2` in nonzero integers
with `R ^ 2 < x ^ 2`. -/
theorem descent_step {x y m n : ℤ} (hy : y ≠ 0)
    (h1 : x ^ 2 = m ^ 2 + n ^ 2) (h2 : y ^ 2 = 2 * m * n) (hg : Int.gcd m n = 1)
    (hm : m % 2 = 0) (hn : n % 2 = 1) :
    ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧ R ^ 2 < x ^ 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
  have hye : Even y := (Int.even_pow' two_ne_zero).mp ⟨2 * m' * n, by rw [h2]; ring⟩
  obtain ⟨y', rfl⟩ := hye
  have hy' : y' ≠ 0 := by
    rintro rfl
    exact hy (by simp)
  -- `m' * n` is a square and `m'`, `n` are coprime, so both are squares up to sign
  have h3 : m' * n = y' ^ 2 := by
    have : 4 * (m' * n) = 4 * y' ^ 2 := by linear_combination (-1 : ℤ) * h2
    linarith
  have hc : IsCoprime m' n := (Int.isCoprime_iff_gcd_eq_one.mpr hg).of_mul_left_right
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc) h3
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hc.symm)
    (by rw [mul_comm]; exact h3)
  have hm2 : m' ^ 2 = u ^ 4 := by rcases hu with h | h <;> rw [h] <;> ring
  have hn2 : n ^ 2 = v ^ 4 := by rcases hv with h | h <;> rw [h] <;> ring
  have hy2 : y' ^ 2 ≠ 0 := pow_ne_zero 2 hy'
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hy2 (by rw [← h3]; ring)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rcases hu with h | h <;> exact hm'0 (by rw [h]; ring)
  have hv0 : v ≠ 0 := by
    rintro rfl
    rcases hv with h | h <;> exact hn0 (by rw [h]; ring)
  have hv2odd : v ^ 2 % 2 = 1 := by rcases hv with h | h <;> omega
  -- `x ^ 2 = (2 * u ^ 2) ^ 2 + (v ^ 2) ^ 2` is a second primitive Pythagorean triple
  have hpt : PythagoreanTriple (2 * u ^ 2) (v ^ 2) x := by
    show 2 * u ^ 2 * (2 * u ^ 2) + v ^ 2 * v ^ 2 = x * x
    linear_combination (-1 : ℤ) * h1 - 4 * hm2 - hn2
  have hgcd2 : Int.gcd (2 * u ^ 2) (v ^ 2) = 1 := by
    have e1 : (2 * u ^ 2) ^ 2 = (2 * m') ^ 2 := by linear_combination (-4 : ℤ) * hm2
    have e2 : (v ^ 2) ^ 2 = n ^ 2 := by linear_combination (-1 : ℤ) * hn2
    have hc2 : IsCoprime ((2 * u ^ 2) ^ 2) ((v ^ 2) ^ 2) := by
      rw [e1, e2]
      exact (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
    exact Int.isCoprime_iff_gcd_eq_one.mp
      ((IsCoprime.pow_iff (by norm_num) (by norm_num)).mp hc2)
  obtain ⟨M, N, hcase, hxMN, hMN, -⟩ :=
    PythagoreanTriple.coprime_classification.mp ⟨hpt, hgcd2⟩
  rcases hcase with ⟨-, h⟩ | ⟨h21, h22⟩
  · exfalso
    have : v ^ 2 = 2 * (M * N) := by rw [h]; ring
    omega
  -- `M * N = u ^ 2` with `M`, `N` coprime, so both are squares up to sign
  have h4 : M * N = u ^ 2 := by linarith
  obtain ⟨R, hR⟩ := Int.sq_of_gcd_eq_one hMN h4
  obtain ⟨S, hS⟩ := Int.sq_of_gcd_eq_one (by rwa [Int.gcd_comm]) (by rw [mul_comm]; exact h4)
  have hM2 : M ^ 2 = R ^ 4 := by rcases hR with h | h <;> rw [h] <;> ring
  have hN2 : N ^ 2 = S ^ 4 := by rcases hS with h | h <;> rw [h] <;> ring
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu0
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hu2 (by rw [← h4]; ring)
  have hR0 : R ≠ 0 := by
    rintro rfl
    rcases hR with h | h <;> exact hM0 (by rw [h]; ring)
  have hS0 : S ≠ 0 := by
    rintro rfl
    rcases hS with h | h <;> exact hN0 (by rw [h]; ring)
  refine ⟨R, S, v, hR0, hS0, hv0, by linear_combination (-1 : ℤ) * hM2 + hN2 - h22, ?_⟩
  -- size: `R ^ 2 ≤ R ^ 4 = M ^ 2 < M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 = x ^ 2`
  have hx2 : x ^ 2 = (M ^ 2 + N ^ 2) ^ 2 := by
    rcases hxMN with h | h
    · rw [h]
    · rw [h]
      ring
  have hR1 : 1 ≤ R ^ 2 := by
    have : 0 < R ^ 2 := by positivity
    omega
  have hN1 : 1 ≤ N ^ 2 := by
    have : 0 < N ^ 2 := by positivity
    omega
  have hR4 : R ^ 2 ≤ R ^ 4 := by nlinarith
  have ht : R ^ 2 + 1 ≤ M ^ 2 + N ^ 2 := by linarith
  have ht2 : M ^ 2 + N ^ 2 ≤ (M ^ 2 + N ^ 2) ^ 2 := by nlinarith
  linarith

/-- Strong induction on `|x|` for Fermat's right triangle theorem. -/
theorem fermat_right_triangle_aux : ∀ N : ℕ, ∀ x y z : ℤ, x.natAbs = N → x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x y z hxN hx hy hz heq
    by_cases hg : Int.gcd x y = 1
    · -- Coprime case: `(z, y ^ 2, x ^ 2)` is a primitive Pythagorean triple.
      have hpt : PythagoreanTriple z (y ^ 2) (x ^ 2) := by
        show z * z + y ^ 2 * y ^ 2 = x ^ 2 * x ^ 2
        linear_combination (-1 : ℤ) * heq
      have hgz : Int.gcd z (y ^ 2) = 1 := by
        have hc : IsCoprime (x ^ 4) (y ^ 2) := (Int.isCoprime_iff_gcd_eq_one.mpr hg).pow
        have hc' : IsCoprime (x ^ 4 + y ^ 2 * (-(y ^ 2))) (y ^ 2) := hc.add_mul_left_left _
        have e : x ^ 4 + y ^ 2 * (-(y ^ 2)) = z ^ 2 := by linear_combination heq
        rw [e] at hc'
        exact Int.isCoprime_iff_gcd_eq_one.mp ((IsCoprime.pow_left_iff (by norm_num)).mp hc')
      obtain ⟨m, n, hcase, hx2, hmn, hpar⟩ :=
        PythagoreanTriple.coprime_classification.mp ⟨hpt, hgz⟩
      have hxpos : 0 < x ^ 2 := by positivity
      have hx2' : x ^ 2 = m ^ 2 + n ^ 2 := by
        rcases hx2 with h | h
        · exact h
        · exfalso
          linarith [sq_nonneg m, sq_nonneg n]
      rcases hcase with ⟨-, hy2⟩ | ⟨hz', hy2⟩
      · -- `y ^ 2 = 2 * m * n`: the descent step gives a smaller solution.
        have key : ∃ R S v : ℤ, R ≠ 0 ∧ S ≠ 0 ∧ v ≠ 0 ∧ R ^ 4 - S ^ 4 = v ^ 2 ∧
            R ^ 2 < x ^ 2 := by
          rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
          · exact descent_step hy hx2' hy2 hmn hm hn
          · exact descent_step hy (by rw [hx2']; ring) (by rw [hy2]; ring)
              (by rwa [Int.gcd_comm]) hn hm
        obtain ⟨R, S, v, hR, hS, hv, hRS, hlt⟩ := key
        exact ih R.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr hlt) R S v rfl
          hR hS hv hRS
      · -- `z = 2 * m * n` and `y ^ 2 = m ^ 2 - n ^ 2`: then `m ^ 4 - n ^ 4 = (x * y) ^ 2`.
        have hm0 : m ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact hz (by rw [hz']; ring)
        have hn1 : 0 < n ^ 2 := by positivity
        refine ih m.natAbs (by rw [← hxN]; exact Int.natAbs_lt_iff_sq_lt.mpr (by linarith))
          m n (x * y) rfl hm0 hn0 (mul_ne_zero hx hy) ?_
        linear_combination (-(y ^ 2)) * hx2' - (m ^ 2 + n ^ 2) * hy2
    · -- Common factor `g`: divide it out.
      have hg0 : Int.gcd x y ≠ 0 := fun h => hx (Int.gcd_eq_zero_iff.mp h).1
      obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = (Int.gcd x y : ℤ) := ⟨_, rfl⟩
      obtain ⟨x', hx'⟩ : g ∣ x := hgdef ▸ Int.gcd_dvd_left ..
      obtain ⟨y', hy'⟩ : g ∣ y := hgdef ▸ Int.gcd_dvd_right ..
      have hgne : g ≠ 0 := by
        rw [hgdef]
        exact_mod_cast hg0
      have hdvd : g ^ 2 ∣ z := by
        have h : (g ^ 2) ^ 2 ∣ z ^ 2 := ⟨x' ^ 4 - y' ^ 4, by rw [← heq, hx', hy']; ring⟩
        exact (Int.pow_dvd_pow_iff (by norm_num)).mp h
      obtain ⟨z', hz'⟩ := hdvd
      have hx'0 : x' ≠ 0 := by
        rintro rfl
        exact hx (by rw [hx']; ring)
      have hy'0 : y' ≠ 0 := by
        rintro rfl
        exact hy (by rw [hy']; ring)
      have hz'0 : z' ≠ 0 := by
        rintro rfl
        exact hz (by rw [hz']; ring)
      have heq' : x' ^ 4 - y' ^ 4 = z' ^ 2 := by
        have h : g ^ 4 * (x' ^ 4 - y' ^ 4) = g ^ 4 * z' ^ 2 := by
          have h0 := heq
          rw [hx', hy', hz'] at h0
          linear_combination h0
        exact mul_left_cancel₀ (pow_ne_zero 4 hgne) h
      have hlt : x'.natAbs < N := by
        have h1 : x.natAbs = Int.gcd x y * x'.natAbs := by
          conv_lhs => rw [hx']
          rw [Int.natAbs_mul, hgdef, Int.natAbs_natCast]
        have h2 : 0 < x'.natAbs := Int.natAbs_pos.mpr hx'0
        have h3 : 2 ≤ Int.gcd x y := by omega
        rw [← hxN, h1]
        nlinarith
      exact ih x'.natAbs hlt x' y' z' rfl hx'0 hy'0 hz'0 heq'

/-- **Fermat's right triangle theorem**, in the form: `x ^ 4 - y ^ 4 = z ^ 2` has no solution in
nonzero integers. -/
theorem fermat_right_triangle (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 :=
  fermat_right_triangle_aux x.natAbs x y z rfl hx hy hz

/-- `2` is not the square of a rational number. -/
theorem not_exists_sq_eq_two_rat : ¬ ∃ q : ℚ, q ^ 2 = 2 := by
  rintro ⟨q, hq⟩
  have h : IsSquare ((2 : ℕ) : ℚ) := ⟨q, by push_cast; rw [← hq]; ring⟩
  rw [Rat.isSquare_natCast_iff] at h
  exact absurd h (by norm_num)

/-- **1 is not a congruent number**: no right triangle with rational sides has area `1`. -/
theorem not_congruentNumber_one : ¬ CongruentNumber.congruentNumber 1 := by
  rintro ⟨a, b, c, habc, hab⟩
  have hab2 : a * b = 2 := by
    have h : (1 : ℚ) = 2⁻¹ * a * b := by exact_mod_cast hab
    linarith
  -- `a ^ 2 ≠ b ^ 2`: `a = b` gives `a ^ 2 = 2`, and `a = -b` gives `a * b ≤ 0`
  have hne : a ^ 2 ≠ b ^ 2 := by
    intro h
    have h' : (a - b) * (a + b) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact not_exists_sq_eq_two_rat ⟨a, by linear_combination a * h1 + hab2⟩
    · nlinarith [sq_nonneg b]
  -- clear denominators
  set D : ℤ := ((a.den * b.den * c.den : ℕ) : ℤ) with hD
  have hDpos : 0 < D := by positivity
  have hDq : (D : ℚ) = (a.den : ℚ) * b.den * c.den := by simp [hD]
  have ha := Rat.mul_den_eq_num a
  have hb := Rat.mul_den_eq_num b
  have hc := Rat.mul_den_eq_num c
  set A : ℤ := a.num * (b.den * c.den) with hA
  set B : ℤ := b.num * (a.den * c.den) with hB
  set C : ℤ := c.num * (a.den * b.den) with hC
  have hAq : (A : ℚ) = a * D := by rw [hDq, hA]; push_cast; rw [← ha]; ring
  have hBq : (B : ℚ) = b * D := by rw [hDq, hB]; push_cast; rw [← hb]; ring
  have hCq : (C : ℚ) = c * D := by rw [hDq, hC]; push_cast; rw [← hc]; ring
  have e1 : A ^ 2 + B ^ 2 = C ^ 2 := by
    have : (A : ℚ) ^ 2 + (B : ℚ) ^ 2 = (C : ℚ) ^ 2 := by
      rw [hAq, hBq, hCq]; linear_combination (D : ℚ) ^ 2 * habc
    exact_mod_cast this
  have e2 : A * B = 2 * D ^ 2 := by
    have : (A : ℚ) * (B : ℚ) = 2 * (D : ℚ) ^ 2 := by
      rw [hAq, hBq]; linear_combination (D : ℚ) ^ 2 * hab2
    exact_mod_cast this
  have hC0 : C ≠ 0 := by
    rintro h
    rw [h] at e1
    have hA0 : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    rw [hA0] at e2
    nlinarith
  have hZ : A ^ 2 - B ^ 2 ≠ 0 := by
    intro h
    apply hne
    have h' : ((A ^ 2 - B ^ 2 : ℤ) : ℚ) = 0 := by rw [h]; simp
    push_cast at h'
    rw [hAq, hBq] at h'
    have hD0 : (D : ℚ) ^ 2 ≠ 0 := by positivity
    have : (a ^ 2 - b ^ 2) * (D : ℚ) ^ 2 = 0 := by linear_combination h'
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hD0
  exact fermat_right_triangle C (2 * D) (A ^ 2 - B ^ 2) hC0 (by omega) hZ
    (by linear_combination (-(C ^ 2 + A ^ 2 + B ^ 2)) * e1 + 4 * (A * B + 2 * D ^ 2) * e2)



end CongruentNumberOneProof

namespace BSDBaseRank
open WeierstrassCurve
theorem congruent_of_point {n : ℕ} {x y : ℚ} (hy : y ≠ 0)
    (he : y^2 = x^3 - (n : ℚ)^2*x) : CongruentNumber.congruentNumber n := by
  refine ⟨(x^2-(n:ℚ)^2)/y, 2*n*x/y, (x^2+(n:ℚ)^2)/y, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination (n : ℚ) * he

end BSDBaseRank
namespace TunnellTwo

lemma rat_not_fermat42 {a b c : ℚ} (ha : a≠0) (hb : b≠0) : a^4+b^4 ≠ c^2 := by
  intro h
  let D : ℕ := a.den*b.den*c.den
  let A : ℤ := a.num*b.den*c.den
  let B : ℤ := a.den*b.num*c.den
  let C : ℤ := a.den*b.den*c.num*(D:ℤ)
  have ha' : (A:ℚ) = a*D := by
    dsimp [A,D]; push_cast
    rw [← Rat.mul_den_eq_num a]; ring
  have hb' : (B:ℚ) = b*D := by
    dsimp [B,D]; push_cast
    rw [← Rat.mul_den_eq_num b]; ring
  have hc' : (C:ℚ) = c*D^2 := by
    dsimp [C,D]; push_cast
    rw [← Rat.mul_den_eq_num c]; ring
  have hd : (D:ℚ) ≠ 0 := by dsimp [D]; positivity
  apply not_fermat_42 (a:=A) (b:=B) (c:=C)
    (fun hz => (mul_ne_zero ha hd) (by simpa [hz] using ha'.symm))
    (fun hz => (mul_ne_zero hb hd) (by simpa [hz] using hb'.symm))
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [ha',hb',hc']
  linear_combination (D:ℚ)^4*h

theorem no_area_twice_square {a b c t : ℚ} (ht : t≠0) (htri : a^2+b^2=c^2) :
    a*b ≠ 4*t^2 := by
  intro hab
  have ha : a≠0 := by intro hz; rw [hz,zero_mul] at hab; exact (by positivity : (4:ℚ)*t^2≠0) hab.symm
  apply rat_not_fermat42 (a:=a) (b:=2*t) (c:=a*c) ha (by positivity)
  linear_combination a^2*htri - (a*b+4*t^2)*hab

theorem not_congruentNumber_twice_square (t : ℕ) (ht : t≠0) :
    ¬ CongruentNumber.congruentNumber (2*t^2) := by
  rintro ⟨a,b,c,htri,harea⟩
  apply no_area_twice_square (t := (t:ℚ)) (by exact_mod_cast ht) htri
  push_cast at harea
  linear_combination -2*harea

theorem not_congruentNumber_two : ¬ CongruentNumber.congruentNumber 2 := by
  simpa using not_congruentNumber_twice_square 1 one_ne_zero


end TunnellTwo

/- # Fermat descent for congruent numbers of the form 2p, where p = 5 mod 8 -/

namespace TunnellPrimeFive

lemma sq_coprime_left {a b : ℕ} (hc : a.Coprime b) (hs : IsSquare (a*b)) : IsSquare a := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow
    (by change IsUnit (a.gcd b); rw [hc.gcd_eq_one]; simp : IsUnit (gcd a b))
    (by simpa [sq] using hr : a*b = r^2)
  exact ⟨t,by simpa [sq] using ht⟩

lemma extract {a b q u : ℕ} (hc : a.Coprime b) (hq : q.Coprime b) (hu : a.Coprime u)
    (hqu : q.Coprime u) (h : IsSquare (q*u*(a*b))) : IsSquare (q*a) := by
  apply sq_coprime_left (b:=u*b)
  · exact (hqu.mul_right hq).mul_left (hu.mul_right hc)
  · convert h using 1 <;> ring

lemma prime_cofactor {q x : ℕ} (hq : q.Prime) (h : IsSquare (q*x)) : ∃ t, x=q*t^2 := by
  obtain ⟨r,hr⟩ := h
  have hqr : q ∣ r := hq.dvd_of_dvd_pow (n:=2) (by rw [sq,←hr]; simp)
  obtain ⟨t,rfl⟩ := hqr
  exact ⟨t, Nat.eq_of_mul_eq_mul_left hq.pos (by linear_combination hr)⟩

lemma odd_factor {p a b : ℕ} (hp : p.Prime) (hp2 : p≠2) (ha : a%2=1)
    (hc : a.Coprime b) (h : IsSquare (2*p*(a*b))) :
    (¬ p ∣ a → IsSquare a) ∧ (p ∣ a → ∃ t, a=p*t^2) := by
  have h2a := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ a)).symm
  have hp2' := hp.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  constructor
  · intro hpa
    apply sq_coprime_left (b:=2*p*b)
    · exact ((h2a.mul_right (hp.coprime_iff_not_dvd.mpr hpa).symm).mul_right hc)
    · convert h using 1 <;> ring
  · intro hpa
    apply prime_cofactor hp
    apply extract hc (hc.of_dvd_left hpa) h2a hp2'
    convert h using 1 <;> ring

lemma odd_factor_mod4 {p a b : ℕ} (hp : p.Prime) (hmod : p%8=5)
    (ha : a%2=1) (hc : a.Coprime b) (h : IsSquare (2*p*(a*b))) :
    a%4=1 := by
  have H := odd_factor hp (by omega) ha hc h
  suffices HH : a%4=0 ∨ a%4=1 by omega
  rcases em (p ∣ a) with hd|hd
  · obtain ⟨t,rfl⟩ := H.2 hd
    have hg : p%4=1 := by omega
    rw [Nat.mul_mod, Nat.pow_mod, hg]
    have ht : t%4<4 := Nat.mod_lt _ (by decide)
    interval_cases t%4 <;> decide
  · obtain ⟨t,rfl⟩ := H.1 hd
    rw [Nat.mul_mod]
    have ht : t%4<4 := Nat.mod_lt _ (by decide)
    interval_cases t%4 <;> decide

lemma eq_mul_square_two {p a b : ℕ} (hp : p.Prime) (ha : 2∣a) (hp2 : p ≠ 2)
    (hc : a.Coprime b) (hpa : ¬p∣a) (h : IsSquare (2*p*(a*b))) : ∃ t, a=2*t^2 :=
  prime_cofactor Nat.prime_two (extract hc (hc.of_dvd_left ha)
    (hp.coprime_iff_not_dvd.mpr hpa).symm ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).not.mpr hp2.symm
      |> Nat.prime_two.coprime_iff_not_dvd.mpr) h)

lemma nonsquare_even {p s v : ℕ} (hp : p.Prime) (hmod : p%8=5)
    (h : s=2*v^2) (hs : ¬p∣s) : letI : Fact p.Prime := ⟨hp⟩; ¬IsSquare (s:ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hw
  have h2 : ¬ IsSquare (2:ZMod p) := by rw [ZMod.exists_sq_eq_two_iff (by omega)]; omega
  have hv : (v : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hv => hs (h ▸ dvd_mul_of_dvd_right (dvd_pow hv  (by decide : 2 ≠ 0)) 2)
  apply h2
  obtain ⟨w, hw⟩ := hw
  have he : (s:ZMod p) = 2*(v:ZMod p)^2 := by simp [h]
  refine ⟨w/(v:ZMod p), ?_⟩
  field_simp
  linear_combination -(hw.symm.trans he)

lemma factor_discrimination {p r s : ℕ} (hp : p.Prime) (hmod : p%8=5) (hrs : s < r)
    (hcop : r.Coprime s) (hpar : r%2 ≠ s%2)
    (h : IsSquare (2*p*(r*s*(r-s)*(r+s)))) :
    IsSquare r ∧ IsSquare (r-s) ∧ IsSquare (r+s) ∧ IsSquare (2*p*s) := by
  let l := r-s
  let u := r+s
  have hl : l+s=r := by dsimp [l]; omega
  have hu : u=r+s := rfl
  have h2l : l%2=1 := by omega
  have h2u : u%2=1 := by omega
  have crl : r.Coprime l := (Nat.coprime_self_sub_right hrs.le).2 hcop
  have csl : s.Coprime l := (Nat.coprime_sub_self_right hrs.le).2 hcop.symm
  have cru : r.Coprime u := by simpa [u] using hcop
  have csu : s.Coprime u := by simpa [u] using hcop.symm
  have clu : l.Coprime u := by
    have he : u=l+2*s := by omega
    have h2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣l)).symm
    simpa [he] using h2.mul_right csl.symm
  have Hr := hcop.mul_right (crl.mul_right cru)
  have Hs := hcop.symm.mul_right (csl.mul_right csu)
  have Hl := crl.symm.mul_right (csl.symm.mul_right clu)
  have Hu := cru.symm.mul_right (csu.symm.mul_right clu.symm)
  change IsSquare (2*p*(r*s*l*u)) at h
  have sr : IsSquare (2*p*(r*(s*(l*u)))) := by convert h using 1; ring
  have ss : IsSquare (2*p*(s*(r*(l*u)))) := by convert h using 1; ring
  have sl : IsSquare (2*p*(l*(r*(s*u)))) := by convert h using 1; ring
  have su : IsSquare (2*p*(u*(r*(s*l)))) := by convert h using 1; ring
  have ml := odd_factor_mod4 hp hmod h2l Hl sl
  have mu := odd_factor_mod4 hp hmod h2u Hu su
  have hr : r%2=1 := by omega
  have hs : 2∣s := by omega
  have ep : p≠2 := by omega
  have orr := (odd_factor hp ep hr Hr sr).1
  have ol := (odd_factor hp ep h2l Hl sl).1
  have ou := (odd_factor hp ep h2u Hu su).1
  have hsP : p∣s := by
    by_contra hsp
    obtain ⟨v,hv⟩ := eq_mul_square_two hp hs ep Hs hsp ss
    have : Fact p.Prime := ⟨hp⟩
    have bad := nonsquare_even hp hmod hv hsp
    have hd : p ∣ 2*(r*s*l*u) := by
      have h' : IsSquare (p*(2*(r*s*l*u))) := by convert h using 1; ring
      obtain ⟨w,hw⟩ := prime_cofactor hp h'
      exact hw ▸ dvd_mul_right p _
    have hpr := (hp.dvd_mul.mp hd).resolve_left (fun e => ep ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e))
    have hcontra (a b : ℕ) (hab : a.Coprime b) (hpa : p∣a) : ¬p∣b :=
      fun hpb => hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have cast_square {a : ℕ} (ha : IsSquare a) : IsSquare (a:ZMod p) := by
      obtain ⟨w,rfl⟩ := ha
      exact ⟨w, by simp⟩
    have cast_l : (l:ZMod p)+(s:ZMod p)=(r:ZMod p) := by rw [← Nat.cast_add,hl]
    have cast_u : (u:ZMod p)=(r:ZMod p)+(s:ZMod p) := by rw [hu,Nat.cast_add]
    apply bad
    rcases hp.dvd_mul.mp hpr with hrl|hpu
    · rcases hp.dvd_mul.mp hrl with hrs'|hpl
      · have hpr := (hp.dvd_mul.mp hrs').resolve_right hsp
        have hz := (ZMod.natCast_eq_zero_iff _ _).2 hpr
        rw [hz,zero_add] at cast_u
        rw [← cast_u]
        exact cast_square (ou (hcontra _ _ cru hpr))
      · have hz := (ZMod.natCast_eq_zero_iff _ _).2 hpl
        rw [hz,zero_add] at cast_l
        rw [cast_l]
        exact cast_square (orr (hcontra _ _ crl.symm hpl))
    · have hz := (ZMod.natCast_eq_zero_iff _ _).2 hpu
      have hneg : (s:ZMod p) = -1*(r:ZMod p) := by linear_combination hz-cast_u
      rw [hneg]
      exact ((ZMod.exists_sq_eq_neg_one_iff (p:=p)).2 (by omega)).mul (cast_square (orr (hcontra _ _ cru.symm hpu)))
  have hother {a : ℕ} (hc : s.Coprime a) : ¬p∣a := fun hpa =>
    hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hsP hpa)
  refine ⟨orr (hother hcop.symm),ol (hother csl),ou (hother csu),?_⟩
  have hcp := (Hs.of_dvd_left hs).mul_left (Hs.of_dvd_left hsP)
  apply sq_coprime_left (b:=r*(l*u))
  · exact hcp.mul_left Hs
  · convert ss using 1; ring

lemma from_natural {p a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (htri : a^2+b^2=z^2) (hsq : IsSquare (p*a*b)) :
    ∃ a' b' z' : ℕ, 0<a' ∧ 0<b' ∧ a'.Coprime b' ∧
      a'^2+b'^2=z'^2 ∧ IsSquare (p*a'*b') ∧ z'≤z := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have hgA : g∣a := Nat.gcd_dvd_left _ _
  have hgB : g∣b := Nat.gcd_dvd_right _ _
  have hgZ : g∣z := by
    have hp : PythagoreanTriple (a:ℤ) b z := by unfold PythagoreanTriple; exact_mod_cast (by simpa [sq] using htri : a*a+b*b=z*z)
    exact_mod_cast hp.gcd_dvd
  let A := a/g
  let B := b/g
  let Z := z/g
  have ha' : A*g=a := Nat.div_mul_cancel hgA
  have hb' : B*g=b := Nat.div_mul_cancel hgB
  have hz' : Z*g=z := Nat.div_mul_cancel hgZ
  refine ⟨A,B,Z, Nat.div_pos (Nat.le_of_dvd ha hgA) hg,
    Nat.div_pos (Nat.le_of_dvd hb hgB) hg, Nat.coprime_div_gcd_div_gcd hg, ?_, ?_, Nat.div_le_self _ _⟩
  · apply Nat.eq_of_mul_eq_mul_right (show 0<g^2 by positivity)
    rw [←ha',←hb',←hz'] at htri
    linear_combination htri
  · rw [← Rat.isSquare_natCast_iff]
    obtain ⟨q,hq⟩ := hsq
    have hqr : ((p:ℚ)*A*B) * (g:ℚ)^2 = (q:ℚ)^2 := by
      rw [←ha',←hb'] at hq
      exact_mod_cast (by linear_combination hq : p*A*B*g^2 = q^2)
    refine ⟨(q:ℚ)/g, ?_⟩
    push_cast
    field_simp
    linear_combination hqr

lemma descend_params {p r s : ℕ} (hp : p.Prime) (hmod : p%8=5) (hs : 0<s)
    (hrs : s < r) (hcop : r.Coprime s) (hpar : r%2 ≠ s%2)
    (h : IsSquare (2*p*(r*s*(r-s)*(r+s)))) :
    ∃ z' < r^2+s^2, (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z'^2 ∧ IsSquare (p*a*b)) := by
  obtain ⟨⟨R,hR⟩,⟨L,hL⟩,⟨U,hU⟩,hsq⟩ := factor_discrimination hp hmod hrs hcop hpar h
  have hl : L^2+s=r := by rw [sq,← hL]; omega
  have hu : U^2=r+s := by simpa [sq] using hU.symm
  have hUL : L<U := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_left hh 2
    omega
  have hrr : R≤r := by nlinarith [Nat.le_mul_self R]
  have hlt : 2*R < r^2+s^2 := by
    have h := Nat.mul_le_mul_right r (show 2 ≤ r by omega)
    nlinarith [sq_pos_of_pos hs]
  refine ⟨2*R,hlt,U-L,U+L,by omega,by omega,?_,?_⟩
  · zify [hUL.le] at *
    nlinarith
  · convert hsq using 1
    zify [hUL.le] at *
    linear_combination (p:ℤ)*(hu-hl)

lemma descend_odd_leg {p a b z : ℕ} (hp : p.Prime) (hmod : p%8=5)
    (ha : 0<a) (hb : 0<b) (hcop : a.Coprime b) (htri : a^2+b^2=z^2)
    (hsq : IsSquare (p*a*b)) (haodd : (a:ℤ)%2=1) :
    ∃ z' < z, (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z'^2 ∧ IsSquare (p*a*b)) := by
  have ht : PythagoreanTriple (a:ℤ) b z := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa [sq] using htri : a*a+b*b=z*z)
  have hc : Int.gcd (a:ℤ) (b:ℤ) = 1 := hcop
  have hz : 0< (z:ℤ) := by exact_mod_cast (by nlinarith [sq_pos_of_pos ha] : 0<z)
  obtain ⟨m,k,h1,h2,h3,hc',hpar,hm⟩ := ht.coprime_classification' hc haodd hz
  have hkp : 0 < k := by
    by_contra! hh
    have hy : 0 < (b:ℤ) := by exact_mod_cast hb
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm hh]
  lift m to ℕ using hm
  lift k to ℕ using hkp.le
  have hm' : k < m := by
    by_contra! hh
    have hi := Nat.pow_le_pow_left hh 2
    have hi' : (m:ℤ)^2 ≤ (k:ℤ)^2 := by exact_mod_cast hi
    omega
  have h1' : (a:ℤ) = (m:ℤ)^2-k^2 := h1
  have ha' : a=(m-k)*(m+k) := by zify [hm'.le]; nlinarith
  have hb' : b=2*m*k := by exact_mod_cast h2
  have hz' : z=m^2+k^2 := by exact_mod_cast h3
  have hc'' : m.Coprime k := hc'
  have hn : m%2 ≠ k%2 := by omega
  have hs : IsSquare (2*p*(m*k*(m-k)*(m+k))) := by
    convert hsq using 1
    rw [ha',hb']
    ring
  rw [hz']
  exact descend_params hp hmod (by exact_mod_cast hkp) hm' hc'' hn hs

lemma no_triangle {p : ℕ} (hp : p.Prime) (hmod : p%8=5) (z : ℕ) : ¬(∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z^2 ∧ IsSquare (p*a*b)) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    rintro ⟨a,b,ha,hb,htri,hsq⟩
    obtain ⟨A,B,Z,ha',hb',hc',ht',hs',hz'⟩ := from_natural ha hb htri hsq
    have ht : PythagoreanTriple (A:ℤ) B Z := by
      unfold PythagoreanTriple
      exact_mod_cast (by simpa [sq] using ht' : A*A+B*B=Z*Z)
    have hc : Int.gcd (A:ℤ) (B:ℤ) = 1 := hc'
    obtain ⟨z',hlt,hT⟩ : ∃ z' < Z, (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z'^2 ∧ IsSquare (p*a*b)) := by
      rcases ht.even_odd_of_coprime hc with h|h
      · exact descend_odd_leg hp hmod hb' ha' hc'.symm (by simpa [add_comm] using ht')
          (by simpa [mul_comm, mul_left_comm, mul_assoc] using hs') h.2
      · exact descend_odd_leg hp hmod ha' hb' hc' ht' hs' h.1
    exact ih z' (lt_of_lt_of_le hlt hz') hT

lemma triangle_of_congruent_double_prime {p : ℕ} (hp : p.Prime)
    (hc : CongruentNumber.congruentNumber (2*p)) : ∃ z, (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z^2 ∧ IsSquare (p*a*b)) := by
  obtain ⟨a,b,c,ht,harea⟩ := hc
  have harea' : a*b=4*(p:ℚ) := by push_cast at harea; linear_combination -2*harea
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha : a ≠ 0 := by intro e; simp [e,hp'] at harea'
  have hb : b ≠ 0 := by intro e; simp [e,hp'] at harea'
  let D : ℕ := a.den*b.den*c.den
  let A : ℤ := a.num*b.den*c.den
  let B : ℤ := a.den*b.num*c.den
  let C : ℤ := a.den*b.den*c.num
  have ha' : (A:ℚ) = a*D := by dsimp [A,D]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hb' : (B:ℚ) = b*D := by dsimp [B,D]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hc' : (C:ℚ) = c*D := by dsimp [C,D]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hd : (D:ℚ) ≠ 0 := by dsimp [D]; positivity
  have hA : A≠0 := fun e => mul_ne_zero ha hd (by simpa [e] using ha'.symm)
  have hB : B≠0 := fun e => mul_ne_zero hb hd (by simpa [e] using hb'.symm)
  have htri : A^2+B^2=C^2 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [ha',hb',hc']
    linear_combination (D:ℚ)^2*ht
  have hsq : (p:ℤ)*A*B=(2*p*D:ℤ)^2 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [ha',hb']
    linear_combination (p:ℚ)*(D:ℚ)^2*harea'
  refine ⟨C.natAbs,A.natAbs,B.natAbs,Int.natAbs_pos.mpr hA,Int.natAbs_pos.mpr hB,?_,?_⟩
  · zify
    simpa using htri
  · refine ⟨(2*p*D:ℤ).natAbs, ?_⟩
    simpa [sq, Int.natAbs_mul] using congrArg Int.natAbs hsq

theorem not_congruentNumber_two_mul_prime {p : ℕ} (hp : p.Prime) (hmod : p%8=5) :
    ¬ CongruentNumber.congruentNumber (2*p) := by
  intro hc
  obtain ⟨z,hz⟩ := triangle_of_congruent_double_prime hp hc
  exact no_triangle hp hmod z hz


end TunnellPrimeFive
/-! A primitive integer right triangle of area p times a square gives a
smaller one if p is prime and p=3 mod 8. For coprime Pythagorean parameters
r>s of opposite parity, the four factors r,s,r-s,r+s have pairwise coprime
supports. Their odd residues are 1 or 3 mod 8. This forces r and both r±s
to be squares and puts p in s. Their square roots give a smaller hypotenuse.
This is an independent formalization of the classical prime obstruction.
The primitive-triangle conversion, coprime extraction, and descent template
adapt @ysanatomic’s published proof of the different twice-prime-five case
in CongruentNumber.Tunnell_even.R1.H2.R1. -/
namespace BSDPrimeThreeDescent
lemma sq_coprime_left {a b : ℕ} (hc : a.Coprime b) (hs : IsSquare (a*b)) : IsSquare a := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow
    (by change IsUnit (a.gcd b); rw [hc.gcd_eq_one]; simp : IsUnit (gcd a b))
    (by simpa [sq] using hr : a*b = r^2)
  exact ⟨t,by simpa [sq] using ht⟩

lemma extract {a b q u : ℕ} (hc : a.Coprime b) (hq : q.Coprime b) (hu : a.Coprime u)
    (hqu : q.Coprime u) (h : IsSquare (q*u*(a*b))) : IsSquare (q*a) := by
  apply sq_coprime_left (b:=u*b)
  · exact (hqu.mul_right hq).mul_left (hu.mul_right hc)
  · convert h using 1 <;> ring

lemma prime_cofactor {q x : ℕ} (hq : q.Prime) (h : IsSquare (q*x)) : ∃ t, x=q*t^2 := by
  obtain ⟨r,hr⟩ := h
  have hqr : q ∣ r := hq.dvd_of_dvd_pow (n:=2) (by rw [sq,←hr]; simp)
  obtain ⟨t,rfl⟩ := hqr
  exact ⟨t, Nat.eq_of_mul_eq_mul_left hq.pos (by linear_combination hr)⟩

lemma facts {p a b:ℕ} (hp:p.Prime) (hc:a.Coprime b) (hs:IsSquare (p*(a*b))) :
    (¬p∣a → IsSquare a) ∧ (p∣a → IsSquare (p*a)) := by
  constructor
  · intro ha
    apply sq_coprime_left (b:=p*b) ((hp.coprime_iff_not_dvd.mpr ha).symm.mul_right hc)
    convert hs using 1; ring
  · intro ha
    apply sq_coprime_left (b:=b) ((hc.of_dvd_left ha).mul_left hc)
    simpa only [mul_assoc] using hs

lemma square_residues (t:ℕ) : t^2%8=0 ∨ t^2%8=1 ∨ t^2%8=4 := by
  rw [Nat.pow_mod]
  have ht := Nat.mod_lt t (by decide : 0<8)
  interval_cases t%8 <;> decide

lemma prime_residues {p:ℕ} (hp:p%8=3) (t:ℕ) :
    (p*t^2)%8=0 ∨ (p*t^2)%8=3 ∨ (p*t^2)%8=4 := by
  rw [Nat.mul_mod,hp]
  rcases square_residues t with h|h|h <;> rw [h] <;> decide

lemma factor_residues {p a b:ℕ} (hp:p.Prime) (hmod:p%8=3)
    (hc:a.Coprime b) (hs:IsSquare (p*(a*b))) :
    (a%8=0 ∨ a%8=1 ∨ a%8=3 ∨ a%8=4) ∧ (a%8=3 → p∣a) ∧ (a%8=1 → ¬p∣a) := by
  obtain ⟨hn,hy⟩ := facts hp hc hs
  by_cases hd : p∣a
  · obtain ⟨k,hk⟩ := prime_cofactor hp (hy hd)
    have hh := prime_residues hmod k
    rw [←hk] at hh
    exact ⟨by omega,fun _ ↦ hd,by omega⟩
  · obtain ⟨k,hk⟩ := hn hd
    have hh := square_residues k
    rw [sq,←hk] at hh
    exact ⟨by omega,by omega,fun _ ↦ hd⟩

theorem discriminate {p r s:ℕ} (hp:p.Prime) (hmod:p%8=3) (hrs:s<r)
    (hcop:r.Coprime s) (hpar:r%2≠s%2)
    (h:IsSquare (p*(r*s*(r-s)*(r+s)))) :
    IsSquare r ∧ IsSquare (r-s) ∧ IsSquare (r+s) ∧ IsSquare (p*s) := by
  let l := r-s
  let u := r+s
  have hl : l+s=r := by dsimp [l]; omega
  have hu : u=r+s := rfl
  have h2l : l%2=1 := by omega
  have h2u : u%2=1 := by omega
  have crl : r.Coprime l := (Nat.coprime_self_sub_right hrs.le).2 hcop
  have csl : s.Coprime l := (Nat.coprime_sub_self_right hrs.le).2 hcop.symm
  have cru : r.Coprime u := by simpa [u] using hcop
  have csu : s.Coprime u := by simpa [u] using hcop.symm
  have clu : l.Coprime u := by
    have he : u=l+2*s := by omega
    have h2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2∣l)).symm
    simpa [he] using h2.mul_right csl.symm
  have Hr := hcop.mul_right (crl.mul_right cru)
  have Hs := hcop.symm.mul_right (csl.mul_right csu)
  have Hl := crl.symm.mul_right (csl.symm.mul_right clu)
  have Hu := cru.symm.mul_right (csu.symm.mul_right clu.symm)
  change IsSquare (p*(r*s*l*u)) at h
  have sr : IsSquare (p*(r*(s*(l*u)))) := by convert h using 1; ring
  have ss : IsSquare (p*(s*(r*(l*u)))) := by convert h using 1; ring
  have sl : IsSquare (p*(l*(r*(s*u)))) := by convert h using 1; ring
  have su : IsSquare (p*(u*(r*(s*l)))) := by convert h using 1; ring
  obtain ⟨R,_,RF⟩ := factor_residues hp hmod Hr sr
  obtain ⟨S,_,_⟩ := factor_residues hp hmod Hs ss
  obtain ⟨L,LP,LF⟩ := factor_residues hp hmod Hl sl
  obtain ⟨U,UP,UF⟩ := factor_residues hp hmod Hu su
  have unique : l%8≠3 ∨ u%8≠3 := by
    by_cases hd : l%8=3
    · right; intro he
      exact hp.not_dvd_one (clu.gcd_eq_one ▸ Nat.dvd_gcd (LP hd) (UP he))
    · exact Or.inl hd
  have L' : l%8=1 ∨ l%8=3 := by omega
  have U' : u%8=1 ∨ u%8=3 := by omega
  have M : r%8=1 ∧ l%8=1 ∧ u%8=1 := by
    clear * - R S L' U' unique hl hu
    rcases L' with L|L <;> rcases U' with U|U <;> rcases R with R|R|R|R <;> omega
  have rfree := RF M.1
  have lfree := LF M.2.1
  have ufree := UF M.2.2
  have pa : p ∣ r*s*l*u := by
    obtain ⟨v,hv⟩ := prime_cofactor hp h
    exact ⟨v^2,hv⟩
  have ps : p∣s := by simpa [hp.dvd_mul,rfree,lfree,ufree] using pa
  exact ⟨(facts hp Hr sr).1 rfree,(facts hp Hl sl).1 lfree,
    (facts hp Hu su).1 ufree,(facts hp Hs ss).2 ps⟩

lemma cancel_four {x:ℕ} (h:IsSquare (4*x)) : IsSquare x := by
  obtain ⟨z,hz⟩ := h
  have h2 : 2∣z := Nat.prime_two.dvd_of_dvd_pow (n:=2) (by rw [sq,←hz]; omega)
  obtain ⟨w,rfl⟩ := h2
  refine ⟨w,?_⟩
  nlinarith

lemma from_natural {p a b z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (htri : a^2+b^2=z^2) (hsq : IsSquare (p*a*b)) :
    ∃ a' b' z' : ℕ, 0<a' ∧ 0<b' ∧ a'.Coprime b' ∧
      a'^2+b'^2=z'^2 ∧ IsSquare (p*a'*b') ∧ z'≤z := by
  let g := a.gcd b
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ ha
  have hgA : g∣a := Nat.gcd_dvd_left _ _
  have hgB : g∣b := Nat.gcd_dvd_right _ _
  have hgZ : g∣z := by
    have hp : PythagoreanTriple (a:ℤ) b z := by unfold PythagoreanTriple; exact_mod_cast (by simpa [sq] using htri : a*a+b*b=z*z)
    exact_mod_cast hp.gcd_dvd
  let A := a/g
  let B := b/g
  let Z := z/g
  have ha' : A*g=a := Nat.div_mul_cancel hgA
  have hb' : B*g=b := Nat.div_mul_cancel hgB
  have hz' : Z*g=z := Nat.div_mul_cancel hgZ
  refine ⟨A,B,Z, Nat.div_pos (Nat.le_of_dvd ha hgA) hg,
    Nat.div_pos (Nat.le_of_dvd hb hgB) hg, Nat.coprime_div_gcd_div_gcd hg, ?_, ?_, Nat.div_le_self _ _⟩
  · apply Nat.eq_of_mul_eq_mul_right (show 0<g^2 by positivity)
    rw [←ha',←hb',←hz'] at htri
    linear_combination htri
  · rw [← Rat.isSquare_natCast_iff]
    obtain ⟨q,hq⟩ := hsq
    have hqr : ((p:ℚ)*A*B) * (g:ℚ)^2 = (q:ℚ)^2 := by
      rw [←ha',←hb'] at hq
      exact_mod_cast (by linear_combination hq : p*A*B*g^2 = q^2)
    refine ⟨(q:ℚ)/g, ?_⟩
    push_cast
    field_simp
    linear_combination hqr

lemma descend_params {p r s : ℕ} (hp : p.Prime) (hmod : p%8=3) (hs : 0<s)
    (hrs : s < r) (hcop : r.Coprime s) (hpar : r%2 ≠ s%2)
    (h : IsSquare (p*(r*s*(r-s)*(r+s)))) :
    ∃ z' < r^2+s^2, (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z'^2 ∧ IsSquare (2*p*a*b)) := by
  obtain ⟨⟨R,hR⟩,⟨L,hL⟩,⟨U,hU⟩,hsq⟩ := discriminate hp hmod hrs hcop hpar h
  have hl : L^2+s=r := by rw [sq,← hL]; omega
  have hu : U^2=r+s := by simpa [sq] using hU.symm
  have hUL : L<U := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_left hh 2
    omega
  have hrr : R≤r := by nlinarith [Nat.le_mul_self R]
  have hlt : 2*R < r^2+s^2 := by
    have h := Nat.mul_le_mul_right r (show 2 ≤ r by omega)
    nlinarith [sq_pos_of_pos hs]
  refine ⟨2*R,hlt,U-L,U+L,by omega,by omega,?_,?_⟩
  · zify [hUL.le] at *
    nlinarith
  · obtain ⟨w,hw⟩ := hsq
    refine ⟨2*w,?_⟩
    zify [hUL.le] at *
    linear_combination 2*(p:ℤ)*(hu-hl)+4*hw

lemma descend_odd_leg {p a b z : ℕ} (hp : p.Prime) (hmod : p%8=3)
    (ha : 0<a) (hb : 0<b) (hcop : a.Coprime b) (htri : a^2+b^2=z^2)
    (hsq : IsSquare (2*p*a*b)) (haodd : (a:ℤ)%2=1) :
    ∃ z' < z, (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z'^2 ∧ IsSquare (2*p*a*b)) := by
  have ht : PythagoreanTriple (a:ℤ) b z := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa [sq] using htri : a*a+b*b=z*z)
  have hc : Int.gcd (a:ℤ) (b:ℤ) = 1 := hcop
  have hz : 0< (z:ℤ) := by exact_mod_cast (by nlinarith [sq_pos_of_pos ha] : 0<z)
  obtain ⟨m,k,h1,h2,h3,hc',hpar,hm⟩ := ht.coprime_classification' hc haodd hz
  have hkp : 0 < k := by
    by_contra! hh
    have hy : 0 < (b:ℤ) := by exact_mod_cast hb
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hm hh]
  lift m to ℕ using hm
  lift k to ℕ using hkp.le
  have hm' : k < m := by
    by_contra! hh
    have hi := Nat.pow_le_pow_left hh 2
    have hi' : (m:ℤ)^2 ≤ (k:ℤ)^2 := by exact_mod_cast hi
    omega
  have h1' : (a:ℤ) = (m:ℤ)^2-k^2 := h1
  have ha' : a=(m-k)*(m+k) := by zify [hm'.le]; nlinarith
  have hb' : b=2*m*k := by exact_mod_cast h2
  have hz' : z=m^2+k^2 := by exact_mod_cast h3
  have hc'' : m.Coprime k := hc'
  have hn : m%2 ≠ k%2 := by omega
  have hs : IsSquare (p*(m*k*(m-k)*(m+k))) := by
    apply cancel_four
    convert hsq using 1
    rw [ha',hb']
    ring
  rw [hz']
  exact descend_params hp hmod (by exact_mod_cast hkp) hm' hc'' hn hs

lemma no_triangle {p : ℕ} (hp : p.Prime) (hmod : p%8=3) (z : ℕ) : ¬(∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z^2 ∧ IsSquare (2*p*a*b)) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    rintro ⟨a,b,ha,hb,htri,hsq⟩
    obtain ⟨A,B,Z,ha',hb',hc',ht',hs',hz'⟩ := from_natural ha hb htri hsq
    have ht : PythagoreanTriple (A:ℤ) B Z := by
      unfold PythagoreanTriple
      exact_mod_cast (by simpa [sq] using ht' : A*A+B*B=Z*Z)
    have hc : Int.gcd (A:ℤ) (B:ℤ) = 1 := hc'
    obtain ⟨z',hlt,hT⟩ : ∃ z' < Z, (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z'^2 ∧ IsSquare (2*p*a*b)) := by
      rcases ht.even_odd_of_coprime hc with h|h
      · exact descend_odd_leg hp hmod hb' ha' hc'.symm (by simpa [add_comm] using ht')
          (by simpa [mul_comm, mul_left_comm, mul_assoc] using hs') h.2
      · exact descend_odd_leg hp hmod ha' hb' hc' ht' hs' h.1
    exact ih z' (lt_of_lt_of_le hlt hz') hT

lemma triangle_of_congruent_prime {p : ℕ} (hp : p.Prime)
    (hc : CongruentNumber.congruentNumber p) : ∃ z, (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+b^2=z^2 ∧ IsSquare (2*p*a*b)) := by
  obtain ⟨a,b,c,ht,harea⟩ := hc
  have harea' : a*b=2*(p:ℚ) := by push_cast at harea; linear_combination -2*harea
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha : a ≠ 0 := by intro e; simp [e,hp'] at harea'
  have hb : b ≠ 0 := by intro e; simp [e,hp'] at harea'
  let D : ℕ := a.den*b.den*c.den
  let A : ℤ := a.num*b.den*c.den
  let B : ℤ := a.den*b.num*c.den
  let C : ℤ := a.den*b.den*c.num
  have ha' : (A:ℚ) = a*D := by dsimp [A,D]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hb' : (B:ℚ) = b*D := by dsimp [B,D]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hc' : (C:ℚ) = c*D := by dsimp [C,D]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hd : (D:ℚ) ≠ 0 := by dsimp [D]; positivity
  have hA : A≠0 := fun e => mul_ne_zero ha hd (by simpa [e] using ha'.symm)
  have hB : B≠0 := fun e => mul_ne_zero hb hd (by simpa [e] using hb'.symm)
  have htri : A^2+B^2=C^2 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [ha',hb',hc']
    linear_combination (D:ℚ)^2*ht
  have hsq : (2:ℤ)*p*A*B=(2*p*D:ℤ)^2 := by
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [ha',hb']
    linear_combination 2*(p:ℚ)*(D:ℚ)^2*harea'
  refine ⟨C.natAbs,A.natAbs,B.natAbs,Int.natAbs_pos.mpr hA,Int.natAbs_pos.mpr hB,?_,?_⟩
  · zify
    simpa using htri
  · refine ⟨(2*p*D:ℤ).natAbs, ?_⟩
    simpa [sq, Int.natAbs_mul] using congrArg Int.natAbs hsq


theorem not_congruent {p:ℕ} (hp:p.Prime) (hmod:p%8=3) :
    ¬CongruentNumber.congruentNumber p := by
  intro h
  obtain ⟨z,hz⟩ := triangle_of_congruent_prime hp h
  exact no_triangle hp hmod z hz

end BSDPrimeThreeDescent

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1.H3 := by
  intro d hh P
  have hnc : ¬CongruentNumber.congruentNumber d := by
    rcases hh with rfl|rfl|⟨hp,h3⟩|⟨p,hp,h5,rfl⟩
    · exact CongruentNumberOneProof.not_congruentNumber_one
    · exact TunnellTwo.not_congruentNumber_two
    · exact BSDPrimeThreeDescent.not_congruent hp h3
    · exact TunnellPrimeFive.not_congruentNumber_two_mul_prime hp h5
  have hn : -P=P := by
    cases P with
    | zero => rfl
    | some x y h =>
      have he := (WeierstrassCurve.Affine.equation_iff _ _).mp h.1
      have heq : y^2=x^3-(d:ℚ)^2*x := by simpa [sub_eq_add_neg] using he
      have hy : y=0 := by
        by_contra hy
        exact hnc (BSDBaseRank.congruent_of_point hy heq)
      subst y
      simp [WeierstrassCurve.Affine.Point.neg_some,WeierstrassCurve.Affine.negY]
  rw [two_nsmul]
  exact (congrArg (fun Q ↦ Q+P) hn.symm).trans (neg_add_cancel P)
