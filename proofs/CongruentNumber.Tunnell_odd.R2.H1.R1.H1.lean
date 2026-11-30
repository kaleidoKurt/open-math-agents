import OMAReductions.R_CongruentNumber_Tunnell_odd_R2_H1_R1
import Mathlib

/- The pinned Hasse–Weil registry defines analytic continuation by analyticity
at every point. Here the normalizing half-plane Re(s)>2 matches the parent.
This definition is written locally because the parent imports the congruent-number registry. -/
def TunnellTwistEntireness {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2<s.re → L s = E.LSeries s

section

/-!
# Entire continuation of the odd squarefree congruent-number twists

`BSDTwistCuspFamily.odd_squarefree_continuation` constructs a continuation agreeing with
the registered Hasse–Weil Dirichlet series of y² = x³ − q²x on Re(s) > 2
for every odd squarefree q. `BSDTwistCuspFamily.base_eta_form` retains the
identity of the base cusp form with η(4τ)²η(8τ)² as well as every coefficient.

The proof uses @ysanatomic's merged even Tunnell reduction (#1145), modularity
reduction (#1189), base eta cusp form (#1240), and arithmetic of its coefficients
(#1485). Their published Lean sources are reductions/CongruentNumber.Tunnell_even.R1.lean
and proofs/CongruentNumber.Tunnell_even.R1.H1.lean. Tunnell's original paper
is *A classical Diophantine problem and modular forms of weight 3/2*,
Inventiones Mathematicae 72 (1983), 323–334.

The stronger continuation on Re(s) > 3/2 uses @carterleffen's merged
proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H1.lean. The present
normalization on Re(s) > 2 follows directly from the cusp form's Dirichlet
series. @paulogeyer's note 487074 is credited in the local-model proof.
The local Euler factors and the prime-power comparison identify every
registered coefficient with the corresponding coefficient of the twist.

This file combines the source modules under their original mathematical
namespaces. Imports have been consolidated; two competition entry-point
wrappers are omitted. The mathematical proofs and license notices are kept.
-/


/- Source: even Tunnell reduction, @ysanatomic, #1145 -/
section

/-!
# The even case of Tunnell's theorem

For d = n / 2, the coefficient b(d) of Tunnell's eta product times theta_4
satisfies 2 b(d) = 2 |C(n)| - |D(n)| for every n congruent to 2 modulo 4.
We prove the counting formula from Euler's pentagonal theorem below.
When n is 6 modulo 8, both representation sets are empty.

The remaining statements supply a weight-two modular form for the congruent-number
curve, apply Coates–Wiles to infinitely many rational points, and relate the central
value to b(d). We prove the infinitude of rational points by 2-adic descent and
construct the entire L-function from the modular form's Fourier coefficients. The good Euler factors
use the number of affine points. The bad primes dividing 2n have factor one.
See J. B. Tunnell, A classical Diophantine problem and modular forms of
weight 3/2, Invent. Math. 72 (1983), 323–334, Theorems 1, 3 and 4.
-/

namespace OMA.R_CongruentNumber_Tunnell_even_R1

open CongruentNumber

open MatrixGroups UpperHalfPlane Finset

-- Modularity and the Hecke relations for quadratic twists of the curve y² = x³ − x.
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 2 →
  ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.strictWidthInfty = 1 ∧
    ∃ F : CuspForm Γ 2,
    let a := fun m : ℕ => (qExpansion 1 F).coeff m
    a 1 = 1 ∧
    (∀ i j : ℕ, i.Coprime j → a (i*j) = a i * a j) ∧
    (∀ p : Nat.Primes, p.val ∣ 2*n → ∀ r : ℕ, a (p.val^(r+1)) = 0) ∧
    (∀ p : Nat.Primes, ¬ p.val ∣ 2*n →
      letI : Fact p.val.Prime := ⟨p.property⟩
      let baseTrace : ℤ := (p.val : ℤ) - (Finset.univ.filter
        (fun xy : ZMod p.val × ZMod p.val => xy.2 ^ 2 = xy.1 ^ 3 - xy.1)).card
      a p.val = ((quadraticChar (ZMod p.val) (n : ZMod p.val) * baseTrace : ℤ) : ℂ)) ∧
    (∀ p : Nat.Primes, ¬ p.val ∣ 2*n → ∀ r : ℕ,
      a (p.val^(r+2)) = a p.val * a (p.val^(r+1)) - (p.val : ℂ)*a (p.val^r))

open scoped PowerSeries.WithPiTopology

-- Coates–Wiles for the congruent-number curve with infinitely many rational points.
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 2 →
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite →
    ∀ L : ℂ → ℂ,
    (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.property.ne_zero⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) → L 1 = 0

-- The vanishing implication in Tunnell's central-value formula (Theorem 3).
-- The coefficient is taken in the formal series of the eta product times theta_4.
def H3 : Prop :=
  ∀ n : ℕ, Squarefree n → n % 8 = 2 → ∀ L : ℂ → ℂ,
    (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.property.ne_zero⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) → L 1 = 0 →
    let X : PowerSeries ℤ := PowerSeries.X
    PowerSeries.coeff (n / 2) (X *
      (∏' k : ℕ, (1 - X ^ (8 * (k + 1)))) *
      (∏' k : ℕ, (1 - X ^ (16 * (k + 1)))) *
      (1 + 2 * ∑' k : ℕ, X ^ (4 * (k + 1) ^ 2))) = 0

lemma trace_eq_neg_sum (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) =
      - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x) := by
  let f (x : ZMod p.val) := x^3 - (n : ZMod p.val)^2*x
  have hc : ringChar (ZMod p.val) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have hf (x : ZMod p.val) : ((univ.filter fun y : ZMod p.val => y^2=f x).card : ℤ) =
      quadraticChar (ZMod p.val) (f x) + 1 := by
    simpa using quadraticChar_card_sqrts hc (f x)
  change (p.val : ℤ) - ((univ.filter fun xy : ZMod p.val × ZMod p.val =>
    xy.2^2 = f xy.1).card : ℤ) = - ∑ x : ZMod p.val, quadraticChar (ZMod p.val) (f x)
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [← Finset.card_filter, Nat.cast_sum, hf, Finset.sum_add_distrib]
  simp [ZMod.card]

theorem traceOfFrobenius_twist (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime]
    (hp : p.val ≠ 2) (hn : ¬ p.val ∣ n) :
    ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card) = quadraticChar (ZMod p.val) (n : ZMod p.val) * ((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - ((1 : ℕ) : ZMod p.val)^2 * xy.1)).card) := by
  have hn0 : (n : ZMod p.val) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn
  rw [trace_eq_neg_sum n p hp, trace_eq_neg_sum 1 p hp, mul_neg, neg_inj, Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (n : ZMod p.val) hn0)
    (fun x : ZMod p.val => quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x))]
  apply Finset.sum_congr rfl
  intro x _
  change quadraticChar (ZMod p.val) (((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x)) = _
  rw [show ((n : ZMod p.val)*x)^3 - (n : ZMod p.val)^2*((n : ZMod p.val)*x) =
    (n : ZMod p.val)^2 * ((n : ZMod p.val)*(x^3-x)) by ring, map_mul, quadraticChar_sq_one' hn0]
  simp [map_mul]

theorem entire_of_cuspform (localFactor : ℝ → Nat.Primes → ℂ) {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] (hwidth : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2)
    (hfirst : (qExpansion 1 F).coeff 1 = 1)
    (hmul : ∀ {i j : ℕ}, i.Coprime j → (qExpansion 1 F).coeff (i*j) =
      (qExpansion 1 F).coeff i * (qExpansion 1 F).coeff j)
    (hlocal : ∀ (p : Nat.Primes) (s : ℝ), 2 < s →
      HasSum (fun e : ℕ => (qExpansion 1 F).coeff (p.val ^ e) /
        ((p.val ^ e : ℕ) : ℂ) ^ (s : ℂ)) (localFactor s p)) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s → HasProd (localFactor s) (L s) := by
  let L := ModularForm.L (by decide : (0:ℤ) < 2) F
  have hL : AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s → HasProd (localFactor s) (L s) := by
    refine ⟨fun z _ => (CuspForm.differentiable_L (by decide : (0:ℤ) < 2) F).analyticAt z, ?_⟩
    intro s hs
    let term (m : ℕ) := (qExpansion 1 F).coeff m / (m : ℂ) ^ (s : ℂ)
    have hsum : HasSum term (L s) := by
      have h := CuspForm.hasSum_L (by decide : (0:ℤ) < 2) F (s := (s:ℂ))
        (by norm_num; linarith)
      simpa only [hwidth, Complex.ofReal_one, Complex.one_cpow, one_mul, term, L] using h
    have h1 : term 1 = 1 := by simp [term, hfirst]
    have h0 : term 0 = 0 := by
      have hne : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
      simp [term, Complex.zero_cpow hne]
    have hcop {i j : ℕ} (h : i.Coprime j) : term (i * j) = term i * term j := by
      simp only [term, hmul h, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, div_mul_div_comm]
    have hprod := EulerProduct.eulerProduct_hasProd h1 (fun {_ _} h => hcop h)
      hsum.summable.norm h0
    have hloc (p : Nat.Primes) : (∑' e : ℕ, term (p.val ^ e)) = localFactor s p :=
      (hlocal p s hs).tsum_eq
    simpa only [hloc, hsum.tsum_eq] using hprod
  exact ⟨L, hL⟩

lemma weight_prime_power (p : Nat.Primes) (s : ℝ) (k : ℕ) (a : ℂ) :
    a / ((p.val ^ k : ℕ) : ℂ) ^ (s : ℂ) = a * ((p.val : ℂ) ^ (-(s : ℂ))) ^ k := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
      Complex.cpow_neg, inv_pow, div_eq_mul_inv]

theorem tsum_of_euler_recurrence (c : ℕ → ℂ) (A B : ℂ) (hs : Summable c)
    (h0 : c 0 = 1) (h1 : c 1 = A)
    (hr : ∀ r, c (r + 2) = A * c (r + 1) - B * c r) :
    HasSum c ((1 - A + B)⁻¹) := by
  let S := ∑' k, c k
  let S1 := ∑' k : ℕ, c (k + 1)
  let S2 := ∑' k : ℕ, c (k + 2)
  have hs1 : Summable (fun k : ℕ => c (k + 1)) := (summable_nat_add_iff 1).mpr hs
  have hS0 : S = 1 + S1 := by simpa only [S, S1, h0] using hs.tsum_eq_zero_add
  have hS1 : S1 = A + S2 := by simpa only [S1, S2, h1] using hs1.tsum_eq_zero_add
  have hS2 : S2 = A * S1 - B * S := by
    dsimp only [S2, S1, S]
    simp_rw [hr]
    rw [Summable.tsum_sub (hs1.mul_left A) (hs.mul_left B), tsum_mul_left, tsum_mul_left]
  have heq : (1 - A + B) * S = 1 := by
    linear_combination (1 - A) * hS0 + hS1 + hS2
  have hne : 1 - A + B ≠ 0 := by
    intro hz
    simp [hz] at heq
  have hS : S = (1 - A + B)⁻¹ := by
    field_simp [hne]
    simpa [mul_comm] using heq
  exact hS ▸ hs.hasSum

theorem entire_of_hecke_recurrences
    (n : ℕ) (trace : Nat.Primes → ℤ) {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.IsArithmetic] (hwidth : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2)
    (hfirst : (qExpansion 1 F).coeff 1 = 1)
    (hmul : ∀ {i j : ℕ}, i.Coprime j → (qExpansion 1 F).coeff (i*j) =
      (qExpansion 1 F).coeff i * (qExpansion 1 F).coeff j)
    (hbad : ∀ p : Nat.Primes, p.val ∣ 2*n → ∀ r : ℕ,
       (qExpansion 1 F).coeff (p.val ^ (r+1)) = 0)
    (htrace : ∀ p : Nat.Primes, ¬ p.val ∣ 2*n →
       (qExpansion 1 F).coeff p.val = (trace p : ℂ))
    (hgood : ∀ p : Nat.Primes, ¬ p.val ∣ 2*n → ∀ r : ℕ,
       (qExpansion 1 F).coeff (p.val ^ (r+2)) =
         (trace p : ℂ) * (qExpansion 1 F).coeff (p.val ^ (r+1)) -
         (p.val : ℂ) * (qExpansion 1 F).coeff (p.val ^ r)) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s → HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - ((trace p : ℤ) : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s) := by
  apply entire_of_cuspform _ hwidth F hfirst (fun h => hmul h)
  intro p s hs
  let a (m : ℕ) := (qExpansion 1 F).coeff m
  let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
  let c (k : ℕ) := a (p.val^k) * T^k
  have h0 : c 0 = 1 := by simp [c, a, hfirst]
  have hw (e : ℕ) := weight_prime_power p s e (a (p.val^e))
  change HasSum (fun e : ℕ => a (p.val^e) / ((p.val ^ e : ℕ) : ℂ) ^ (s : ℂ)) _
  simp_rw [hw]
  change HasSum c _
  by_cases hp : p.val ∣ 2*n
  · simp only [if_pos hp]
    have hcz : ∀ i ≠ 0, c i = 0 := by
      rintro (_ | k) hk
      · exact (hk rfl).elim
      · simp [c, a, hbad p hp k]
    simpa only [h0] using hasSum_single (0 : ℕ) hcz
  · simp only [if_neg hp]
    change HasSum c ((1 - (trace p : ℂ) * T + (p.val : ℂ)*T^2)⁻¹)
    have hsall := CuspForm.hasSum_L (by decide : (0:ℤ) < 2) F (s := (s:ℂ))
      (by norm_num; linarith)
    rw [hwidth] at hsall
    have hsub := hsall.summable.norm.comp_injective (Nat.pow_right_injective p.property.one_lt)
    have hsum : Summable c := by
      apply Summable.of_norm
      change Summable (fun k : ℕ => ‖a (p.val^k) / ((p.val^k : ℕ) : ℂ) ^ (s : ℂ)‖) at hsub
      simpa only [hw] using hsub
    apply tsum_of_euler_recurrence c ((trace p : ℂ)*T) ((p.val : ℂ)*T^2) hsum h0
    · simp [c,a,htrace p hp]
    · intro r
      dsimp only [c, a]
      rw [hgood p hp r, pow_add T r 2, pow_add T r 1, pow_one]
      ring

theorem entire_of_modularity (h : H1) (n : ℕ) (hsq : Squarefree n) (hmod : n % 8 = 2) :
    ∃ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.property.ne_zero⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) := by
  obtain ⟨Γ, hΓ, hwidth, F, hfirst, hmul, hbad, htrace, hgood⟩ := h n hsq hmod
  letI : Γ.IsArithmetic := hΓ
  let trace (p : Nat.Primes) : ℤ := (letI : NeZero p.val := ⟨p.property.ne_zero⟩
      (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card)
  have ha (p : Nat.Primes) (hp : ¬ p.val ∣ 2*n) :
      (qExpansion 1 F).coeff p.val = (trace p : ℂ) := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    have hp2 : p.val ≠ 2 := by
      intro e
      exact hp (e ▸ dvd_mul_right 2 n)
    have hpn : ¬ p.val ∣ n := fun hd => hp (dvd_mul_of_dvd_right hd 2)
    have ht := traceOfFrobenius_twist n p hp2 hpn
    apply (htrace p hp).trans
    exact congrArg (fun z : ℤ => (z : ℂ)) (by simpa [trace] using ht.symm)
  apply entire_of_hecke_recurrences n trace hwidth F hfirst (fun {i j} hij => hmul i j hij) hbad ha
  intro p hp r
  simpa only [← ha p hp] using hgood p hp r

theorem exists_point_of_congruent (n : ℕ) (hn : n ≠ 0) (h : congruentNumber n) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  obtain ⟨a, b, c, htri, harea⟩ := h
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have ha : a ≠ 0 := by
    intro hz
    apply hnq
    simpa [hz] using harea
  let x := a * (a + c) / 2
  have hx : x ^ 2 - a ^ 2 * x = (n : ℚ) ^ 2 := by
    dsimp [x]
    rw [harea]
    linear_combination -(a ^ 2 / 4) * htri
  have hx0 : x ≠ 0 := by
    intro hz
    have : (n : ℚ) ^ 2 = 0 := by simpa [hz] using hx.symm
    exact (pow_ne_zero 2 hnq) this
  refine ⟨x, a * x, mul_ne_zero ha hx0, ?_⟩
  linear_combination -x * hx

-- Doubling produces a second rational point with a square x-coordinate.
theorem double_point {n x y : ℚ} (hn : n ≠ 0) (hy : y ≠ 0)
    (h : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    ∃ y' : ℚ, y' ^ 2 = (((x ^ 2 + n ^ 2) / (2 * y)) ^ 2) ^ 3 -
      n ^ 2 * ((x ^ 2 + n ^ 2) / (2 * y)) ^ 2 := by
  let s := (3 * x ^ 2 - n ^ 2) / (2 * y)
  let z := ((x ^ 2 + n ^ 2) / (2 * y)) ^ 2
  have hs : 2 * s * y = 3 * x ^ 2 - n ^ 2 := by
    dsimp [s]
    field_simp
  have hz : s ^ 2 - 2 * x = z := by
    dsimp [s, z]
    field_simp
    linear_combination -(8 * x) * h
  refine ⟨s * (x - z) - y, ?_⟩
  change (s * (x - z) - y) ^ 2 = z ^ 3 - n ^ 2 * z
  linear_combination (z - x) ^ 2 * hz + (z - x) * hs + h

theorem infinite_of_descent (n : ℚ)
    (hstart : ∃ x y : ℚ, y^2 = x^3 - n^2*x ∧ padicValRat 2 x < 0)
    (hstep : ∀ x y : ℚ, y^2 = x^3 - n^2*x → padicValRat 2 x < 0 →
      ∃ x' y' : ℚ, y'^2 = x'^3 - n^2*x' ∧ padicValRat 2 x' < padicValRat 2 x) :
    {p : ℚ × ℚ | p.2^2 = p.1^3 - n^2*p.1}.Infinite := by
  intro hfin
  obtain ⟨x, y, hxy, hneg⟩ := hstart
  obtain ⟨⟨u, v⟩, huv, hmin⟩ := Set.exists_min_image _ (fun p : ℚ × ℚ => padicValRat 2 p.1)
    hfin ⟨(x, y), hxy⟩
  have hu : padicValRat 2 u < 0 := lt_of_le_of_lt (hmin (x, y) hxy) hneg
  obtain ⟨u', v', heq, hlt⟩ := hstep u v huv hu
  exact (not_lt_of_ge (hmin (u', v') heq)) hlt

lemma parameter_val {n : ℕ} (hn : n % 8 = 2) : padicValRat 2 (n : ℚ) = 1 := by
  have hm : n = 2 * (n/2) := by omega
  have hu : ¬ 2 ∣ n/2 := by omega
  have he : padicValNat 2 (n/2) = 0 := padicValNat.eq_zero_of_not_dvd hu
  rw [padicValRat.of_nat]
  nth_rw 1 [hm]
  rw [padicValNat.mul (by decide) (by omega), he]
  norm_num [padicValNat_self]

lemma y_ne_zero {n x y : ℚ} (hn : padicValRat 2 n = 1)
    (hx : x ≠ 0) (hv : padicValRat 2 x ≠ 1) (h : y^2 = x^3 - n^2*x) : y ≠ 0 := by
  intro he
  have hprod : (x^2 - n^2)*x = 0 := by rw [he] at h; nlinarith only [h]
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hx)
  have hval := congrArg (padicValRat 2) heq
  simp only [padicValRat.pow, Nat.cast_ofNat, hn] at hval
  omega

lemma double_val {n x y : ℚ} (hn : padicValRat 2 n = 1) (hx : padicValRat 2 x ≠ 1)
    (hy : y ≠ 0) (h : y^2 = x^3 - n^2*x) :
    padicValRat 2 (((x^2+n^2)/(2*y))^2) =
      min (2*padicValRat 2 x) 2 - 2 - padicValRat 2 x := by
  have hn0 : n ≠ 0 := by intro e; simp [e] at hn
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h
    contradiction
  have hsum : x^2+n^2 ≠ 0 := by positivity
  have hy2 : y^2 = x*(x^2-n^2) := by linear_combination h
  have hsub : x^2-n^2 ≠ 0 := by
    intro he
    rw [he, mul_zero] at hy2
    exact pow_ne_zero 2 hy hy2
  have hva : padicValRat 2 (x^2+n^2) = min (2*padicValRat 2 x) 2 := by
    rw [padicValRat.add_eq_min hsum (pow_ne_zero 2 hx0) (pow_ne_zero 2 hn0)]
    · simp [hn]
    · simp [hn]; omega
  have hvb : padicValRat 2 (x^2-n^2) = min (2*padicValRat 2 x) 2 := by
    rw [sub_eq_add_neg] at hsub ⊢
    rw [padicValRat.add_eq_min hsub (pow_ne_zero 2 hx0) (neg_ne_zero.mpr (pow_ne_zero 2 hn0))]
    · simp [hn]
    · simp [hn]; omega
  have htwo : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (by decide : 1 < 2)
  have hyval := congrArg (padicValRat 2) hy2
  rw [padicValRat.pow, padicValRat.mul hx0 hsub, hvb] at hyval
  rw [padicValRat.pow, padicValRat.div hsum (mul_ne_zero (by norm_num) hy), hva,
    padicValRat.mul (by norm_num) hy, htwo]
  norm_num at hyval ⊢
  omega

-- Once the x-coordinate has negative valuation, doubling decreases it strictly.
theorem infinite_of_point {n : ℕ} (hn : n % 8 = 2)
    (hpoint : ∃ x y : ℚ, y ≠ 0 ∧ y^2 = x^3 - (n : ℚ)^2*x) :
    {p : ℚ × ℚ | p.2^2 = p.1^3 - (n : ℚ)^2*p.1}.Infinite := by
  have hvn := parameter_val hn
  have hn0 : (n : ℚ) ≠ 0 := by intro h; simp [h] at hvn
  apply infinite_of_descent
  · obtain ⟨x, y, hy, h⟩ := hpoint
    let t := (x^2 + (n : ℚ)^2) / (2*y)
    have ht : t ≠ 0 := div_ne_zero (by positivity) (mul_ne_zero (by norm_num) hy)
    obtain ⟨v, hv⟩ := double_point hn0 hy h
    change v^2 = (t^2)^3 - (n : ℚ)^2 * (t^2) at hv
    have hvt : padicValRat 2 (t^2) ≠ 1 := by rw [padicValRat.pow]; omega
    have hv0 := y_ne_zero hvn (pow_ne_zero 2 ht) hvt hv
    obtain ⟨w, hw⟩ := double_point hn0 hv0 hv
    refine ⟨_, w, hw, ?_⟩
    rw [double_val hvn hvt hv0 hv]
    omega
  · intro x y h hv
    have hx : x ≠ 0 := by intro hz; simp [hz] at hv
    have hy := y_ne_zero hvn hx (by omega) h
    obtain ⟨v, hv'⟩ := double_point hn0 hy h
    refine ⟨_, v, hv', ?_⟩
    rw [double_val hvn (by omega) hy h]
    omega

lemma residues_of_even_squarefree {n : ℕ} (hsq : Squarefree n) (hev : Even n) :
    n % 8 = 2 ∨ n % 8 = 6 := by
  have h4 : ¬ 4 ∣ n := Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two
  obtain ⟨k, hk⟩ := hev
  omega

lemma no_representation {n : ℕ} (hn : n % 8 = 6) (t y : ℤ) :
    (n : ℤ) ≠ 8 * t + 2 * y ^ 2 := by
  intro h
  have hn' : (n : ℤ) % 8 = 6 := by exact_mod_cast hn
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd y <;> ring_nf at h <;> omega

lemma counts_vanish {n : ℕ} (hn : n % 8 = 6) : C n = ∅ ∧ D n = ∅ := by
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y, z⟩ h
    change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2 at h
    apply no_representation hn (x ^ 2 + 8 * z ^ 2) y
    linarith
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y, z⟩ h
    change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2 at h
    apply no_representation hn (x ^ 2 + 2 * z ^ 2) y
    linarith

theorem balance_of_six_mod_eight {n : ℕ} (hn : n % 8 = 6) :
    2 * (C n).ncard = (D n).ncard := by
  obtain ⟨hC, hD⟩ := counts_vanish hn
  simp [hC, hD]

lemma finite_D (n : ℕ) : (D n).Finite := by
  let box := Set.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
  have hbox : box.Finite := Set.finite_Icc _ _
  apply (hbox.prod (hbox.prod hbox)).subset
  rintro ⟨x, y, z⟩ h
  change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2 at h
  have hbound (v : ℤ) (hv : v ^ 2 ≤ (n : ℤ)) : v ∈ box := by
    constructor <;> nlinarith [sq_nonneg (v - 1), sq_nonneg (v + 1), sq_nonneg v]
  apply And.intro (hbound x ?_) (And.intro (hbound y ?_) (hbound z ?_)) <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

theorem ncard_C_eq_even (n : ℕ) :
    (C n).ncard = {p ∈ D n | Even p.2.2}.ncard := by
  apply Set.ncard_congr (fun p _ => (p.1, p.2.1, p.2.2 + p.2.2))
  · rintro ⟨x, y, z⟩ hp
    change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 64 * z ^ 2 at hp
    constructor
    · change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * (z + z) ^ 2
      linear_combination hp
    · exact ⟨z, rfl⟩
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1, by omega⟩
  · rintro ⟨x, y, z⟩ ⟨hp, w, hw⟩
    change z = w + w at hw
    subst z
    refine ⟨(x, y, w), ?_, rfl⟩
    change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * (w + w) ^ 2 at hp
    change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 64 * w ^ 2
    linear_combination hp

theorem parity_difference (n : ℕ) (hf : (D n).Finite) :
    2 * ((C n).ncard : ℤ) - (D n).ncard =
      ({p ∈ D n | Even p.2.2}.ncard : ℤ) - {p ∈ D n | Odd p.2.2}.ncard := by
  let e := {p ∈ D n | Even p.2.2}
  let o := {p ∈ D n | Odd p.2.2}
  have he : e ⊆ D n := fun _ h => h.1
  have ho : o ⊆ D n := fun _ h => h.1
  have hdis : Disjoint e o := Set.disjoint_left.mpr fun _ h g =>
    (Int.not_even_iff_odd.mpr g.2) h.2
  have hun : e ∪ o = D n := by
    apply Set.Subset.antisymm (Set.union_subset he ho)
    intro p hp
    rcases Int.even_or_odd p.2.2 with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have h := Set.ncard_union_eq hdis (hf.subset he) (hf.subset ho)
  rw [hun] at h
  change 2 * ((C n).ncard : ℤ) - (D n).ncard = (e.ncard : ℤ) - o.ncard
  have hc : (C n).ncard = e.ncard := ncard_C_eq_even n
  omega

lemma y_residues {n : ℕ} (hn : n % 8 = 2) {x y z : ℤ} (h : (x, y, z) ∈ D n) :
    y % 4 = 1 ∨ y % 4 = 3 := by
  change (n : ℤ) = 8 * x ^ 2 + 2 * y ^ 2 + 16 * z ^ 2 at h
  have hn' : (n : ℤ) % 8 = 2 := by exact_mod_cast hn
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd y
  · ring_nf at h
    omega
  · omega

lemma sign_pairing {n : ℕ} (hn : n % 8 = 2) (hfin : (D n).Finite) (P : ℤ → Prop) :
    {u ∈ D n | P u.2.2}.ncard =
      2 * {u ∈ D n | P u.2.2 ∧ u.2.1 % 4 = 1}.ncard := by
  let S (r : ℤ) := {u ∈ D n | P u.2.2 ∧ u.2.1 % 4 = r}
  have hunion : {u ∈ D n | P u.2.2} = S 1 ∪ S 3 := by
    ext ⟨x, y, z⟩
    constructor
    · rintro ⟨hd, hp⟩
      rcases y_residues hn hd with h | h
      · exact Or.inl ⟨hd, hp, h⟩
      · exact Or.inr ⟨hd, hp, h⟩
    · rintro (⟨hd, hp, -⟩ | ⟨hd, hp, -⟩) <;> exact ⟨hd, hp⟩
  have hdisj : Disjoint (S 1) (S 3) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨-, -, h⟩ ⟨-, -, h'⟩
    omega
  have hcard : (S 3).ncard = (S 1).ncard := by
    refine Set.ncard_congr (fun u _ ↦ (u.1, -u.2.1, u.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hd, hp, hr⟩
      exact ⟨by simpa [D] using hd, hp, by dsimp at hr ⊢; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ heq
      simpa using heq
    · rintro ⟨x, y, z⟩ ⟨hd, hp, hr⟩
      refine ⟨(x, -y, z), ⟨by simpa [D] using hd, hp, ?_⟩, by simp⟩
      dsimp at hr ⊢
      omega
  change _ = 2 * (S 1).ncard
  rw [hunion, Set.ncard_union_eq hdisj (hfin.subset (Set.sep_subset _ _))
    (hfin.subset (Set.sep_subset _ _)), hcard, two_mul]

-- Pair the residue-zero terms via the norm-preserving rational reflection.
lemma reflect_zero {a z : ℤ} (ha : a % 2 = 1) (hr : (a + 2*z) % 3 = 0) :
    let b := (-a - 8*z) / 3
    let w := (z - a) / 3
    b^2 + 8*w^2 = a^2 + 8*z^2 ∧
    (b + 2*w) % 3 = 0 ∧ w % 2 = 1 - z % 2 ∧
    (-b - 8*w) / 3 = a ∧ (w - b) / 3 = z := by
  dsimp only
  have h₁ : 3 * ((-a-8*z)/3) = -a-8*z := by omega
  have h₂ : 3 * ((z-a)/3) = z-a := by omega
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  generalize (-a-8*z)/3 = b at h₁ ⊢
  generalize (z-a)/3 = w at h₂ ⊢
  nlinarith only [congrArg (fun a : ℤ => a^2) h₁, congrArg (fun a : ℤ => a^2) h₂]

lemma reflection_card {n : ℕ} (hn : n % 8 = 2) :
    {u ∈ D n | Even u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 0}.ncard = {u ∈ D n | Odd u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 0}.ncard := by
  let f (u : ℤ × ℤ × ℤ) := (u.1, (-u.2.1 - 8*u.2.2) / 3, (u.2.2 - u.2.1) / 3)
  have works {x y z : ℤ} (hD : (x,y,z) ∈ D n) (hr : (y+2*z)%3=0) :
      f (x,y,z) ∈ D n ∧ ((f (x,y,z)).2.1 + 2*(f (x,y,z)).2.2) % 3 = 0 ∧
      (f (x,y,z)).2.2 % 2 = 1 - z%2 ∧ f (f (x,y,z)) = (x,y,z) := by
    have hyo := y_residues hn hD
    obtain ⟨hq,hres,hpar,hi,hj⟩ := reflect_zero (a := y) (z := z) (by omega) hr
    refine ⟨?_,hres,hpar,?_⟩
    · change (n:ℤ) = 8*x^2 + 2*y^2 + 16*z^2 at hD
      change (n:ℤ) = 8*x^2 + 2*((-y-8*z)/3)^2 + 16*((z-y)/3)^2
      linarith
    · simp [f, hi, hj]
  refine Set.ncard_congr (fun u _ => f u) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ ⟨hd, hp, hr⟩
    obtain ⟨hd', hr', hp', -⟩ := works hd hr
    refine ⟨hd', ?_, hr'⟩
    rw [Int.odd_iff]
    change Even z at hp
    rw [Int.even_iff] at hp
    omega
  · rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ ⟨hd,-,hr⟩ ⟨hd',-,hr'⟩ h
    simpa only [(works hd hr).2.2.2,(works hd' hr').2.2.2] using congrArg f h
  · rintro ⟨x,y,z⟩ ⟨hd,hp,hr⟩
    obtain ⟨hd',hr',hp',hi⟩ := works hd hr
    refine ⟨f (x,y,z), ⟨hd',?_,hr'⟩,hi⟩
    rw [Int.even_iff]
    change Odd z at hp
    rw [Int.odd_iff] at hp
    omega

lemma residue_partition (n : ℕ) (P : ℤ → Prop) (hP : ∀ z, P (-z) ↔ P z) :
    {u ∈ D n | P u.2.2}.ncard =
      {u ∈ D n | P u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 0}.ncard + 2 * {u ∈ D n | P u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 2}.ncard := by
  let S (r : ℤ) := {u ∈ D n | P u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = r}
  have hun : {u ∈ D n | P u.2.2} = S 0 ∪ S 1 ∪ S 2 := by
    ext u
    constructor
    · rintro ⟨hD,hp⟩
      have hr : (u.2.1+2*u.2.2)%3 = 0 ∨ (u.2.1+2*u.2.2)%3 = 1 ∨
          (u.2.1+2*u.2.2)%3 = 2 := by omega
      rcases hr with h | h | h
      · exact Or.inl (Or.inl ⟨hD,hp,h⟩)
      · exact Or.inl (Or.inr ⟨hD,hp,h⟩)
      · exact Or.inr ⟨hD,hp,h⟩
    · rintro ((⟨hD,hp,-⟩ | ⟨hD,hp,-⟩) | ⟨hD,hp,-⟩) <;> exact ⟨hD,hp⟩
  have hdis {i j : ℤ} (h : i ≠ j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    rintro u ⟨-,-,hi⟩ ⟨-,-,hj⟩
    exact h (hi.symm.trans hj)
  have hcard : (S 1).ncard = (S 2).ncard := by
    refine Set.ncard_congr (fun u _ => (u.1,-u.2.1,-u.2.2)) ?_ ?_ ?_
    · rintro ⟨x,y,z⟩ ⟨hd,hp,hr⟩
      exact ⟨by simpa [D] using hd, (hP _).mpr hp, by dsimp at hr ⊢; omega⟩
    · rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ _ _ h
      simpa using h
    · rintro ⟨x,y,z⟩ ⟨hd,hp,hr⟩
      exact ⟨(x,-y,-z), ⟨by simpa [D] using hd, (hP _).mpr hp, by dsimp at hr ⊢; omega⟩, by simp⟩
  have hf (r : ℤ) : (S r).Finite := (finite_D n).subset (Set.sep_subset _ _)
  change _ = (S 0).ncard + 2*(S 2).ncard
  have hu2 : Disjoint (S 0 ∪ S 1) (S 2) :=
    (hdis (by decide : (0:ℤ) ≠ 2)).sup_left (hdis (by decide : (1:ℤ) ≠ 2))
  rw [hun, Set.ncard_union_eq hu2 ((hf 0).union (hf 1)) (hf 2),
      Set.ncard_union_eq (hdis (by decide : (0:ℤ) ≠ 1)) (hf 0) (hf 1), hcard]
  omega

theorem signed_mod_four_eq_mod_three {n : ℕ} (hn : n % 8 = 2) :
    ({u ∈ D n | Even u.2.2 ∧ u.2.1 % 4 = 1}.ncard : ℤ) -
      {u ∈ D n | Odd u.2.2 ∧ u.2.1 % 4 = 1}.ncard =
    ({u ∈ D n | Even u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 2}.ncard : ℤ) - {u ∈ D n | Odd u.2.2 ∧ (u.2.1 + 2 * u.2.2) % 3 = 2}.ncard := by
  have h4e := sign_pairing hn (finite_D n) Even
  have h4o := sign_pairing hn (finite_D n) Odd
  have h3e := residue_partition n Even (by simp)
  have h3o := residue_partition n Odd (by simp)
  have h0 := reflection_card hn
  omega

-- Identify the formal q-series coefficient with its finite truncation.
namespace FourierSeries


open PowerSeries PowerSeries.WithPiTopology Filter Finset
open scoped Topology

lemma order_tendsto (f : ℕ → ℕ) (hf : ∀ k, k < f k) :
    Tendsto (fun k => ((X : ℤ⟦X⟧) ^ f k).order) atTop (𝓝 ⊤) := by
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr
  intro n
  filter_upwards [eventually_ge_atTop n] with k hk
  rw [order_X_pow]
  exact_mod_cast lt_of_le_of_lt hk (hf k)

lemma coeff_tprod_high (f : ℕ → ℕ) (hf : ∀ k, k < f k) {m d : ℕ} (hm : m ≤ d) :
    coeff m (∏ k ∈ range d, (1 - (X : ℤ⟦X⟧) ^ f k)) =
      coeff m (∏' k, (1 - (X : ℤ⟦X⟧) ^ f k)) := by
  have hmul : Multipliable (fun k => 1 - (X : ℤ⟦X⟧) ^ f k) := by
    simp only [sub_eq_add_neg]
    apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
    simpa only [order_neg] using order_tendsto f hf
  have ht := (continuous_coeff ℤ m).continuousAt.tendsto.comp hmul.hasProd
  rw [nhds_discrete] at ht
  obtain ⟨s, hs⟩ := eventually_atTop.mp (tendsto_pure.mp ht)
  specialize hs (range d ∪ s) subset_union_right
  refine Eq.trans ?_ hs
  clear hs
  change _ = coeff m (∏ k ∈ range d ∪ s, (1 - (X : ℤ⟦X⟧) ^ f k))
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [union_insert]
    by_cases h : k ∈ range d ∪ s
    · rw [insert_eq_of_mem h]
      apply ih
    · have hkd : d ≤ k := Nat.le_of_not_gt (fun h' => h (mem_union_left _ (mem_range.mpr h')))
      have hkm : ¬ f k ≤ m := by have := hf k; omega
      rw [prod_insert h, mul_comm, mul_sub, mul_one, map_sub, coeff_mul_X_pow', if_neg hkm,
        sub_zero]
      apply ih

lemma coeff_tsum_high (f : ℕ → ℕ) (hf : ∀ k, k < f k) {m d : ℕ} (hm : m ≤ d) :
    coeff m (∑ k ∈ range d, (X : ℤ⟦X⟧) ^ f k) =
      coeff m (∑' k, (X : ℤ⟦X⟧) ^ f k) := by
  have hsum := summable_of_tendsto_order_atTop_nhds_top ℤ (order_tendsto f hf)
  have ht := (continuous_coeff ℤ m).continuousAt.tendsto.comp hsum.hasSum
  rw [nhds_discrete] at ht
  obtain ⟨s, hs⟩ := eventually_atTop.mp (tendsto_pure.mp ht)
  specialize hs (range d ∪ s) subset_union_right
  refine Eq.trans ?_ hs
  clear hs
  change _ = coeff m (∑ k ∈ range d ∪ s, (X : ℤ⟦X⟧) ^ f k)
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [union_insert]
    by_cases h : k ∈ range d ∪ s
    · rw [insert_eq_of_mem h]
      apply ih
    · have hkd : d ≤ k := Nat.le_of_not_gt (fun h' => h (mem_union_left _ (mem_range.mpr h')))
      have hkm : m ≠ f k := by have := hf k; omega
      rw [sum_insert h, map_add, coeff_X_pow, if_neg hkm, zero_add]
      apply ih

lemma mul_coeff_congr {p q p' q' : ℤ⟦X⟧} {d : ℕ}
    (hp : ∀ m ≤ d, coeff m p = coeff m p') (hq : ∀ m ≤ d, coeff m q = coeff m q') :
    ∀ m ≤ d, coeff m (p * q) = coeff m (p' * q') := by
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1 + t.2 = m := mem_antidiagonal.mp ht
  rw [hp t.1 (by omega), hq t.2 (by omega)]

theorem finite_eq_infinite (d : ℕ) :
    let X : Polynomial ℤ := Polynomial.X
    let eta := X * ∏ k ∈ Icc 1 d, ((1 - X ^ (8 * k)) * (1 - X ^ (16 * k)))
    let theta := 1 + 2 * ∑ k ∈ Icc 1 d, X ^ (4 * k ^ 2)
    (eta * theta).coeff d =
      coeff d ((PowerSeries.X : ℤ⟦X⟧) *
        (∏' k : ℕ, (1 - PowerSeries.X ^ (8 * (k + 1)))) *
        (∏' k : ℕ, (1 - PowerSeries.X ^ (16 * (k + 1)))) *
        (1 + 2 * ∑' k : ℕ, PowerSeries.X ^ (4 * (k + 1) ^ 2))) := by
  dsimp only
  have hI : Icc 1 d = Ico 1 (d + 1) := by ext k; simp
  rw [hI, Finset.prod_mul_distrib, Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range,
    Finset.sum_Ico_eq_sum_range, ← mul_assoc, ← Polynomial.coeff_coe]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_mul, map_prod, map_sub, map_one, map_pow, map_add, map_sum, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Nat.add_one_sub_one, add_comm 1]
  apply mul_coeff_congr _ _ d le_rfl
  · apply mul_coeff_congr
    · apply mul_coeff_congr
      · exact fun _ _ => rfl
      · exact fun m hm => coeff_tprod_high (fun k => 8 * (k+1)) (by intro k; omega) hm
    · exact fun m hm => coeff_tprod_high (fun k => 16 * (k+1)) (by intro k; omega) hm
  · intro m hm
    rw [map_add, map_add]
    congr 1
    apply mul_coeff_congr (fun _ _ => rfl) _ m hm
    exact fun k hk => coeff_tsum_high (fun j => 4 * (j+1)^2)
      (by intro j; nlinarith [Nat.zero_le (j*j)]) hk

end FourierSeries

-- Expand each finite Euler product through the coefficient under consideration.
open Finset Polynomial

lemma coeff_union_range {m d : ℕ} (hmd : m ≤ d) (s : Finset ℕ) :
    (∏ k ∈ range d ∪ s, (1 - (X : ℤ[X]) ^ (k + 1))).coeff m =
      (∏ k ∈ range d, (1 - (X : ℤ[X]) ^ (k + 1))).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.union_insert]
    by_cases h : k ∈ range d ∪ s
    · simpa [Finset.insert_eq_of_mem h] using ih
    · have hkm : ¬ k + 1 ≤ m := by
        have hkd : k ∉ range d := fun h' => h (Finset.mem_union_left _ h')
        simp only [mem_range, not_lt] at hkd
        omega
      rw [Finset.prod_insert h, mul_comm, mul_sub, mul_one, Polynomial.coeff_sub,
        Polynomial.coeff_mul_X_pow', if_neg hkm, sub_zero, ih]

lemma euler_coeff {m d : ℕ} (hmd : m ≤ d) :
    (∏ k ∈ range d, (1 - (X : ℤ[X]) ^ (k + 1))).coeff m =
      (PowerSeries.pentagonalSeries ℤ).coeff m := by
  obtain ⟨t, ht⟩ := Filter.eventually_atTop.1
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ m)
  specialize ht (range d ∪ t) (Finset.subset_union_right)
  rw [← coeff_union_range hmd t, ← Polynomial.coeff_coe]
  convert ht using 2
  change Polynomial.coeToPowerSeries.ringHom (∏ k ∈ range d ∪ t, (1 - (X : ℤ[X]) ^ (k + 1))) = _
  rw [map_prod]
  simp

lemma mem_box_of_pentagonal_le {i : ℤ} {d : ℕ} (hi : pentagonal i ≤ d) :
    i ∈ Icc (-(d : ℤ)) (d : ℤ) := by
  have hp := two_mul_natCast_pentagonal i
  have h : (pentagonal i : ℤ) ≤ d := by exact_mod_cast hi
  rw [mem_Icc]
  rcases le_or_gt 1 i with hpos | hneg
  · have hmul : 0 ≤ i * (i - 1) := mul_nonneg (by omega) (by omega)
    constructor <;> nlinarith
  · have hmul : 0 ≤ i * (i + 1) := by
      by_cases hi : i = 0
      · simp [hi]
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    constructor <;> nlinarith [sq_nonneg i]

lemma base_coeff {d m : ℕ} (hm : m ≤ d) :
    (∏ k ∈ Icc 1 d, (1 - (X : ℤ[X]) ^ k)).coeff m =
    (∑ i ∈ Icc (-(d : ℤ)) (d : ℤ), monomial (pentagonal i) (Int.negOnePow i : ℤ)).coeff m := by
  have hI : Icc 1 d = Ico 1 (d + 1) := by ext k; simp
  rw [hI, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_one_sub_one, add_comm 1]
  rw [euler_coeff hm, Polynomial.finsetSum_coeff]
  by_cases h : ∃ i, pentagonal i = m
  · obtain ⟨i, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, Finset.sum_eq_single i]
    · simp only [coeff_monomial, if_true, Int.cast_id]
    · intro j hj hji
      simp [coeff_monomial, hji]
    · exact fun hi => False.elim (hi (mem_box_of_pentagonal_le hm))
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have he : pentagonal i ≠ m := fun he => h ⟨i, he⟩
    simp [coeff_monomial, he]

theorem dilated_coeff {a d m : ℕ} (ha : 0 < a) (hm : m ≤ d) :
    (∏ k ∈ Icc 1 d, (1 - (X : ℤ[X]) ^ (a * k))).coeff m =
    (∑ i ∈ Icc (-(d : ℤ)) (d : ℤ), monomial (a * pentagonal i) (Int.negOnePow i : ℤ)).coeff m := by
  have h := base_coeff (le_trans (Nat.div_le_self m a) hm)
  have eqn : (expand ℤ a (∏ k ∈ Icc 1 d, (1 - (X : ℤ[X]) ^ k))).coeff m =
      (expand ℤ a (∑ i ∈ Icc (-(d : ℤ)) (d : ℤ),
        monomial (pentagonal i) (Int.negOnePow i : ℤ))).coeff m := by
    simp only [coeff_expand ha, h]
  simpa only [map_prod, map_sub, map_one, map_pow, expand_X, ← pow_mul, map_sum,
    expand_monomial, Nat.mul_comm] using eqn

lemma theta_as_sum (d : ℕ) :
    (1 + 2 * ∑ k ∈ Icc 1 d, (X : ℤ[X]) ^ (4 * k ^ 2)) =
      ∑ x ∈ Icc (-(d : ℤ)) d, monomial (4 * x.natAbs ^ 2) (1 : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ d + 1), Nat.cast_succ,
      sum_Icc_succ_eq_add_endpoints, mul_add, ← add_assoc, ih]
    have hpos : ((d : ℤ) + 1).natAbs = d + 1 := rfl
    have hneg : (-((d : ℤ) + 1)).natAbs = d + 1 := by rw [Int.natAbs_neg, hpos]
    rw [hpos, hneg]
    simp only [X_pow_eq_monomial, two_mul]
    abel

lemma coeff_mul_agree {d : ℕ} {p q r s : ℤ[X]}
    (hp : ∀ m ≤ d, p.coeff m = r.coeff m)
    (hq : ∀ m ≤ d, q.coeff m = s.coeff m) (m : ℕ) (hm : m ≤ d) :
    (p*q).coeff m = (r*s).coeff m := by
  simp only [coeff_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have h : i + j = m := mem_antidiagonal.mp hij
  rw [hp i (by omega), hq j (by omega)]

lemma sum_sign_eq_ncard {α : Type*} (B : Finset α) (P : α → Prop) [DecidablePred P]
    (e : α → ℤ) (hB : ∀ a, P a → a ∈ B) :
    (∑ a ∈ B, if P a then ((e a).negOnePow : ℤ) else 0) =
      ({a | P a ∧ Even (e a)}.ncard : ℤ) - {a | P a ∧ Odd (e a)}.ncard := by
  classical
  have heq (a : α) :
      (if P a then ((e a).negOnePow : ℤ) else 0) =
      (if P a ∧ Even (e a) then 1 else 0) - (if P a ∧ Odd (e a) then 1 else 0) := by
    by_cases h : P a
    · rcases Int.even_or_odd (e a) with hp | hp
      · simp [h, hp, Int.not_odd_iff_even.mpr hp, Int.negOnePow_even _ hp]
      · simp [h, hp, Int.not_even_iff_odd.mpr hp, Int.negOnePow_odd _ hp]
    · simp [h]
  have hc (Q : ℤ → Prop) [DecidablePred Q] :
      {a | P a ∧ Q (e a)} = (↑(B.filter (fun a => P a ∧ Q (e a))) : Set α) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => ⟨hB a h.1, h⟩, And.right⟩
  simp_rw [heq]
  rw [sum_sub_distrib, hc Even, hc Odd]
  simp only [sum_boole, Set.ncard_coe_finset]

theorem coefficient_count (d : ℕ) :
    (((X : ℤ[X]) * ∏ k ∈ Icc 1 d, ((1 - X ^ (8*k)) * (1 - X ^ (16*k)))) *
      (1 + 2 * ∑ k ∈ Icc 1 d, X ^ (4*k^2))).coeff d =
      ({t : ℤ × ℤ × ℤ | 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
        4 * t.2.2.natAbs ^ 2 = d ∧ Even (t.1 + t.2.1)}.ncard : ℤ) -
      {t : ℤ × ℤ × ℤ | 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
        4 * t.2.2.natAbs ^ 2 = d ∧ Odd (t.1 + t.2.1)}.ncard := by
  classical
  let I := Icc (-(d : ℤ)) (d : ℤ)
  let S (a : ℕ) := ∑ i ∈ I, monomial (a * pentagonal i) (i.negOnePow : ℤ)
  let B := I ×ˢ (I ×ˢ I)
  let P (t : ℤ × ℤ × ℤ) := 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
      4 * t.2.2.natAbs ^ 2 = d
  have hB (t : ℤ × ℤ × ℤ) (ht : P t) : t ∈ B := by
    obtain ⟨i,j,x⟩ := t
    change 1 + 8 * pentagonal i + 16 * pentagonal j + 4 * x.natAbs ^ 2 = d at ht
    have hx : x.natAbs ≤ d := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x.natAbs]
    have hx' : x ∈ I := by
      change x ∈ Icc (-(d : ℤ)) (d : ℤ)
      exact mem_Icc.mpr (by rw [← abs_le, ← Int.natCast_natAbs]; exact_mod_cast hx)
    exact mem_product.mpr ⟨mem_box_of_pentagonal_le (by dsimp; omega),
      mem_product.mpr ⟨mem_box_of_pentagonal_le (by dsimp; omega), hx'⟩⟩
  rw [prod_mul_distrib, ← mul_assoc, theta_as_sum]
  have hreplace := coeff_mul_agree
    (coeff_mul_agree (coeff_mul_agree (fun m _ => Eq.refl ((X : ℤ[X]).coeff m))
      (fun m hm => dilated_coeff (a := 8) (by decide) hm))
      (fun m hm => dilated_coeff (a := 16) (by decide) hm))
    (r := ((X : ℤ[X]) * S 8 * S 16))
    (fun m _ => Eq.refl ((∑ x ∈ I, monomial (4 * x.natAbs ^ 2) (1 : ℤ)).coeff m))
    d (le_refl d)
  rw [hreplace, ← sum_sign_eq_ncard B P (fun t => t.1+t.2.1) hB]
  simp only [S, B, P, sum_product, mul_sum, sum_mul, ← monomial_one_one_eq_X,
    monomial_mul_monomial, finsetSum_coeff, coeff_monomial, Int.negOnePow_add, Units.val_mul,
    one_mul, mul_one]
  conv_lhs =>
    arg 2; ext x
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact sum_comm

-- Convert pentagonal indices to ternary representations in one residue class.
lemma quadratic_exponent (i j x : ℤ) :
    ((1 + 8 * pentagonal i + 16 * pentagonal j + 4 * x.natAbs ^ 2 : ℕ) : ℤ) =
      4 * x ^ 2 + (2 * i + 4 * j - 1) ^ 2 + 8 * (j - i) ^ 2 := by
  push_cast
  rw [sq_abs]
  linear_combination 4 * two_mul_natCast_pentagonal i + 8 * two_mul_natCast_pentagonal j

lemma reindex (d : ℕ) (P : ℤ → Prop)
    (hP : ∀ a b : ℤ, a % 2 = b % 2 → (P a ↔ P b)) :
    {u : ℤ × ℤ × ℤ |
      1 + 8 * pentagonal u.1 + 16 * pentagonal u.2.1 + 4 * u.2.2.natAbs ^ 2 = d ∧
      P (u.1 + u.2.1)}.ncard =
    {v : ℤ × ℤ × ℤ |
      4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (d : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2 * v.2.2) % 3 = 2 ∧ P v.2.2}.ncard := by
  refine Set.ncard_congr (fun ⟨i, j, x⟩ _ ↦ (x, 2*i + 4*j - 1, j-i)) ?_ ?_ ?_
  · rintro ⟨i, j, x⟩ ⟨heq, hp⟩
    refine ⟨?_, by dsimp; omega, by dsimp; omega, ?_⟩
    · rw [← quadratic_exponent]
      exact_mod_cast heq
    · exact (hP (i+j) (j-i) (by omega)).mp hp
  · rintro ⟨i, j, x⟩ ⟨i', j', x'⟩ _ _ heq
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨by omega, by omega, heq.1⟩
  · rintro ⟨x, a, z⟩ ⟨heq, hodd, h3, hp⟩
    dsimp at heq hodd h3 hp
    let j := (a + 2*z + 1) / 6
    let i := j - z
    have hA : 2*i + 4*j - 1 = a := by dsimp [i,j]; omega
    have hZ : j-i = z := by dsimp [i]; omega
    refine ⟨(i, j, x), ⟨?_, (hP (i+j) z (by dsimp [i]; omega)).mpr hp⟩, ?_⟩
    · change 1 + 8 * pentagonal i + 16 * pentagonal j + 4 * x.natAbs ^ 2 = d
      apply Int.ofNat_inj.mp
      rw [quadratic_exponent, hA, hZ]
      exact heq
    · exact congrArg (Prod.mk x) (Prod.ext hA hZ)

lemma signed_reindex (d : ℕ) :
    ({u : ℤ × ℤ × ℤ |
      1 + 8 * pentagonal u.1 + 16 * pentagonal u.2.1 + 4 * u.2.2.natAbs ^ 2 = d ∧
      Even (u.1 + u.2.1)}.ncard : ℤ) -
    {u : ℤ × ℤ × ℤ |
      1 + 8 * pentagonal u.1 + 16 * pentagonal u.2.1 + 4 * u.2.2.natAbs ^ 2 = d ∧
      Odd (u.1 + u.2.1)}.ncard =
    ({v : ℤ × ℤ × ℤ |
      4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (d : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2*v.2.2) % 3 = 2 ∧ Even v.2.2}.ncard : ℤ) -
    {v : ℤ × ℤ × ℤ |
      4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (d : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2*v.2.2) % 3 = 2 ∧ Odd v.2.2}.ncard := by
  rw [reindex d Even (by simp only [Int.even_iff]; omega),
    reindex d Odd (by simp only [Int.odd_iff]; omega)]

lemma lattice_set_eq {n : ℕ} (hn : n % 8 = 2) (P : ℤ → Prop) :
    {v : ℤ × ℤ × ℤ |
      4 * v.1 ^ 2 + v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = ((n / 2 : ℕ) : ℤ) ∧
      v.2.1 % 2 = 1 ∧ (v.2.1 + 2*v.2.2) % 3 = 2 ∧ P v.2.2} =
    {v ∈ CongruentNumber.D n | P v.2.2 ∧ (v.2.1 + 2*v.2.2) % 3 = 2} := by
  have htwo : 2 * ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by omega
  ext ⟨x, a, z⟩
  constructor
  · rintro ⟨heq, -, hr, hp⟩
    refine ⟨?_, hp, hr⟩
    change (n : ℤ) = 8*x^2 + 2*a^2 + 16*z^2
    change 4*x^2 + a^2 + 8*z^2 = ((n / 2 : ℕ) : ℤ) at heq
    linarith
  · rintro ⟨hd, hp, hr⟩
    change (n : ℤ) = 8*x^2 + 2*a^2 + 16*z^2 at hd
    refine ⟨?_, ?_, hr, hp⟩
    · change 4*x^2 + a^2 + 8*z^2 = ((n / 2 : ℕ) : ℤ)
      linarith
    · change a % 2 = 1
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Int.even_or_odd a
      · ring_nf at hd
        omega
      · omega

-- Reindex Euler's two pentagonal sums and cancel the residue-zero terms in pairs.
theorem signed_theta_expansion (n : ℕ) (hn : n % 8 = 2) :
    let d := n / 2
    let X : Polynomial ℤ := Polynomial.X
    let eta := X * ∏ k ∈ Finset.Icc 1 d, ((1 - X ^ (8 * k)) * (1 - X ^ (16 * k)))
    let theta := 1 + 2 * ∑ k ∈ Finset.Icc 1 d, X ^ (4 * k ^ 2)
    (eta * theta).coeff d =
      ({u ∈ D n | Even u.2.2 ∧ u.2.1 % 4 = 1}.ncard : ℤ) -
       {u ∈ D n | Odd u.2.2 ∧ u.2.1 % 4 = 1}.ncard := by
  dsimp only
  rw [coefficient_count, signed_reindex, lattice_set_eq hn Even, lattice_set_eq hn Odd]
  exact (signed_mod_four_eq_mod_three hn).symm

-- Direct formula for the two representation counts in the original statement.
lemma counts_from_coefficient_of_two_mod_eight (n : ℕ) (hn : n % 8 = 2) :
    let d := n / 2
    let X : Polynomial ℤ := Polynomial.X
    let eta := X * ∏ k ∈ Finset.Icc 1 d, ((1 - X ^ (8 * k)) * (1 - X ^ (16 * k)))
    let theta := 1 + 2 * ∑ k ∈ Finset.Icc 1 d, X ^ (4 * k ^ 2)
    2 * (eta * theta).coeff d = 2 * ((CongruentNumber.C n).ncard : ℤ) - (D n).ncard := by
  dsimp only
  rw [signed_theta_expansion n hn]
  have hfin := finite_D n
  have hcount := parity_difference n hfin
  have heven := sign_pairing hn hfin Even
  have hodd := sign_pairing hn hfin Odd
  omega

theorem counts_from_coefficient (n : ℕ) (hn : n % 4 = 2) :
    let d := n / 2
    let X : Polynomial ℤ := Polynomial.X
    let eta := X * ∏ k ∈ Finset.Icc 1 d, ((1 - X ^ (8 * k)) * (1 - X ^ (16 * k)))
    let theta := 1 + 2 * ∑ k ∈ Finset.Icc 1 d, X ^ (4 * k ^ 2)
    2 * (eta * theta).coeff d = 2 * ((CongruentNumber.C n).ncard : ℤ) - (D n).ncard := by
  rcases (show n % 8 = 2 ∨ n % 8 = 6 by omega) with h | h
  · exact counts_from_coefficient_of_two_mod_eight n h
  · dsimp only
    rw [coefficient_count]
    have empty (P : ℤ → Prop) :
        {t : ℤ × ℤ × ℤ | 1 + 8 * pentagonal t.1 + 16 * pentagonal t.2.1 +
          4 * t.2.2.natAbs ^ 2 = n / 2 ∧ P (t.1 + t.2.1)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, -⟩
      omega
    obtain ⟨hC, hD⟩ := counts_vanish h
    rw [empty Even, empty Odd, hC, hD]
    simp

theorem main : H1 → H2 → H3 → type_of% @CongruentNumber.Tunnell_even := by
  intro modularity point_vanishing central_value n hsq hev htriangle
  rcases residues_of_even_squarefree hsq hev with htwo | hsix
  · have hpoint := exists_point_of_congruent n hsq.ne_zero htriangle
    have hinfinite := infinite_of_point htwo hpoint
    obtain ⟨L, hL⟩ := entire_of_modularity modularity n hsq htwo
    have hcentral := point_vanishing n hsq htwo hinfinite L hL
    have hzero := central_value n hsq htwo L hL hcentral
    have hcoeff := counts_from_coefficient n (by omega : n % 4 = 2)
    dsimp only at hzero hcoeff
    rw [FourierSeries.finite_eq_infinite, hzero] at hcoeff
    omega
  · exact balance_of_six_mod_eight hsix

end OMA.R_CongruentNumber_Tunnell_even_R1

end


/- Source: base eta modularity and arithmetic, @ysanatomic, #1189, #1240 and #1485 -/
section

-- Proof of CongruentNumber.Tunnell_even.R1.H1

namespace OMA.R_CongruentNumber_Tunnell_even_R1_H1_R1

open MatrixGroups UpperHalfPlane Finset

def H1 : Prop :=
  let b : ℕ → ℤ := fun m =>
    (Polynomial.X * ∏ k ∈ Finset.Icc 1 m,
      ((1 - (Polynomial.X : Polynomial ℤ)^(4*k))^2 * (1 - (Polynomial.X : Polynomial ℤ)^(8*k))^2)).coeff m
  ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.strictWidthInfty = 1 ∧
    ∃ F : CuspForm Γ 2, ∀ m : ℕ, (qExpansion 1 F).coeff m = (b m : ℂ)

def H2 : Prop :=
  let b : ℕ → ℤ := fun m =>
    (Polynomial.X * ∏ k ∈ Finset.Icc 1 m,
      ((1 - (Polynomial.X : Polynomial ℤ)^(4*k))^2 * (1 - (Polynomial.X : Polynomial ℤ)^(8*k))^2)).coeff m
  (∀ i j : ℕ, i.Coprime j → b (i*j) = b i * b j) ∧
  (∀ p : Nat.Primes, p.val ≠ 2 →
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    b p.val = (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card) ∧
  (∀ p : Nat.Primes, p.val ≠ 2 → ∀ r : ℕ,
    b (p.val^(r+2)) = b p.val * b (p.val^(r+1)) - (p.val : ℤ)*b (p.val^r))

namespace TunnellTranslate

open Matrix MatrixGroups ConjAct Pointwise UpperHalfPlane ModularForm
open Matrix.GeneralLinearGroup

lemma rational_translation_map (r : ℚ) :
    (upperRightHom r).map (Rat.castHom ℝ) = upperRightHom (r : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma translate_apply {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (F : CuspForm Γ k)
    (r : ℝ) (τ : ℍ) : (CuspForm.translate F (upperRightHom r)) τ = F (r +ᵥ τ) := by
  change (⇑F ∣[k] (upperRightHom r)) τ = _
  have hact : upperRightHom r • τ = r +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  simp_rw [slash_def, hact]
  simp [σ, denom, val_det_apply]

theorem exists_sum_rational_translates {ι : Type*} [Fintype ι]
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hwidth : Γ.strictWidthInfty = 1)
    {k : ℤ} (F : CuspForm Γ k) (r : ι → ℚ) (c : ι → ℂ) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.strictWidthInfty = 1 ∧
      ∃ G : CuspForm H k, ∀ τ : ℍ, G τ = ∑ i, c i * F ((r i : ℝ) +ᵥ τ) := by
  classical
  let T (i : ι) := upperRightHom (r i : ℝ)
  let C (i : ι) := (toConjAct (T i)⁻¹) • Γ
  have hC (i : ι) : (C i).IsArithmetic := by
    have h := Subgroup.IsArithmetic.conj Γ (upperRightHom (r i))⁻¹
    simpa only [map_inv, rational_translation_map, C, T] using h
  let H := 𝒮ℒ ⊓ Finset.univ.inf C
  have hH (s : Finset ι) : (𝒮ℒ ⊓ s.inf C).IsArithmetic := by
    induction s using Finset.induction_on with
    | empty => simpa using (inferInstance : Subgroup.IsArithmetic 𝒮ℒ)
    | insert i s hi ih =>
      rw [Finset.inf_insert, inf_left_comm]
      exact @Subgroup.IsArithmetic.inter _ _ (hC i) ih
  have harith : H.IsArithmetic := hH Finset.univ
  have hHC (i : ι) : H ≤ C i := inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  have hunit : upperRightHom (1 : ℝ) ∈ Γ := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [hwidth, Subgroup.mem_strictPeriods_iff] at h
  have hcunit (i : ι) : upperRightHom (1 : ℝ) ∈ C i := by
    change upperRightHom 1 ∈ toConjAct (T i)⁻¹ • Γ
    rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
    have hcomm : T i * upperRightHom 1 = upperRightHom 1 * T i := by
      simp only [T, ← AddChar.map_add_eq_mul, add_comm]
    rwa [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hperiods : H.strictPeriods = AddSubgroup.zmultiples 1 := by
    apply le_antisymm
    · rw [← Subgroup.strictPeriods_SL2Z]
      exact fun x hx => Subgroup.mem_strictPeriods_iff.mpr
        ((Subgroup.mem_strictPeriods_iff.mp hx).1)
    · apply AddSubgroup.zmultiples_le.mpr
      apply Subgroup.mem_strictPeriods_iff.mpr
      constructor
      · have h := (AddSubgroup.mem_zmultiples (1 : ℝ))
        rwa [← Subgroup.strictPeriods_SL2Z, Subgroup.mem_strictPeriods_iff] at h
      · simpa [Finset.inf_eq_iInf] using hcunit
  have hHW : H.strictWidthInfty = 1 := by
    rw [Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty, Eq.comm,
      AddSubgroup.zmultiples_eq_zmultiples_iff
        (not_isOfFinAddOrder_of_isAddTorsionFree one_ne_zero)] at hperiods
    grind [Subgroup.strictWidthInfty_nonneg]
  let restrictCusp {H Γ : Subgroup (GL (Fin 2) ℝ)} (h : H ≤ Γ) {k : ℤ} (F : CuspForm Γ k) :
      CuspForm H k := {
    toFun := F
    slash_action_eq' g hg := F.slash_action_eq' g (h hg)
    holo' := F.holo'
    zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h) }
  let forms (i : ι) : CuspForm H k := restrictCusp (hHC i) (CuspForm.translate F (T i))
  refine ⟨H, harith, hHW, ∑ i, c i • forms i, ?_⟩
  intro τ
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => congrArg (c i * ·) (translate_apply F _ τ))

end TunnellTranslate

namespace TunnellTwistFourier
open UpperHalfPlane MatrixGroups
open scoped Real

lemma translated_qpow {N : ℕ} [NeZero N] (j : ZMod N) (z : ℍ) (m : ℕ) :
    Function.Periodic.qParam 1 (((-(j.val : ℝ) / (N : ℝ)) +ᵥ z : ℍ) : ℂ) ^ m =
      ZMod.stdAddChar (-(j * (m : ZMod N))) * Function.Periodic.qParam 1 (z : ℂ) ^ m := by
  have h := ZMod.stdAddChar_coe (N := N) (-((j.val : ℤ) * m))
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_one, div_one,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem twist_coefficients {N : ℕ} [NeZero N] (w : ZMod N → ℂ)
    {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic]
    (hΓ : Γ.strictWidthInfty = 1) (hΓ' : Γ'.strictWidthInfty = 1)
    (F : CuspForm Γ 2) (G : CuspForm Γ' 2)
    (heq : ∀ z : ℍ, G z = ∑ j : ZMod N,
      (ZMod.dft.symm w) j * F ((-(j.val : ℝ) / (N : ℝ)) +ᵥ z)) (m : ℕ) :
    (qExpansion 1 G).coeff m = w (m : ZMod N) * (qExpansion 1 F).coeff m := by
  let c := ZMod.dft.symm w
  have hper : (1 : ℝ) ∈ Γ.strictPeriods := hΓ ▸ Γ.strictWidthInfty_mem_strictPeriods
  have hper' : (1 : ℝ) ∈ Γ'.strictPeriods := hΓ' ▸ Γ'.strictWidthInfty_mem_strictPeriods
  symm
  apply ModularFormClass.qExpansion_coeff_unique one_pos hper' _ m
  intro z
  rw [heq z]
  have hterm (j : ZMod N) := (ModularForm.hasSum_qExpansion F one_pos hper
    ((-(j.val : ℝ) / (N : ℝ)) +ᵥ z)).mul_left (c j)
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hterm j)
  apply hsum.congr_fun
  intro k
  simp only [translated_qpow, smul_eq_mul]
  have heval : ∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) * c j = w k := by
    simpa only [ZMod.dft_apply, smul_eq_mul] using congrFun (ZMod.dft.apply_symm_apply w) (k : ZMod N)
  rw [← heval, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

end TunnellTwistFourier


namespace TunnellTwistFourier
open MatrixGroups UpperHalfPlane

theorem periodic_twist {N : ℕ} [NeZero N] (w : ZMod N → ℂ)
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hΓ : Γ.strictWidthInfty = 1) (F : CuspForm Γ 2) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.strictWidthInfty = 1 ∧
      ∃ G : CuspForm H 2, ∀ m : ℕ,
        (qExpansion 1 G).coeff m = w (m : ZMod N) * (qExpansion 1 F).coeff m := by
  obtain ⟨H, hH, hwidth, G, heq⟩ := TunnellTranslate.exists_sum_rational_translates hΓ F
    (fun j : ZMod N => -(j.val : ℚ) / (N : ℚ)) (ZMod.dft.symm w)
  letI := hH
  refine ⟨H, hH, hwidth, G, fun m => twist_coefficients w hΓ hwidth F G ?_ m⟩
  intro z
  simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_natCast] using heq z

end TunnellTwistFourier

theorem twist_modularity (hbase :
  ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.strictWidthInfty = 1 ∧
    ∃ F : CuspForm Γ 2,
    let a := fun m : ℕ => (qExpansion 1 F).coeff m
    a 1 = 1 ∧
    (∀ i j : ℕ, i.Coprime j → a (i*j) = a i * a j) ∧
    (∀ p : Nat.Primes, p.val ≠ 2 →
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      a p.val = (((p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2^2 = xy.1^3 - xy.1)).card : ℤ) : ℂ)) ∧
    (∀ p : Nat.Primes, p.val ≠ 2 → ∀ r : ℕ,
      a (p.val^(r+2)) = a p.val * a (p.val^(r+1)) - (p.val : ℂ)*a (p.val^r))) : OMA.R_CongruentNumber_Tunnell_even_R1.H1 := by
  obtain ⟨Γ, hΓ, hwidth, F, h1, hmul, htrace, hrec⟩ := hbase
  dsimp only at hmul htrace hrec
  letI : Γ.IsArithmetic := hΓ
  let weight (n m : ℕ) : ℤ := if Odd m then jacobiSym n m else 0

  have weight_one (n : ℕ) : weight n 1 = 1 := by simp [weight]

  have weight_mul (n a b : ℕ) : weight n (a*b) = weight n a * weight n b := by
    by_cases ha : Odd a <;> by_cases hb : Odd b <;> simp [weight, Nat.odd_mul, ha, hb]
    exact jacobiSym.mul_right' _ (fun e => by simp [e] at ha) (fun e => by simp [e] at hb)

  have weight_mod (n m : ℕ) : weight n (m % (4*n)) = weight n m := by
    have he : Even (4*n) := Even.mul_right (by decide) _
    have h : Odd (m % (4*n)) ↔ Odd m := by
      simp only [Nat.odd_iff, Nat.mod_mod_of_dvd _ he.two_dvd]
    by_cases hm : Odd m
    · simpa [weight, h, hm] using (jacobiSym.mod_right' n hm).symm
    · simp [weight, h, hm]

  have weight_prime (n : ℕ) (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val ≠ 2) :
      weight n p.val = quadraticChar (ZMod p.val) (n : ZMod p.val) := by
    have ho : Odd p.val := Nat.odd_iff.mpr (p.property.eq_two_or_odd.resolve_left hp)
    dsimp only [weight]
    rw [if_pos ho, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    simp

  have weight_bad_prime (n : ℕ) (p : Nat.Primes) (hp : p.val ∣ 2*n) :
      weight n p.val = 0 := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    by_cases h : p.val = 2
    · simp [weight, h]
    · have hd : p.val ∣ n := (p.property.dvd_mul.mp hp).resolve_left
        (fun e => h ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp e))
      rw [weight_prime n p h, (ZMod.natCast_eq_zero_iff n _).mpr hd, quadraticChar_zero]
  intro n _ hmod
  letI : NeZero (4*n) := ⟨by omega⟩
  let w (m : ℕ) : ℂ := (weight n m : ℤ)
  let wmod (m : ZMod (4*n)) : ℂ := w m.val
  obtain ⟨Γ', hΓ', hwidth', G, hG⟩ := TunnellTwistFourier.periodic_twist wmod hwidth F
  have hG' (m : ℕ) : (qExpansion 1 G).coeff m = w m * (qExpansion 1 F).coeff m := by
    simpa only [wmod, w, ZMod.val_natCast, weight_mod] using hG m
  have wm (a b : ℕ) : w (a*b) = w a*w b := by simp only [w, weight_mul, Int.cast_mul]
  have w1 : w 1 = 1 := by simp [w, weight_one]
  have wpow (a k : ℕ) : w (a^k) = w a^k := by
    induction k with
    | zero => simp [w1]
    | succ k hk => simp only [pow_succ, wm, hk]
  refine ⟨Γ', hΓ', hwidth', G, ?_, ?_, ?_, ?_, ?_⟩
  · change (qExpansion 1 G).coeff 1 = 1
    rw [hG', w1, one_mul]
    exact h1
  · intro i j hij
    change (qExpansion 1 G).coeff _ = (qExpansion 1 G).coeff _ * (qExpansion 1 G).coeff _
    rw [hG', hG', hG', wm, hmul i j hij]
    ring
  · intro p hp r
    change (qExpansion 1 G).coeff _ = 0
    have hw0 : w p.val = 0 := by simp [w, weight_bad_prime n p hp]
    rw [hG', wpow, hw0, zero_pow (by omega : r+1 ≠ 0), zero_mul]
  · intro p hp
    letI : Fact p.val.Prime := ⟨p.property⟩
    have hp2 : p.val ≠ 2 := fun e => hp (e ▸ dvd_mul_right 2 n)
    change (qExpansion 1 G).coeff _ = _
    rw [hG']
    change ((weight n p.val : ℤ) : ℂ) * _ = _
    rw [weight_prime n p hp2]
    have ht := htrace p hp2
    change (qExpansion 1 F).coeff _ = _ at ht
    rw [ht, Int.cast_mul]
  · intro p hp r
    letI : Fact p.val.Prime := ⟨p.property⟩
    have hp2 : p.val ≠ 2 := fun e => hp (e ▸ dvd_mul_right 2 n)
    have hpn : ¬ p.val ∣ n := fun hd => hp (dvd_mul_of_dvd_right hd 2)
    have hw2 : w p.val ^ 2 = 1 := by
      dsimp [w]
      rw [weight_prime n p hp2, ← Int.cast_pow,
        quadraticChar_sq_one ((ZMod.natCast_eq_zero_iff n p.val).not.mpr hpn), Int.cast_one]
    dsimp only
    simp only [hG', wpow]
    have hr := hrec p hp2 r
    change (qExpansion 1 F).coeff _ = _ at hr
    rw [hr, pow_add (w p.val) r 2, pow_add (w p.val) r 1, pow_one]
    linear_combination -(w p.val ^r * p.val * (qExpansion 1 F).coeff (p.val^r)) * hw2


open Polynomial in
theorem eta_one :
    (X * ∏ k ∈ Icc 1 1, ((1 - (X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff 1 = 1 := by
  simp [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_even_R1.H1 := by
  intro hform harith
  obtain ⟨Γ, hΓ, hwidth, F, hF⟩ := hform
  obtain ⟨hmul, htrace, hrec⟩ := harith
  apply twist_modularity
  refine ⟨Γ, hΓ, hwidth, F, ?_, ?_, ?_, ?_⟩
  · exact (hF 1).trans (by exact_mod_cast eta_one)
  · intro i j hij
    dsimp only
    rw [hF, hF, hF]
    exact_mod_cast hmul i j hij
  · intro p hp
    dsimp only
    exact (hF _).trans (congrArg (fun z : ℤ => (z : ℂ)) (htrace p hp))
  · intro p hp r
    dsimp only
    simp only [hF]
    exact_mod_cast hrec p hp r

end OMA.R_CongruentNumber_Tunnell_even_R1_H1_R1

section
namespace TunnellRoot

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm
open scoped Manifold Topology

lemma pow_slash (f : ℍ → ℂ) (g : SL(2, ℤ)) (k n : ℕ) :
    (f ^ n) ∣[((n*k : ℕ) : ℤ)] g = (f ∣[(k:ℤ)] g) ^ n := by
  induction n with
  | zero =>
    ext z
    simp [SL_slash_apply]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.cast_add, mul_slash_SL2, ih, pow_succ]

lemma zero_of_twelfth_power {f : ℍ → ℂ} (h : IsZeroAtImInfty (f ^ 12)) : IsZeroAtImInfty f := by
  rw [isZeroAtImInfty_iff] at h ⊢
  intro ε hε
  obtain ⟨b,hb⟩ := h (ε^12) (by positivity)
  refine ⟨b, fun z hz => ?_⟩
  have ht := hb z hz
  simp only [Pi.pow_apply, norm_pow] at ht
  exact le_of_pow_le_pow_left₀ (by decide : 12 ≠ 0) hε.le ht

lemma constant_of_twelfth_power (q : ℍ → ℂ) (hq : Continuous q) (hp : ∀ z, q z ^ 12 = 1)
    (x y : ℍ) : q x = q y := by
  let Z := Polynomial.nthRootsFinset 12 (1:ℂ)
  apply isPreconnected_univ.constant_of_mapsTo (T := (Z : Set ℂ)) Z.finite_toSet.isDiscrete
    hq.continuousOn _ (Set.mem_univ x) (Set.mem_univ y)
  exact fun z _ => (Polynomial.mem_nthRootsFinset (by decide : 0 < 12) 1).mpr (hp z)

theorem exists_cusp_root {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (f : ℍ → ℂ) (hhol : MDiff f) (hf : ∀ z, f z ≠ 0)
    (hperiod : f ∣[(2 : ℤ)] ModularGroup.T = f)
    (F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 24) (hpow : ⇑F = f ^ 12) :
    ∃ H : Subgroup SL(2, ℤ), H.FiniteIndex ∧ ModularGroup.T ∈ H ∧
      ∃ G : CuspForm (H : Subgroup (GL (Fin 2) ℝ)) 2, ⇑G = f := by
  classical
  let base : ℍ := UpperHalfPlane.I
  let ratio (g : Γ) (z : ℍ) := (f ∣[(2 : ℤ)] (g.val)) z / f z
  have hpowg (g : Γ) : (f ∣[(2 : ℤ)] (g.val)) ^ 12 = f^12 := by
    have hh : (f^12) ∣[(24:ℤ)] g.val = (f∣[(2:ℤ)]g.val)^12 := pow_slash f g.val 2 12
    rw [← hh, ← hpow]
    exact F.slash_action_eq' _ ⟨g.val,g.property,rfl⟩
  have hrpow (g : Γ) (z : ℍ) : ratio g z ^ 12 = 1 := by
    have ht := congrFun (hpowg g) z
    change ((f ∣[(2 : ℤ)] (g.val)) z)^12 = f z ^12 at ht
    dsimp only [ratio]
    rw [div_pow, ht, div_self (pow_ne_zero _ (hf z))]
  have hrc (g : Γ) (z : ℍ) : ratio g z = ratio g base := by
    apply constant_of_twelfth_power _ _ (hrpow g)
    exact (hhol.slash 2 (g.val : GL (Fin 2) ℝ)).continuous.div hhol.continuous hf
  have hslash (g : Γ) : f ∣[(2 : ℤ)] g.val = ratio g base • f := by
    funext z
    exact (div_eq_iff (hf z)).mp (hrc g z)
  let χ : Γ →* ℂ := {
    toFun := fun g => ratio g base
    map_one' := by simp [ratio, hf]
    map_mul' := by
      intro g h
      have heq : (f ∣[(2 : ℤ)] ((g*h).val)) = (ratio g base * ratio h base) • f := by
        rw [Subgroup.coe_mul, SlashAction.slash_mul, hslash g, SL_slash,
          smul_slash, ← SL_slash, hslash h]
        simp [σ, smul_smul]
      exact (div_eq_iff (hf base)).mpr (congrFun heq base) }
  let χ' : Γ →* rootsOfUnity 12 ℂ := χ.toHomUnits.codRestrict _ (fun g => by
    change χ.toHomUnits g ^ 12 = 1
    ext
    exact hrpow g base)
  let H := χ'.ker.map Γ.subtype
  have hH : H.FiniteIndex := by
    constructor
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := χ'.ker)) (Subgroup.FiniteIndex.index_ne_zero (H := Γ))
  have hker (g : Γ) : g ∈ χ'.ker ↔ ratio g base = 1 := by
    change χ' g = 1 ↔ _
    simp only [Subtype.ext_iff, Units.ext_iff]
    rfl
  have hsH (γ : SL(2, ℤ)) (hγ : γ ∈ H) : f ∣[(2 : ℤ)] γ = f := by
    obtain ⟨g,hg,rfl⟩ := hγ
    change f ∣[(2:ℤ)] g.val = f
    rw [hslash g, hker g |>.mp hg, one_smul]
  have hT' : ModularGroup.T ∈ H := by
    refine ⟨⟨_,hT⟩, (hker _).mpr ?_, rfl⟩
    simp [ratio, hperiod, hf]
  refine ⟨H,hH,hT', { toFun := f, slash_action_eq' := ?_, holo' := hhol, zero_at_cusps' := ?_ }, rfl⟩
  · rintro _ ⟨γ,hγ,rfl⟩
    exact hsH γ hγ
  · intro c hc
    have hsub : (H : Subgroup (GL (Fin 2) ℝ)) ≤ (Γ : Subgroup (GL (Fin 2) ℝ)) := by
      apply Subgroup.map_mono
      rintro γ ⟨g,-,rfl⟩
      exact g.property
    have hcSL : IsCusp c 𝒮ℒ := hc.mono (Subgroup.map_le_range _ _)
    apply (OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mpr
    intro γ hγ
    apply zero_of_twelfth_power
    have hh : (f^12) ∣[(24:ℤ)] γ = (f∣[(2:ℤ)]γ)^12 := pow_slash f γ 2 12
    rw [← hh, ← hpow]
    exact ((OnePoint.isZeroAt_iff_forall_SL2Z hcSL).mp (F.zero_at_cusps' (hc.mono hsub))) γ hγ

end TunnellRoot

namespace TunnellRoot

open Complex UpperHalfPlane Matrix MatrixGroups ModularForm
open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup ConjAct Pointwise
open scoped Manifold

noncomputable def dilation (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℚ :=
  mkOfDetNeZero !![(d:ℚ), 0; 0, 1] (by simp [Matrix.det_fin_two, hd.ne'])

noncomputable def dilR (d : ℕ) (hd : 0 < d) : GL (Fin 2) ℝ :=
  (dilation d hd).map (Rat.castHom ℝ)

lemma val_dilR (d : ℕ) (hd : 0 < d) : ((dilR d hd : GL (Fin 2) ℝ) : Matrix _ _ _) =
    !![(d:ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilR, dilation, mkOfDetNeZero]

lemma det_dilR (d : ℕ) (hd : 0 < d) : (dilR d hd).det.val = d := by
  rw [val_det_apply, val_dilR, Matrix.det_fin_two]
  simp

lemma delta_dilate_slash (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    CuspForm.translate CuspForm.discriminant (dilR d hd) τ =
    ModularForm.eta ((d:ℂ) * (τ : ℂ)) ^ 24 * (d : ℂ)^11 := by
  let g := dilR d hd
  have hdet : g.det.val = (d : ℝ) := det_dilR d hd
  have hpos : 0 < g.det.val := hdet ▸ (by exact_mod_cast hd)
  have hz : ↑(g • τ) = (d : ℂ) * (τ : ℂ) := by
    simp [UpperHalfPlane.coe_smul_of_det_pos hpos, num, denom, g,
      val_dilR]
  change (⇑CuspForm.discriminant ∣[(12:ℤ)] g) τ = _
  simp only [slash_apply, σ, hdet,
    CuspForm.coe_discriminant, ModularForm.discriminant, hz]
  simp [denom, g, val_dilR]
  norm_num [hd]

noncomputable def dilConj (d : ℕ) (hd : 0 < d) : Subgroup (GL (Fin 2) ℝ) :=
  toConjAct (dilR d hd)⁻¹ • 𝒮ℒ

lemma arith_dilConj (d : ℕ) (hd : 0 < d) : (dilConj d hd).IsArithmetic := by
  simpa only [map_inv, dilConj, dilR] using Subgroup.IsArithmetic.conj 𝒮ℒ (dilation d hd)⁻¹

lemma T_mem_dilConj (d : ℕ) (hd : 0 < d) : mapGL ℝ ModularGroup.T ∈ dilConj d hd := by
  change _ ∈ toConjAct (dilR d hd)⁻¹ • 𝒮ℒ
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, toConjAct_smul]
  refine ⟨ModularGroup.T ^ (d:ℤ), ?_⟩
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply Units.ext
  change (mapGL ℝ (ModularGroup.T ^ (d:ℤ))).val * (dilR d hd).val = (dilR d hd).val * (mapGL ℝ ModularGroup.T).val
  simp only [val_dilR, mapGL_coe_matrix, map_apply_coe, ModularGroup.coe_T_zpow, ModularGroup.coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private def restrictCusp {H Γ : Subgroup (GL (Fin 2) ℝ)} (h : H ≤ Γ) {k : ℤ}
    (F : CuspForm Γ k) : CuspForm H k where
  toFun := F
  slash_action_eq' g hg := F.slash_action_eq' g (h hg)
  holo' := F.holo'
  zero_at_cusps' hc := F.zero_at_cusps' (hc.mono h)

theorem exists_eta_base_cusp (f : ℍ → ℂ) (hhol : MDiff f) (hf : ∀ z, f z ≠ 0)
    (hperiod : f ∣[(2:ℤ)] ModularGroup.T = f)
    (hpow : ∀ z : ℍ, f z ^ 12 =
      ModularForm.eta (4 * (z : ℂ))^24 * ModularForm.eta (8 * (z : ℂ))^24) :
    ∃ H : Subgroup (GL (Fin 2) ℝ), H.IsArithmetic ∧ H.strictWidthInfty = 1 ∧
      ∃ G : CuspForm H 2, ⇑G = f := by
  let A := dilConj 4 (by decide)
  let B := dilConj 8 (by decide)
  have : A.IsArithmetic := arith_dilConj _ _
  have : B.IsArithmetic := arith_dilConj _ _
  let Γ := (A ⊓ B).comap (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ)
  have : Γ.FiniteIndex := Subgroup.IsArithmetic.finiteIndex_comap _
  have hT : ModularGroup.T ∈ Γ := ⟨T_mem_dilConj _ _, T_mem_dilConj _ _⟩
  have hsub : (Γ : Subgroup (GL (Fin 2) ℝ)) ≤ A ⊓ B := Subgroup.map_comap_le _ _
  let Fa := restrictCusp (hsub.trans inf_le_left)
    (CuspForm.translate CuspForm.discriminant (dilR 4 (by decide)))
  let Fb := restrictCusp (hsub.trans inf_le_right)
    (CuspForm.translate CuspForm.discriminant (dilR 8 (by decide)))
  let F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 24 :=
    (((4:ℝ)^11 * 8^11)⁻¹) • Fa.mulModularForm (CuspForm.toModularFormₗ Fb)
  have hF : ⇑F = f^12 := by
    funext τ
    change (((4:ℝ)^11 * 8^11)⁻¹) •
      (CuspForm.translate CuspForm.discriminant (dilR 4 (by decide)) τ *
       CuspForm.translate CuspForm.discriminant (dilR 8 (by decide)) τ) = f τ ^ 12
    rw [delta_dilate_slash, delta_dilate_slash, hpow]
    norm_num [Complex.real_smul]
    ring
  obtain ⟨H,hH,hHT,G,hG⟩ := exists_cusp_root hT f hhol hf hperiod F hF
  let : H.FiniteIndex := hH
  exact ⟨H, inferInstance, Subgroup.strictWidthInfty_eq_one_of_T_mem hHT, G, hG⟩

end TunnellRoot

namespace TunnellEtaUniform

open Filter Finset Polynomial
open scoped Topology

lemma eval_base_partial (D : ℕ) (q : ℂ) :
    (X * ∏ k ∈ Icc 1 D, ((1 - (X : ℂ[X])^(4*k))^2 * (1-X^(8*k))^2)).eval q =
      q * (∏ k ∈ range D, (1-(q^4)^(k+1)))^2 * (∏ k ∈ range D, (1-(q^8)^(k+1)))^2 := by
  simp only [eval_mul, eval_X, eval_prod, eval_pow, eval_sub, eval_one]
  induction D with
  | zero => simp
  | succ d ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ d+1), prod_range_succ, prod_range_succ,
      ← mul_assoc, ih]
    simp only [← pow_mul]
    ring

theorem base_locallyUniform :
    TendstoLocallyUniformlyOn
      (fun (D : ℕ) (q : ℂ) =>
        (X * ∏ k ∈ Icc 1 D, ((1 - (X : ℂ[X])^(4*k))^2 * (1-X^(8*k))^2)).eval q)
      (fun q => q * (∏' k : ℕ, (1 - (q^4)^(k+1)))^2 * (∏' k : ℕ, (1 - (q^8)^(k+1)))^2)
      atTop (Metric.ball 0 1) := by
  let U := Metric.ball (0 : ℂ) 1
  let E (a : ℕ) (q : ℂ) : ℂ := ∏' k : ℕ, (1 - (q^a)^(k+1))
  let P (a D : ℕ) (q : ℂ) : ℂ := ∏ k ∈ range D, (1 - (q^a)^(k+1))
  have maps (a : ℕ) (ha : 0 < a) : Set.MapsTo (fun q : ℂ => q^a) U U := by
    intro q hq
    simp only [U, Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  have h (a : ℕ) (ha : 0 < a) : TendstoLocallyUniformlyOn (P a) (E a) atTop U := by
    dsimp only [P, E]
    exact (ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.comp _ (maps a ha)
      (by fun_prop)).hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hc (a : ℕ) (ha : 0 < a) : ContinuousOn (E a) U := by
    dsimp only [E]
    exact ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn.comp (by fun_prop) (maps a ha)
  have hi : TendstoLocallyUniformlyOn (fun (_ : ℕ) (q : ℂ) => q) id atTop U := by
    intro u hu x _
    exact ⟨Set.univ, univ_mem, .of_forall fun _ y _ => refl_mem_uniformity hu⟩
  have hs (a : ℕ) (ha : 0 < a) := (h a ha).mul₀ (h a ha) (hc a ha) (hc a ha)
  have hu := (hi.mul₀ (hs 4 (by decide)) continuousOn_id ((hc 4 (by decide)).mul (hc 4 (by decide)))).mul₀
    (hs 8 (by decide)) (continuousOn_id.mul ((hc 4 (by decide)).mul (hc 4 (by decide))))
    ((hc 8 (by decide)).mul (hc 8 (by decide)))
  simp_rw [eval_base_partial]
  simp only [pow_two]
  exact hu

end TunnellEtaUniform

namespace TunnellTaylor

open Filter Polynomial Finset
open scoped Topology

lemma deriv_eval (p : ℂ[X]) :
    deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
  funext fun z => (p.hasDerivAt z).deriv

lemma taylor_of_convergent_polynomials (P : ℕ → ℂ[X]) (f : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn (fun D z => (P D).eval z) f atTop (Metric.ball 0 1))
    (m : ℕ) (b : ℂ) (hst : ∀ D ≥ m, (P D).coeff m = b) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 = b := by
  have iter (j : ℕ) : TendstoLocallyUniformlyOn
      (fun D z => (derivative^[j] (P D)).eval z) (iteratedDeriv j f)
      atTop (Metric.ball 0 1) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have h' := ih.deriv (Eventually.of_forall fun D => (derivative^[j] (P D)).differentiableOn)
        Metric.isOpen_ball
      simpa only [iteratedDeriv_succ, Function.comp_def, deriv_eval, Function.iterate_succ_apply'] using h'
  have ht := (iter m).tendsto_at (show (0 : ℂ) ∈ Metric.ball 0 1 by simp)
  have hconst : ∀ᶠ D in atTop, (derivative^[m] (P D)).eval 0 = (m.factorial : ℂ) * b := by
    filter_upwards [eventually_ge_atTop m] with D hD
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative]
    simp [hst D hD, mul_comm, Nat.descFactorial_self]
  have hev : iteratedDeriv m f 0 = (m.factorial : ℂ) * b :=
    tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq hconst)
  rw [hev]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m), one_mul]

lemma coeff_mul_one_sub_pow {R : Type*} [CommRing R] (p : R[X]) {m k : ℕ} (hk : m < k) :
    (p * (1 - X ^ k)).coeff m = p.coeff m := by
  simp only [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega : ¬k ≤ m), sub_zero]

lemma base_stable {R : Type*} [CommRing R] (m D : ℕ) (hD : m ≤ D) :
    (X * ∏ k ∈ Icc 1 D, ((1 - (X : R[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m =
    (X * ∏ k ∈ Icc 1 m, ((1 - (X : R[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m := by
  induction D, hD using Nat.le_induction with
  | base => rfl
  | succ D hD ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ D+1)]
    simp only [pow_two, ← mul_assoc]
    rw [coeff_mul_one_sub_pow _ (by omega : m < 8*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 8*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 4*(D+1)),
      coeff_mul_one_sub_pow _ (by omega : m < 4*(D+1))]
    simpa only [pow_two, ← mul_assoc] using ih

lemma base_taylor (f : ℂ → ℂ)
    (h : TendstoLocallyUniformlyOn
      (fun (D : ℕ) (z : ℂ) => z * ∏ k ∈ Icc 1 D, ((1-z^(4*k))^2 * (1-z^(8*k))^2))
      f atTop (Metric.ball 0 1)) (m : ℕ) :
    (m.factorial : ℂ)⁻¹ * iteratedDeriv m f 0 =
      (((X * ∏ k ∈ Icc 1 m, ((1-(X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m : ℤ) : ℂ) := by
  let P (D : ℕ) : ℤ[X] := X * ∏ k ∈ Icc 1 D, ((1-X^(4*k))^2 * (1-X^(8*k))^2)
  apply taylor_of_convergent_polynomials (fun D => (P D).map (Int.castRingHom ℂ))
  · simpa only [P, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X] using h
  · intro D hD
    rw [Polynomial.coeff_map]
    exact congrArg (fun z : ℤ => (z : ℂ)) (base_stable (R := ℤ) m D hD)

end TunnellTaylor

namespace TunnellEtaValue
open UpperHalfPlane Function MatrixGroups ModularForm
open scoped Manifold Real Topology

noncomputable def etaValue (z : ℍ) : ℂ :=
  eta (4*(z:ℂ))^2 * eta (8*(z:ℂ))^2

noncomputable def diskValue (q : ℂ) : ℂ :=
  q * (∏' k : ℕ, (1-(q^4)^(k+1)))^2 * (∏' k : ℕ, (1-(q^8)^(k+1)))^2

lemma etaValue_hol : MDiff etaValue := by
  have h (a : ℕ) (ha : 0 < a) : MDiff (fun z : ℍ => eta ((a:ℂ)*z)) := by
    intro z
    have hz : (a:ℂ)*(z:ℂ) ∈ upperHalfPlaneSet := by
      change 0 < ((a:ℂ)*(z:ℂ)).im
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0 < (a : ℝ)) z.im_pos
    exact (differentiableAt_eta_of_mem_upperHalfPlaneSet hz).mdifferentiableAt.comp z
      (mdifferentiableAt_const.mul (UpperHalfPlane.mdifferentiable_coe z))
  exact ((h 4 (by decide)).pow 2).mul ((h 8 (by decide)).pow 2)

lemma etaValue_ne (z : ℍ) : etaValue z ≠ 0 := by
  have h (a : ℕ) (ha : 0 < a) : eta ((a:ℂ)*z) ≠ 0 := by
    apply eta_ne_zero
    change 0 < ((a:ℂ)*(z:ℂ)).im
    simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0 < (a:ℝ)) z.im_pos
  exact mul_ne_zero (pow_ne_zero 2 (h 4 (by decide))) (pow_ne_zero 2 (h 8 (by decide)))

lemma etaValue_pow (z : ℍ) :
    etaValue z ^ 12 = eta (4*(z:ℂ)) ^ 24 * eta (8*(z:ℂ)) ^ 24 := by
  simp only [etaValue, mul_pow, ← pow_mul]

lemma qparam_dilate (a : ℕ) (z : ℂ) :
    Periodic.qParam 1 ((a:ℂ)*z) = (Periodic.qParam 1 z)^a := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma etaValue_eq (z : ℍ) : etaValue z = diskValue (Periodic.qParam 1 z) := by
  have hlead : Periodic.qParam 24 (4*(z:ℂ))^2 * Periodic.qParam 24 (8*(z:ℂ))^2 =
      Periodic.qParam 1 z := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  unfold etaValue diskValue eta eta_q
  rw [show (4:ℂ) = (4:ℕ) by norm_num, qparam_dilate,
    show (8:ℂ) = (8:ℕ) by norm_num, qparam_dilate]
  rw [mul_pow, mul_pow]
  linear_combination (∏' k : ℕ, (1-(Periodic.qParam 1 z ^ 4)^(k+1)))^2 *
    (∏' k : ℕ, (1-(Periodic.qParam 1 z ^ 8)^(k+1)))^2 * hlead

lemma etaValue_period : etaValue ∣[(2:ℤ)] ModularGroup.T = etaValue := by
  funext z
  have hd : denom (ModularGroup.T : GL (Fin 2) ℝ) z = 1 := by
    simp [denom, Matrix.SpecialLinearGroup.map_apply_coe, ModularGroup.coe_T]
  rw [SL_slash_apply, hd, one_zpow, mul_one, modular_T_smul]
  simp only [etaValue_eq]
  have h : Periodic.qParam 1 (1+(z:ℂ)) = Periodic.qParam 1 z := by
    simp only [Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one, Complex.exp_add]
    rw [show 2*(Real.pi:ℂ)*Complex.I = (2*Real.pi:ℝ)*Complex.I by push_cast; rfl]
    simp
  change diskValue (Periodic.qParam 1 (1+(z:ℂ))) = _
  rw [h]

lemma cusp_disk_near_zero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hwidth : Γ.strictWidthInfty = 1) (G : CuspForm Γ 2) (hg : ⇑G = etaValue) :
    UpperHalfPlane.cuspFunction 1 G =ᶠ[𝓝 0] diskValue := by
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (by norm_num : 0 < (1:ℝ))] with q hq
  by_cases h0 : q=0
  · subst q
    rw [CuspFormClass.cuspFunction_apply_zero G one_pos (hwidth ▸ Γ.strictWidthInfty_mem_strictPeriods)]
    simp [diskValue]
  have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos (by simpa using hq : ‖q‖ < 1) h0
  let z : ℍ := ⟨Periodic.invQParam 1 q, him⟩
  have hqz : Periodic.qParam 1 (z:ℂ) = q := Periodic.qParam_right_inv one_ne_zero h0
  rw [← hqz, SlashInvariantFormClass.eq_cuspFunction G z
    (hwidth ▸ Γ.strictWidthInfty_mem_strictPeriods) one_ne_zero, hg, etaValue_eq]

end TunnellEtaValue

open UpperHalfPlane MatrixGroups
open TunnellEtaValue

private theorem h1_proof : OMA.R_CongruentNumber_Tunnell_even_R1_H1_R1.H1 := by
  obtain ⟨H, hH, hw, G, hg⟩ := TunnellRoot.exists_eta_base_cusp etaValue
    etaValue_hol etaValue_ne etaValue_period etaValue_pow
  let _ := hH
  refine ⟨H, hH, hw, G, ?_⟩
  intro m
  rw [qExpansion_coeff, (cusp_disk_near_zero hw G hg).iteratedDeriv_eq]
  apply TunnellTaylor.base_taylor
  unfold diskValue
  convert TunnellEtaUniform.base_locallyUniform using 1
  funext D z
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
end

section
namespace TunnellGaussian

open GaussianInt

def Primary (z : GaussianInt) : Prop := (⟨2,2⟩ : GaussianInt) ∣ z-1

lemma primary_iff (z : GaussianInt) :
    Primary z ↔ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1 := by
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    have ha := congrArg Zsqrtd.re h
    have hb := congrArg Zsqrtd.im h
    change z.re - 1 = 2*u + -1*2*v at ha
    change z.im - 0 = 2*v + 2*u at hb
    omega
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨(z.re + z.im - 1)/4, (z.im - z.re + 1)/4⟩, ?_⟩
    ext
    · change z.re - 1 = 2*((z.re + z.im - 1)/4) + -1*2*((z.im - z.re + 1)/4)
      omega
    · change z.im - 0 = 2*((z.im - z.re + 1)/4) + 2*((z.re + z.im - 1)/4)
      omega

lemma primary_mul_iff {z w : GaussianInt} (hz : Primary z) : Primary (z*w) ↔ Primary w := by
  have h : (⟨2,2⟩ : GaussianInt) ∣ (z-1)*w := dvd_mul_of_dvd_left hz _
  unfold Primary
  rw [show z*w - 1 = (z-1)*w + (w-1) by ring, dvd_add_right h]

lemma primary_star {z : GaussianInt} (hz : Primary z) : Primary (star z) := by
  rw [primary_iff] at hz ⊢
  change (-z.im) % 2 = 0 ∧ (z.re - z.im) % 4 = 1
  omega

lemma norm_sq (z : GaussianInt) : z.norm = z.re^2 + z.im^2 := by rw [Zsqrtd.norm_def]; ring

lemma units_cases {u : GaussianInt} (hu : IsUnit u) :
    (u.re = 1 ∧ u.im = 0) ∨ (u.re = -1 ∧ u.im = 0) ∨
    (u.re = 0 ∧ u.im = 1) ∨ (u.re = 0 ∧ u.im = -1) := by
  have h := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  rw [norm_sq] at h
  have hr : -1 ≤ u.re ∧ u.re ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u.re+1), sq_nonneg (u.re-1), sq_nonneg u.im]
  have hi : -1 ≤ u.im ∧ u.im ≤ 1 := by constructor <;> nlinarith [sq_nonneg (u.im+1), sq_nonneg (u.im-1), sq_nonneg u.re]
  obtain ⟨hr₁, hr₂⟩ := hr
  obtain ⟨hi₁, hi₂⟩ := hi
  interval_cases h₁ : u.re <;> interval_cases h₂ : u.im <;> simp_all

lemma primary_unit_eq_one {u : GaussianInt} (h : Primary u) (hu : IsUnit u) : u = 1 := by
  have h' := (primary_iff _).mp h
  rcases units_cases hu with h | h | h | h <;> rcases h with ⟨hr, hi⟩ <;> simp [hr,hi] at h'
  ext <;> assumption

lemma primary_associated_eq {z w : GaussianInt} (hz : Primary z) (hw : Primary w) (h : Associated z w) :
    z = w := by
  obtain ⟨u,rfl⟩ := h
  rw [primary_unit_eq_one ((primary_mul_iff hz).mp hw) u.isUnit, mul_one]

lemma square_mod_two (a : ℤ) : a^2 % 2 = a % 2 := by
  rw [sq, Int.mul_emod]
  rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with h | h <;> rw [h] <;> decide

lemma exists_primary_associate (z : GaussianInt) (ho : z.norm % 2 = 1) :
    ∃ w : GaussianInt, Primary w ∧ Associated w z := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two] at ho
  have orient (v : GaussianInt) (hi : v.im % 2 = 0) (hr : v.re % 2 = 1) :
      ∃ w : GaussianInt, Primary w ∧ Associated w v := by
    by_cases hs : (v.re + v.im) % 4 = 1
    · exact ⟨v, (primary_iff _).mpr ⟨hi,hs⟩, Associated.refl _⟩
    · refine ⟨-v, (primary_iff _).mpr ?_, ?_⟩
      · change (-v.im)%2 = 0 ∧ (-v.re + -v.im)%4 = 1
        omega
      · simpa using associated_mul_unit_left v (-1) (isUnit_neg.mpr isUnit_one)
  by_cases he : z.im % 2 = 0
  · exact orient _ he (by omega)
  · let i : GaussianInt := ⟨0,1⟩
    have hu : IsUnit i := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) i).mp (by decide)
    obtain ⟨w,hw,hwz⟩ := orient (z*i)
      (by change (z.re * 1 + z.im * 0)%2 = 0; omega)
      (by change (z.re * 0 + -1*z.im*1)%2 = 1; omega)
    exact ⟨w,hw,hwz.trans (associated_mul_unit_left z i hu)⟩

lemma primary_odd_norm {z : GaussianInt} (h : Primary z) : z.norm % 2 = 1 := by
  rw [norm_sq, Int.add_emod, square_mod_two, square_mod_two]
  have := (primary_iff _).mp h
  omega

lemma coprime_of_norms {z w : GaussianInt} (hc : Nat.Coprime z.norm.natAbs w.norm.natAbs) :
    IsCoprime z w := by
  have h := hc.isCoprime.map (Int.castRingHom GaussianInt)
  have hz : z ∣ (z.norm.natAbs : GaussianInt) := by
    rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  have hw : w ∣ (w.norm.natAbs : GaussianInt) := by
    rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  apply IsCoprime.of_isCoprime_of_dvd_right _ hw
  apply IsCoprime.of_isCoprime_of_dvd_left _ hz
  simpa using h

lemma norm_dvd_sq {z : GaussianInt} {m : ℕ} (h : z ∣ (m : GaussianInt)) :
    z.norm.natAbs ∣ m^2 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w.norm.natAbs, ?_⟩
  have he := congrArg (fun t : GaussianInt => t.norm.natAbs) hw
  simpa [sq, Int.natAbs_mul] using he

lemma scalar_split {a b m n : ℕ} (h : m.Coprime n) (ha : a ∣ m^2) (hb : b ∣ n^2)
    (he : a*b = m*n) : a = m := by
  apply Nat.dvd_antisymm
  · apply ((h.pow_left 2).coprime_dvd_left ha).dvd_of_dvd_mul_right
    rw [← he]
    exact dvd_mul_right _ _
  · apply ((h.pow_right 2).coprime_dvd_right hb).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_right _ _

lemma primary_factor {z : GaussianInt} {m n : ℕ} (hz : Primary z) (hc : m.Coprime n)
    (hn : z.norm.natAbs = m*n) :
    ∃ v w : GaussianInt, Primary v ∧ Primary w ∧ v.norm.natAbs = m ∧ w.norm.natAbs = n ∧ z = v*w := by
  have hd : z ∣ (m : GaussianInt)*(n : GaussianInt) := by
    rw [← Nat.cast_mul, ← hn, GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
    exact dvd_mul_right _ _
  obtain ⟨v,w,hv,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  simp only [Zsqrtd.norm_mul, Int.natAbs_mul] at hn
  have hvm := scalar_split hc (norm_dvd_sq hv) (norm_dvd_sq hw) hn
  have hwn := scalar_split hc.symm (norm_dvd_sq hw) (norm_dvd_sq hv)
    (by simpa only [mul_comm] using hn)
  have ho := primary_odd_norm hz
  rw [Zsqrtd.norm_mul, Int.mul_emod] at ho
  have hvodd : v.norm % 2 = 1 := by
    by_contra he
    have e : v.norm % 2 = 0 := by omega
    simp [e] at ho
  obtain ⟨t,ht,htv⟩ := exists_primary_associate v hvodd
  have htvn := Zsqrtd.norm_eq_of_associated (by decide : (-1:ℤ) ≤ 0) htv
  obtain ⟨u,hu⟩ := htv
  have he : v*w = t*(u*w) := by rw [← hu, mul_assoc]
  have hwu := (primary_mul_iff ht).mp (he ▸ hz)
  have hun := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) (u:GaussianInt)).mpr u.isUnit
  refine ⟨t, u*w, ht, hwu, by simpa only [htvn] using hvm, ?_, he⟩
  simpa only [Zsqrtd.norm_mul, hun, one_mul] using hwn

lemma primary_factor_unique {v w v' w' : GaussianInt} (hv : Primary v) (hv' : Primary v')
    (hc : Nat.Coprime v.norm.natAbs w.norm.natAbs) (hvm : v.norm.natAbs = v'.norm.natAbs)
    (hwn : w.norm.natAbs = w'.norm.natAbs) (he : v*w = v'*w') : v = v' ∧ w = w' := by
  have h₁ : v ∣ v' := (coprime_of_norms (hwn ▸ hc)).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right v w)
  have h₂ : v' ∣ v := (coprime_of_norms (hvm ▸ hc)).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right v' w')
  have h := primary_associated_eq hv hv' (associated_of_dvd_dvd h₁ h₂)
  subst v'
  have h0 : v ≠ 0 := by intro e; simp [e] at hv; have := primary_odd_norm hv; simp at this
  exact ⟨rfl,mul_left_cancel₀ h0 he⟩

lemma shell_finite (n : ℕ) :
    {z : GaussianInt | Primary z ∧ z.norm.natAbs = n}.Finite := by
  let box := Set.Icc (-((n:ℤ)+1)) ((n:ℤ)+1)
  have hf : box.Finite := Set.finite_Icc _ _
  apply ((hf.prod hf).image (fun ab : ℤ × ℤ => (⟨ab.1, ab.2⟩ : GaussianInt))).subset
  rintro ⟨a,b⟩ ⟨-, hn⟩
  have h := GaussianInt.abs_natCast_norm (⟨a,b⟩ : GaussianInt)
  rw [hn, norm_sq] at h
  change (n:ℤ) = a^2 + b^2 at h
  refine ⟨(a,b), ⟨?_,?_⟩,rfl⟩
  · constructor <;> nlinarith [sq_nonneg (a-1),sq_nonneg (a+1),sq_nonneg b,sq_nonneg a]
  · constructor <;> nlinarith [sq_nonneg (b-1),sq_nonneg (b+1),sq_nonneg b,sq_nonneg a]

noncomputable def shell (n : ℕ) : Finset GaussianInt := (shell_finite n).toFinset

lemma mem_shell {z : GaussianInt} {n : ℕ} : z ∈ shell n ↔ Primary z ∧ z.norm.natAbs = n :=
  (shell_finite n).mem_toFinset

noncomputable def mass (n : ℕ) : GaussianInt := ∑ z ∈ shell n, z

theorem mass_mul {m n : ℕ} (hc : m.Coprime n) : mass (m*n) = mass m * mass n := by
  classical
  unfold mass
  simp only [Finset.sum_mul, Finset.mul_sum]
  symm
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun p _ => p.1*p.2)
  · rintro ⟨v,w⟩ hvw
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hvw
    obtain ⟨hvp,hvn⟩ := mem_shell.mp hv
    obtain ⟨hwp,hwn⟩ := mem_shell.mp hw
    exact mem_shell.mpr ⟨(primary_mul_iff hvp).mpr hwp, by simp [hvn,hwn,Int.natAbs_mul,mul_comm]⟩
  · rintro ⟨v,w⟩ hvw ⟨v',w'⟩ hvw' he
    simp only [Finset.mem_product,mem_shell] at hvw hvw'
    have h := primary_factor_unique hvw.1.1 hvw'.1.1 (by simpa only [hvw.1.2,hvw.2.2] using hc.symm)
      (hvw.1.2.trans hvw'.1.2.symm) (hvw.2.2.trans hvw'.2.2.symm) he
    exact Prod.ext h.1 h.2
  · intro z hz
    obtain ⟨hP, hn⟩ := mem_shell.mp hz
    obtain ⟨v,w,hv,hw,hvm,hwn,he⟩ := primary_factor hP hc.symm (by simpa only [mul_comm] using hn)
    exact ⟨(v,w),Finset.mem_product.mpr ⟨mem_shell.mpr ⟨hv,hvm⟩,mem_shell.mpr ⟨hw,hwn⟩⟩,he.symm⟩
  · intro p _
    exact mul_comm _ _

theorem mass_real (n : ℕ) : (mass n).im = 0 := by
  have hs : star (mass n) = mass n := by
    unfold mass
    rw [star_sum]
    apply Finset.sum_bij (fun z _ => star z)
    · intro z hz
      obtain ⟨hP,hn⟩ := mem_shell.mp hz
      exact mem_shell.mpr ⟨primary_star hP, by simpa using hn⟩
    · intro _ _ _ _ h
      exact star_injective h
    · intro z hz
      obtain ⟨hP,hn⟩ := mem_shell.mp hz
      exact ⟨star z,mem_shell.mpr ⟨primary_star hP,by simpa using hn⟩,star_star _⟩
    · intro _ _; rfl
  have := congrArg Zsqrtd.im hs
  change -(mass n).im = (mass n).im at this
  omega

theorem coefficient_mul {m n : ℕ} (hc : m.Coprime n) :
    (mass (m*n)).re = (mass m).re * (mass n).re := by simp [mass_mul hc,mass_real]

end TunnellGaussian

namespace TunnellGaussian

open GaussianInt Finset

lemma norm_product (z : GaussianInt) : z * star z = (z.norm.natAbs : GaussianInt) := by
  rw [GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]

lemma unit_of_norm_one {z : GaussianInt} (h : z.norm.natAbs = 1) : IsUnit z := by
  apply (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mp
  have h' := GaussianInt.abs_natCast_norm z
  simpa [h] using h'.symm

lemma norm_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime) (h : z.norm.natAbs = p) : Prime z := by
  apply Irreducible.prime
  constructor
  · intro hu
    have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) z).mpr hu
    simp [hn] at h
    exact hp.ne_one h.symm
  · intro a b hab
    rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul] at h
    rcases hp.eq_one_or_self_of_dvd _ (h ▸ dvd_mul_right _ _) with hh | hh
    · exact Or.inl (unit_of_norm_one hh)
    · exact Or.inr (unit_of_norm_one (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [hh] using h)))

lemma mem_shell_image {r : GaussianInt} {p n : ℕ} (hr : Primary r) (hrn : r.norm.natAbs = p)
    (hp : 0 < p) (z : GaussianInt) :
    z ∈ (shell n).image (r * ·) ↔ z ∈ shell (p*n) ∧ r ∣ z := by
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hw, hwn⟩ := mem_shell.mp hw
    exact ⟨mem_shell.mpr ⟨(primary_mul_iff hr).mpr hw, by simp [Int.natAbs_mul, hrn, hwn]⟩,
      dvd_mul_right _ _⟩
  · rintro ⟨hz, w, rfl⟩
    obtain ⟨hz, hn⟩ := mem_shell.mp hz
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, hrn] at hn
    exact Finset.mem_image.mpr ⟨w, mem_shell.mpr ⟨(primary_mul_iff hr).mp hz,
      Nat.eq_of_mul_eq_mul_left hp hn⟩, rfl⟩

lemma shell_sum_image (r : GaussianInt) (hr : r ≠ 0) (n : ℕ) :
    ∑ z ∈ (shell n).image (r * ·), z = r * mass n := by
  rw [Finset.sum_image (by intro a _ b _ h; exact mul_left_cancel₀ hr h)]
  exact (Finset.mul_sum ..).symm

lemma norm_dvd_by_prime {p : ℕ} {r z : GaussianInt} (hr : Prime r) (hrp : r ∣ (p : GaussianInt))
    (hz : p ∣ z.norm.natAbs) : r ∣ z ∨ star r ∣ z := by
  have h : r ∣ z * star z := (norm_product z).symm ▸ hrp.trans (Nat.cast_dvd_cast hz)
  rcases hr.dvd_mul.mp h with h | h
  · exact Or.inl h
  · obtain ⟨a, ha⟩ := h
    right
    exact ⟨star a, by simpa [mul_comm] using congrArg star ha⟩

lemma split_recurrence {r : GaussianInt} {p : ℕ} (hp : p.Prime) (hr : r ∈ shell p)
    (hne : r ≠ star r) (hsm : mass p = r + star r) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  classical
  obtain ⟨hP,hn⟩ := mem_shell.mp hr
  have hPs := primary_star hP
  have hns : (star r).norm.natAbs = p := by simpa using hn
  have hprime := norm_prime hp hn
  have hsprime := norm_prime hp hns
  have fact : r * star r = (p : GaussianInt) := by rw [norm_product,hn]
  have hno : ¬star r ∣ r := fun h => hne (primary_associated_eq hPs hP
    (hsprime.associated_of_dvd hprime h)).symm
  let B := (shell (p^(k+1))).image (r * ·)
  let C := (shell (p^(k+1))).image (star r * ·)
  have hmB (z : GaussianInt) : z ∈ B ↔ z ∈ shell (p^(k+2)) ∧ r ∣ z := by
    simpa only [B, pow_succ' p (k+1)] using mem_shell_image hP hn hp.pos z (n := p^(k+1))
  have hmC (z : GaussianInt) : z ∈ C ↔ z ∈ shell (p^(k+2)) ∧ star r ∣ z := by
    simpa only [C, pow_succ' p (k+1)] using mem_shell_image hPs hns hp.pos z (n := p^(k+1))
  have hUnion : B ∪ C = shell (p^(k+2)) := by
    ext z
    rw [mem_union,hmB,hmC]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hz
      have hnz := (mem_shell.mp hz).2
      rcases norm_dvd_by_prime hprime (fact ▸ dvd_mul_right r (star r)) (z := z)
          (by rw [hnz]; exact dvd_pow_self p (by omega)) with hv | hv
      · exact Or.inl ⟨hz,hv⟩
      · exact Or.inr ⟨hz,hv⟩
  have hInt : B ∩ C = (shell (p^k)).image ((p : GaussianInt) * ·) := by
    have hpP : Primary (p : GaussianInt) := fact ▸ (primary_mul_iff hP).mpr hPs
    have hpn : (p : GaussianInt).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
    ext z
    rw [mem_inter,hmB,hmC,mem_shell_image hpP hpn (pow_pos hp.pos 2), ← pow_add,
        add_comm 2 k]
    constructor
    · rintro ⟨⟨hz, a, rfl⟩, _, h⟩
      obtain ⟨w, rfl⟩ := (hsprime.dvd_mul.mp h).resolve_left hno
      exact ⟨hz, w, by rw [← fact, mul_assoc]⟩
    · rintro ⟨hz, h⟩
      rw [← fact] at h
      exact ⟨⟨hz,(dvd_mul_right _ _).trans h⟩,hz,(dvd_mul_left _ _).trans h⟩
  have eqn := Finset.sum_union_inter (s₁ := B) (s₂ := C) (f := fun z => z)
  rw [hUnion, hInt, shell_sum_image _ (Nat.cast_ne_zero.mpr hp.ne_zero)] at eqn
  change mass _ + _ = _ + _ at eqn
  dsimp only [B,C] at eqn
  rw [shell_sum_image _ hprime.ne_zero, shell_sum_image _ hsprime.ne_zero] at eqn
  rw [hsm, add_mul]
  exact eq_sub_of_add_eq eqn

lemma inert_recurrence (p : ℕ) (hp : p.Prime) (h3 : p % 4 = 3) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hprime := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr h3
  have hall (z : GaussianInt) (h : p ∣ z.norm.natAbs) : (p : GaussianInt) ∣ z := by
    rcases norm_dvd_by_prime hprime dvd_rfl h with h' | h'
    · exact h'
    · simpa using h'
  have hP : Primary (-(p : GaussianInt)) := by
    rw [primary_iff]
    change (-(0 : ℤ)) % 2 = 0 ∧ (-(p:ℤ) + -0) % 4 = 1
    omega
  have hN : (-(p : GaussianInt)).norm.natAbs = p^2 := by simp [sq, Int.natAbs_mul]
  have h0 : shell p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨_,hn⟩ := mem_shell.mp hz
    obtain ⟨a,ha⟩ := hall z (hn ▸ dvd_rfl)
    have h : p^2 ∣ p := by
      refine ⟨a.norm.natAbs, ?_⟩
      rw [ha] at hn
      simpa [sq, Int.natAbs_mul] using hn.symm
    have := Nat.le_of_dvd hp.pos h
    nlinarith [hp.two_le]
  have hi : shell (p^(k+2)) = (shell (p^k)).image ((-(p : GaussianInt)) * ·) := by
    ext z
    rw [mem_shell_image hP hN (pow_pos hp.pos 2), ← pow_add, add_comm 2 k]
    refine ⟨fun hz => ⟨hz,?_⟩, And.left⟩
    apply neg_dvd.mpr
    apply hall
    rw [(mem_shell.mp hz).2]
    exact dvd_pow_self p (by omega)
  have hem : mass p = 0 := by simp [mass,h0]
  have hmass : mass (p^(k+2)) = -(p : GaussianInt) * mass (p^k) := by
    unfold mass at *
    rw [hi, shell_sum_image _ (by exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))]
    rfl
  simp [hmass,hem]


lemma shell_split_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hz : z ∈ shell p) :
    shell p = {z, star z} := by
  have ⟨hzP,hn⟩ := mem_shell.mp hz
  have hstar : star z ∈ shell p := mem_shell.mpr ⟨primary_star hzP, by simpa using hn⟩
  ext w
  constructor
  · intro hw
    obtain ⟨hwP,hwn⟩ := mem_shell.mp hw
    have hwprim := norm_prime hp hwn
    have hzprim := norm_prime hp hn
    have hstprim := norm_prime hp (mem_shell.mp hstar).2
    have H : w ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, ← GaussianInt.natCast_natAbs_norm, hn, ← hwn,
        GaussianInt.natCast_natAbs_norm, Zsqrtd.norm_eq_mul_conj]
      exact dvd_mul_right _ _
    rcases hwprim.dvd_or_dvd H with h | h
    · have := primary_associated_eq hwP hzP (hwprim.associated_of_dvd hzprim h)
      simp [this]
    · have := primary_associated_eq hwP (primary_star hzP)
        (hwprim.associated_of_dvd hstprim h)
      simp [this]
  · simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl) <;> assumption

lemma distinct_star_of_prime {p : ℕ} (hp : p.Prime) {z : GaussianInt} (hn : z.norm.natAbs = p) :
    z ≠ star z := by
  intro e
  have h := congrArg Zsqrtd.im e
  change z.im = -z.im at h
  have hi : z.im = 0 := by omega
  rw [norm_sq, hi, zero_pow (by decide : 2 ≠ 0), add_zero, Int.natAbs_pow] at hn
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (show (z.re.natAbs ^ 2).Prime by rwa [hn])

theorem mass_prime_power (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) :
    mass (p^(k+2)) = mass p * mass (p^(k+1)) - (p : GaussianInt)*mass (p^k) := by
  by_cases h3 : p % 4 = 3
  · exact inert_recurrence p hp h3 k
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq h3
  let w : GaussianInt := ⟨a,b⟩
  have hw : w.norm = p := by
    rw [norm_sq]
    change (a : ℤ)^2 + (b : ℤ)^2 = p
    exact_mod_cast hab
  obtain ⟨r, hr, he⟩ := exists_primary_associate w (by
    rw [hw]; exact_mod_cast hp.eq_two_or_odd.resolve_left hodd)
  have hn : r.norm.natAbs = p := by
    rw [Zsqrtd.norm_eq_of_associated (by decide : (-1 : ℤ) ≤ 0) he,hw,Int.natAbs_natCast]
  have hr' := mem_shell.mpr (And.intro hr hn)
  have hne := distinct_star_of_prime hp hn
  apply split_recurrence hp hr' hne _ k
  simp [mass, shell_split_prime hp hr', hne]

theorem coefficient_prime_power (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (k : ℕ) :
    (mass (p^(k+2))).re =
      (mass p).re * (mass (p^(k+1))).re - (p : ℤ) * (mass (p^k)).re := by
  rw [mass_prime_power p hp hodd k]
  simp [mass_real]

end TunnellGaussian

/-
# Local properties of the congruent-number curves
-/

namespace TunnellCoates

open WeierstrassCurve WeierstrassCurve.Affine

def E {K : Type*} [CommRing K] (n : K) : WeierstrassCurve K := ⟨0,0,0,-n^2,0⟩

lemma E_discriminant {K : Type*} [CommRing K] (n : K) : (E n).Δ = 64*n^6 := by
  simp [E, Δ, b₂,b₄,b₆,b₈]
  ring

lemma E_equation {K : Type*} [CommRing K] (n x y : K) :
    (E n).toAffine.Equation x y ↔ y^2 = x^3-n^2*x := by
  simp [Affine.equation_iff, E, sub_eq_add_neg]

lemma E_elliptic {K : Type*} [Field K] {n : K} (h2 : (2:K) ≠ 0) (hn : n ≠ 0) :
    (E n).IsElliptic := by
  constructor
  rw [E_discriminant, show (64:K)=(2:K)^6 by norm_num, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hn)

lemma card_points {K : Type*} [Field K] [Fintype K] [DecidableEq K] (n : K)
    [(E n).IsElliptic] : Nat.card (E n).toAffine.Point =
    (Finset.univ.filter (fun xy : K × K => xy.2^2 = xy.1^3-n^2*xy.1)).card + 1 := by
  classical
  have eqv := (E n).toAffine.pointEquiv.trans
    ((Equiv.subtypeEquivRight (fun xy : K×K => E_equation n xy.1 xy.2)).optionCongr)
  calc
    _ = Nat.card (Option {xy : K×K // xy.2^2 = xy.1^3-n^2*xy.1}) := Nat.card_congr eqv
    _ = _ := by simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma eight_dvd_of_four_two {G : Type*} [AddCommGroup G] (P Q : G)
    (h4 : (4:ℕ) • P = 0) (hp : (2:ℕ) • P ≠ 0) (hq : (2:ℕ) • Q = 0)
    (hq0 : Q ≠ 0) (hdiff : Q ≠ (2:ℕ) • P) : 8 ∣ Nat.card G := by
  have hord : addOrderOf P = 4 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul (by decide) h4
    intro p hp' hdiv
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp
      (hp'.dvd_of_dvd_pow (by simpa using hdiv : p ∣ 2^2))
    subst p
    exact hp
  let H := AddSubgroup.zmultiples P
  have hnon : Q ∉ H := by
    rintro ⟨m,hm⟩
    have hred : (m % 4) • P = Q := by
      simpa [hord, hm] using (mod_addOrderOf_zsmul P m)
    have hlo := Int.emod_nonneg m (by decide : (4:ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos m (by decide : 0 < (4:ℤ))
    generalize hr : m % 4 = a at hred hlo hhi
    interval_cases a
    · exact hq0 (by simpa using hred.symm)
    · have hPQ : P = Q := by simpa using hred
      exact hp (hPQ ▸ hq)
    · exact hdiff (by exact_mod_cast hred.symm)
    · have h6 : (6:ℕ) • P = 0 := by
        calc _ = (2:ℕ) • ((3:ℕ) • P) := by rw [← mul_smul]; rfl
             _ = (2:ℕ) • Q := by rw [show (3:ℕ) • P = Q by exact_mod_cast hred]
             _ = 0 := hq
      change (4+2:ℕ) • P = 0 at h6
      rw [add_smul, h4, zero_add] at h6
      exact hp h6
  have hco : addOrderOf (Q : G ⧸ H) = 2 :=
    addOrderOf_eq_prime (by simpa only [← QuotientAddGroup.mk_nsmul, hq, QuotientAddGroup.mk_zero])
      (fun h => hnon ((QuotientAddGroup.eq_zero_iff _).mp h))
  have hdiv := addOrderOf_dvd_natCard (Q : G ⧸ H)
  rw [hco] at hdiv
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H, Nat.card_zmultiples, hord]
  omega


lemma eight_dvd_points_base (p : ℕ) [Fact p.Prime] (hp : p%4=1) :
    8 ∣ ((Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2^2 = xy.1^3-xy.1)).card + 1) := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  let W := E (1 : ZMod p)
  have : W.IsElliptic := E_elliptic h2 one_ne_zero
  obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hi2 : i^2 = -1 := by simpa [pow_two] using hi.symm
  have hy : (1-i : ZMod p) ≠ 0 := by
    intro h
    have hii : i=1 := (sub_eq_zero.mp h).symm
    rw [hii, one_pow] at hi2
    apply h2
    linear_combination hi2
  have H0 : W.toAffine.Equation 0 0 := by simp [W, E]
  have HQ : W.toAffine.Equation 1 0 := by simp [W, E_equation]
  have HP : W.toAffine.Equation i (1-i) := by
    rw [E_equation]; linear_combination -(i-1)*hi2
  let R := Affine.Point.mk H0
  let Q := Affine.Point.mk HQ
  let P := Affine.Point.mk HP
  have hR : R ≠ 0 := Affine.Point.some_ne_zero _
  have hQ : Q ≠ 0 := Affine.Point.some_ne_zero _
  have hQR : Q ≠ R := by
    change Affine.Point.some _ _ _ ≠ Affine.Point.some _ _ _
    simp
  have r2 : (2:ℕ) • R=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W, E, Affine.negY]
  have q2 : (2:ℕ) • Q=0 := by
    rw [two_nsmul]; apply Affine.Point.add_self_of_Y_eq; simp [W, E, Affine.negY]
  have hneg : 1-i ≠ W.toAffine.negY i (1-i) := by
    simp only [W,E,Affine.negY,zero_mul,sub_zero]
    intro h
    apply (mul_ne_zero h2 hy)
    linear_combination h
  have hs : W.toAffine.slope i i (1-i) (1-i) = -(1+i) := by
    rw [Affine.slope_of_Y_ne rfl hneg]
    apply (div_eq_iff (sub_ne_zero.mpr hneg)).mpr
    simp only [W,E,Affine.negY,zero_mul,mul_zero,add_zero,sub_zero,one_pow]
    linear_combination hi2
  have hx : W.toAffine.addX i i (-(1+i)) = 0 := by
    simp only [W,E,Affine.addX,zero_mul,add_zero,sub_zero]
    linear_combination hi2
  have hh : (2:ℕ) • P = R := by
    rw [two_nsmul]
    change Affine.Point.some _ _ _ + Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.add_self_of_Y_ne hneg]
    simp only [Affine.Point.some.injEq, hs, hx, true_and]
    simp only [Affine.addY, Affine.negAddY, hx]
    simp only [W,E,Affine.negY,zero_mul,sub_zero]
    linear_combination -hi2
  have h4 : (4:ℕ) • P = 0 := by simpa only [show (4:ℕ)=2*2 by decide, mul_smul, hh] using r2
  have he := eight_dvd_of_four_two P Q h4 (hh ▸ hR) q2 hQ (hh ▸ hQR)
  rw [card_points] at he
  simpa using he

end TunnellCoates

/- The quartic Jacobi sum for the split primes of the congruent-number base curve. -/

namespace TunnellSplit

open Finset
open scoped ComplexConjugate

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def phi (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

@[simp] lemma phi_apply (a : F) : phi F a = (quadraticChar F a : ℂ) := rfl

lemma phi_square : phi F ^ 2 = 1 := by
  ext x
  rw [MulChar.pow_apply_coe, phi_apply, MulChar.one_apply x.isUnit]
  exact_mod_cast quadraticChar_sq_one x.ne_zero

lemma quadratic_unique {χ ψ : MulChar F ℂ}
    (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (hc : χ ≠ 1) (hd : ψ ≠ 1) : χ = ψ := by
  let e := MulChar.equiv_rootsOfUnity F ℂ
  let h : MulChar F ℂ →* ℂ := (Units.coeHom ℂ).comp
    ((rootsOfUnity (Fintype.card Fˣ) ℂ).subtype.comp e.toMonoidHom)
  have hi : Function.Injective h := Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  have hn (a : MulChar F ℂ) (ha : a^2 = 1) (hb : a ≠ 1) : h a = -1 := by
    apply (sq_eq_one_iff.mp (show (h a)^2 = 1 by rw [← map_pow, ha, map_one])).resolve_left
    exact fun he => hb (hi (he.trans h.map_one.symm))
  exact hi ((hn χ hχ hc).trans (hn ψ hψ hd).symm)

theorem quartic_exists (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    ∃ χ : MulChar (ZMod p) ℂ, orderOf χ = 4 ∧ χ ^ 2 = phi (ZMod p) := by
  have hd : 4 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨χ, hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hd Complex.isPrimitiveRoot_I
  refine ⟨χ, hχ, quadratic_unique ?_ phi_square ?_ ?_⟩
  · rw [← pow_mul, show 2 * 2 = 4 by decide, ← hχ, pow_orderOf_eq_one]
  · intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hχ] at this
    omega
  · apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    apply quadraticChar_ne_one
    rw [ZMod.ringChar_zmod_n]; omega

lemma square_grouping (hc : ringChar F ≠ 2) (f : F → ℂ) :
    ∑ x : F, f (x^2) = ∑ y : F, (1 + phi F y) * f y := by
  classical
  calc
    _ = ∑ y : F, ∑ x ∈ univ.filter (fun x : F => x^2 = y), f (x^2) := by
      rw [sum_fiberwise_of_maps_to (fun x _ => mem_univ (x^2))]
    _ = _ := by
      apply sum_congr rfl
      intro y _
      have he : ∑ x ∈ univ.filter (fun x : F => x^2 = y), f (x^2) =
          ∑ _x ∈ univ.filter (fun x : F => x^2 = y), f y :=
        sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2)
      rw [he, sum_const, nsmul_eq_mul]
      have h := quadraticChar_card_sqrts hc y
      rw [Set.toFinset_ofPred] at h
      have hc' : ((univ.filter (fun x : F => x^2 = y)).card : ℂ) = phi F y + 1 := by
        rw [phi_apply]; exact_mod_cast h
      rw [hc', add_comm]

theorem trace_jacobi (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1)
    (χ : MulChar (ZMod p.val) ℂ) (hχ : χ ^ 2 = phi (ZMod p.val)) :
    let a : ℤ := (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card
    (a : ℂ) = -(jacobiSum χ (phi (ZMod p.val)) + jacobiSum (χ^3) (phi (ZMod p.val))) := by
  let F := ZMod p.val
  have hp2 : p.val ≠ 2 := by omega
  have hc : ringChar (ZMod p.val) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp2
  have hn : quadraticChar (ZMod p.val) (-1) = 1 := by
    simpa only [legendreSym, Int.cast_neg, Int.cast_one] using
      (legendreSym.at_neg_one hp2).trans (ZMod.χ₄_nat_one_mod_four hp)
  have hφ (x : ZMod p.val) : phi (ZMod p.val) x = χ x ^ 2 := by
    rw [← hχ, MulChar.pow_apply' _ (by decide : 2 ≠ 0)]
  have hf (x : ZMod p.val) : (quadraticChar (ZMod p.val) (x^3 - x) : ℂ) =
      χ (x^2) * phi (ZMod p.val) (1-x^2) := by
    rw [show x^3 - x = (-1) * x * (1-x^2) by ring, map_mul, map_mul, hn, one_mul, Int.cast_mul,
      ← phi_apply, ← phi_apply, hφ x, map_pow]
  have ht := OMA.R_CongruentNumber_Tunnell_even_R1.trace_eq_neg_sum 1 p hp2
  simp only [Nat.cast_one, one_pow, one_mul] at ht
  dsimp only
  rw [ht, Int.cast_neg, Int.cast_sum]
  simp_rw [hf]
  rw [square_grouping hc (fun x => χ x * phi (ZMod p.val) (1-x))]
  congr 1
  rw [jacobiSum, jacobiSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [hφ y, MulChar.pow_apply' _ (by decide : 3 ≠ 0)]
  ring

open GaussianInt in
lemma jacobi_is_gaussian {χ : MulChar F ℂ} (hχ : χ ^ 4 = 1) :
    ∃ g : GaussianInt, (g : ℂ) = jacobiSum χ (phi F) := by
  have hφ : (phi F) ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, phi_square, one_pow]
  have hm := jacobiSum_mem_algebraAdjoin_of_pow_eq_one hχ hφ Complex.isPrimitiveRoot_I
  let e := GaussianInt.toComplex.toIntAlgHom
  have H : Algebra.adjoin ℤ ({Complex.I} : Set ℂ) ≤ e.range := by
    apply Algebra.adjoin_le
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    refine ⟨⟨0, 1⟩, ?_⟩
    change ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I
    simp [GaussianInt.toComplex_def']
  exact H hm

omit [DecidableEq F] in
lemma conj_jacobi (χ ψ : MulChar F ℂ) :
    conj (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
  unfold jacobiSum
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  rw [map_mul]
  exact congrArg₂ (· * ·) (χ.star_apply' _) (ψ.star_apply' _)

theorem split_trace_norm (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1) :
    let t : ℤ := (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card
    ∃ a b : ℤ, t = 2 * a ∧ a^2 + b^2 = p.val := by
  dsimp only
  obtain ⟨χ, ho, hχ⟩ := quartic_exists p.val hp
  let ψ := phi (ZMod p.val)
  have h4 : χ ^ 4 = 1 := ho ▸ pow_orderOf_eq_one χ
  have h3 : χ ^ 3 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    exact h4
  have hψ : ψ⁻¹ = ψ := by
    symm; apply eq_inv_of_mul_eq_one_left
    rw [← pow_two]; exact phi_square
  have hne {k : ℕ} (hk : ¬ 4 ∣ k) : χ ^ k ≠ 1 := by
    intro h
    exact hk (ho ▸ orderOf_dvd_of_pow_eq_one h)
  have hc : ringChar ℂ ≠ ringChar (ZMod p.val) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact p.property.ne_zero.symm
  have hn := jacobiSum_mul_jacobiSum_inv (F' := ℂ) hc
    (χ := χ) (φ := ψ) (by simpa using hne (k := 1) (by decide))
    (by simpa only [ψ, ← hχ] using hne (k := 2) (by decide))
    (by change χ * phi (ZMod p.val) ≠ 1; rw [← hχ, ← pow_succ']; exact hne (by decide))
  rw [← conj_jacobi, ZMod.card] at hn
  have ht := trace_jacobi p hp χ hχ
  change _ = -(jacobiSum χ ψ + jacobiSum (χ^3) ψ) at ht
  have hh : jacobiSum χ⁻¹ ψ = conj (jacobiSum χ ψ) := by rw [conj_jacobi, hψ]
  rw [h3, hh] at ht
  obtain ⟨g, hg⟩ := jacobi_is_gaussian h4
  change (g : ℂ) = jacobiSum χ ψ at hg
  rw [← hg, GaussianInt.toComplex_def₂] at hn ht
  refine ⟨-g.re, g.im, ?_, ?_⟩
  · have ht' := congrArg Complex.re ht
    simp only [Complex.intCast_re, Complex.neg_re, Complex.add_re, Complex.conj_re] at ht'
    norm_cast at ht'
    rw [Int.subNatNat_eq_coe] at ht'
    linarith
  · have hn' := congrArg Complex.re hn
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.natCast_re] at hn'
    norm_cast at hn'
    nlinarith

end TunnellSplit

/- The Frobenius trace of every congruent-number twist vanishes at primes 3 modulo 4. -/

namespace TunnellInert

open Finset Polynomial

theorem eta_zero_of_mod_four {m : ℕ} (hm : m % 4 ≠ 1) :
    (X * ∏ k ∈ Icc 1 m, ((1 - (X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff m = 0 := by
  cases m with
  | zero => simp
  | succ d =>
    let P : ℤ[X] := ∏ k ∈ Icc 1 (d+1), ((1-X^k)^2 * (1-X^(2*k))^2)
    have hP : (expand ℤ 4) P =
        ∏ k ∈ Icc 1 (d+1), ((1-(X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2) := by
      dsimp only [P]
      simp only [map_prod, map_mul, map_pow, map_sub, map_one, expand_X, ← pow_mul,
        ← Nat.mul_assoc]
    rw [← hP, Polynomial.coeff_X_mul, Polynomial.coeff_expand (by decide : 0 < 4)]
    exact if_neg (by omega)

theorem inert_trace_zero (n : ℕ) (p : Nat.Primes) (hp : p.val % 4 = 3) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - (n : ZMod p.val)^2 * xy.1)).card = 0 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have hp' : p.val ≠ 2 := by omega
  let f (x : ZMod p.val) := quadraticChar (ZMod p.val) (x^3 - (n : ZMod p.val)^2*x)
  have hchi : quadraticChar (ZMod p.val) (-1) = -1 := by
    simpa only [legendreSym, Int.cast_neg, Int.cast_one] using
      ((legendreSym.at_neg_one hp').trans (ZMod.χ₄_nat_three_mod_four hp))
  have hf (x : ZMod p.val) : f (-x) = - f x := by
    dsimp only [f]
    rw [show (-x)^3-(n : ZMod p.val)^2 * (-x) = (-1)*(x^3-(n : ZMod p.val)^2*x) by ring,
      map_mul, hchi, neg_one_mul]
  have hsum := Equiv.sum_comp (Equiv.neg (ZMod p.val)) f
  change (∑ x : ZMod p.val, f (-x)) = ∑ x : ZMod p.val, f x at hsum
  simp_rw [hf, Finset.sum_neg_distrib] at hsum
  have ht := OMA.R_CongruentNumber_Tunnell_even_R1.trace_eq_neg_sum n p hp'
  change _ = - ∑ x : ZMod p.val, f x at ht
  omega

theorem inert_coefficient_eq_trace (p : Nat.Primes) (hp : p.val % 4 = 3) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    (X * ∏ k ∈ Icc 1 p.val, ((1 - (X : ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff p.val =
    (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  rw [eta_zero_of_mod_four (by omega)]
  simpa only [Nat.cast_one, one_pow, one_mul] using (inert_trace_zero 1 p hp).symm

end TunnellInert

/- Identification of the coefficient of the Gaussian Hecke theta series at every odd prime. -/

namespace TunnellSplitMass

open Finset TunnellGaussian

lemma trace_primary {a b : ℤ} (h : (8 : ℤ) ∣ a^2 + b^2 + 1 - 2*a) :
    Primary (⟨a,b⟩ : GaussianInt) := by
  rw [primary_iff]
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h
  push_cast at hh
  have finite_check : ∀ x y : ZMod 8, x^2 + y^2 + 1 - 2*x = 0 →
      y.val % 2 = 0 ∧ (x.val + y.val) % 4 = 1 := by decide
  obtain ⟨he,hr⟩ := finite_check _ _ hh
  have ha := ZMod.val_intCast (n := 8) a
  have hb := ZMod.val_intCast (n := 8) b
  change b%2 = 0 ∧ (a+b)%4 = 1
  omega

lemma primary_trace_exists (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1) :
    ∃ z ∈ shell p.val,
      (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2 = xy.1^3 - xy.1)).card = 2 * z.re := by
  obtain ⟨a,b,ht,hn⟩ := TunnellSplit.split_trace_norm p hp
  have hd := TunnellCoates.eight_dvd_points_base p.val hp
  have h : (8 : ℤ) ∣ a^2 + b^2 + 1 - 2*a := by
    obtain ⟨k,hk⟩ := hd
    refine ⟨k, ?_⟩
    rw [hn, ← ht]
    omega
  have hz : (⟨a,b⟩ : GaussianInt).norm = p.val := by rw [norm_sq]; exact hn
  exact ⟨⟨a,b⟩, mem_shell.mpr ⟨trace_primary h, by simp [hz]⟩, ht⟩

theorem trace_mass_split (p : Nat.Primes) [Fact p.val.Prime] (hp : p.val % 4 = 1) :
    (mass p.val).re = (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  classical
  obtain ⟨z,hz,ht⟩ := primary_trace_exists p hp
  unfold mass
  rw [shell_split_prime p.property hz, sum_pair (distinct_star_of_prime p.property (mem_shell.mp hz).2), ht]
  change z.re + z.re = 2 * z.re
  ring

lemma shell_mod_four {n : ℕ} (hn : n % 4 = 3) : shell n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hh := GaussianInt.abs_natCast_norm z
  rw [(mem_shell.mp hz).2, norm_sq] at hh
  have h : ((n : ℕ) : ZMod 4) = 3 := by
    apply ZMod.val_injective 4
    rw [ZMod.val_natCast, hn]
    decide
  have hx := congrArg (fun k : ℤ => (k : ZMod 4)) hh
  push_cast at hx
  rw [h] at hx
  have no_three : ∀ a b : ZMod 4, (3 : ZMod 4) ≠ a^2 + b^2 := by decide
  exact no_three _ _ hx

theorem trace_mass_odd (p : Nat.Primes) (hp : p.val ≠ 2) :
    letI : NeZero p.val := ⟨p.property.ne_zero⟩
    (mass p.val).re = (p.val : ℤ) - (univ.filter (fun xy : ZMod p.val × ZMod p.val =>
      xy.2^2 = xy.1^3 - xy.1)).card := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have ho := p.property.odd_of_ne_two hp
  rcases (show p.val % 4 = 1 ∨ p.val % 4 = 3 by obtain ⟨k,hk⟩ := ho; omega) with h|h
  · exact trace_mass_split p h
  · have ht := TunnellInert.inert_trace_zero 1 p h
    simp only [Nat.cast_one, one_pow, one_mul] at ht
    simp [mass, shell_mod_four h, ht]

end TunnellSplitMass

/- Truncated unary theta identities imply the signed two-dimensional lattice expansion. -/

namespace TunnellJacobiFiniteBridge

open Polynomial Finset

def H1 : Prop := ∀ d : ℕ,
  (X : ℤ[X])^(d+1) ∣
    (∏ t ∈ Icc 1 d, (1-X^(8*t)))^3 -
    ∑ k ∈ range (d+1), C ((-1:ℤ)^k * (2*k+1)) * X^(8*(k+1).choose 2)

def H2 : Prop := ∀ d : ℕ,
  (X : ℤ[X])^(d+1) ∣
    (∏ t ∈ Icc 1 d, (1-X^(4*t)))^2 -
    (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), C (j.negOnePow:ℤ) * X^(4*j.natAbs^2)) *
    ∏ t ∈ Icc 1 d, (1-X^(8*t))

lemma exponent_eq (k : ℕ) : 1+8*(k+1).choose 2 = (2*k+1)^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma unary_to_lattice (h₁ : H1) (h₂ : H2) (d : ℕ) :
    (X * ∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)).coeff d =
      ∑ k ∈ range (d+1), ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
        if (2*k+1)^2 + 4*j.natAbs^2 = d then
            (((k:ℤ)+j).negOnePow : ℤ) * (2*k+1) else 0 := by
  let f (a : ℕ) : ℤ[X] := ∏ t ∈ Icc 1 d, (1-X^(a*t))
  let c (k : ℕ) : ℤ[X] := C ((-1:ℤ)^k*(2*k+1))*X^(8*(k+1).choose 2)
  let g (j : ℤ) : ℤ[X] := C (j.negOnePow:ℤ)*X^(4*j.natAbs^2)
  let S := ∑ k ∈ range (d+1), c k
  let T := ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), g j
  have hc : X^(d+1) ∣ f 8 ^ 3 - S := h₁ d
  have ht : X^(d+1) ∣ f 4 ^ 2 - T * f 8 := h₂ d
  have hd : X^(d+1) ∣ X*f 4^2*f 8^2 - X*S*T := by
    have h := dvd_add (ht.mul_left (X * f 8 ^2)) (hc.mul_left (X*T))
    convert h using 1
    ring
  have he := X_pow_dvd_iff.1 hd d (by omega)
  rw [coeff_sub,sub_eq_zero] at he
  have hf : (∏ t ∈ Icc 1 d, ((1-(X:ℤ[X])^(4*t))^2 * (1-X^(8*t))^2)) =
      f 4^2 * f 8^2 := by simp only [f, prod_mul_distrib, prod_pow]
  rw [hf, ←mul_assoc, he]
  have hm (k : ℕ) (j : ℤ) : (X*c k*g j).coeff d =
    if (2*k+1)^2+4*j.natAbs^2=d then (((k:ℤ)+j).negOnePow:ℤ)*(2*k+1) else 0 := by
    have hp : X*c k*g j = C (((-1:ℤ)^k*(2*k+1))*(j.negOnePow:ℤ)) *
      X^(1+8*(k+1).choose 2+4*j.natAbs^2) := by
      simp only [c,g,map_mul,pow_add,pow_one]
      ring
    rw [hp,exponent_eq,coeff_C_mul_X_pow]
    simp only [Int.negOnePow_add, Units.val_mul, Int.coe_negOnePow_natCast]
    split_ifs <;> first | contradiction | (exfalso; solve_by_elim [Eq.symm]) | ring
  simp only [S,T,mul_sum,sum_mul,finsetSum_coeff,hm]
  exact Finset.sum_comm

end TunnellJacobiFiniteBridge

/- The signed lattice parametrization of the primary Gaussian integers of a fixed norm. -/

namespace TunnellEtaLattice

open Finset TunnellGaussian

def weight (k : ℕ) (j : ℤ) : ℤ := (Int.negOnePow ((k:ℤ)+j) : ℤ) * (2*(k:ℤ)+1)

def encode (k : ℕ) (j : ℤ) : GaussianInt := ⟨weight k j, 2*j⟩

lemma weight_cases (k : ℕ) (j : ℤ) :
    (weight k j = 2*(k:ℤ)+1 ∧ ((k:ℤ)+j)%2=0) ∨
    (weight k j = -(2*(k:ℤ)+1) ∧ ((k:ℤ)+j)%2=1) := by
  rcases Int.even_or_odd ((k:ℤ)+j) with h|h
  · left; rw [weight, Int.negOnePow_even _ h]; simp only [Units.val_one,one_mul,true_and]
    obtain ⟨v,hv⟩ := h; omega
  · right; rw [weight, Int.negOnePow_odd _ h]; simp only [Units.val_one,one_mul,Units.val_neg,neg_mul,true_and]
    obtain ⟨v,hv⟩ := h; omega

lemma primary_encode (k : ℕ) (j : ℤ) : Primary (encode k j) := by
  rw [primary_iff]
  change (2*j)%2=0 ∧ (weight k j+2*j)%4=1
  rcases weight_cases k j with ⟨h,he⟩|⟨h,he⟩ <;> omega

lemma norm_encode (k : ℕ) (j : ℤ) :
    (encode k j).norm = (2*(k:ℤ)+1)^2 + 4*j^2 := by
  rw [norm_sq]
  change (weight k j)^2+(2*j)^2 = _
  rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h] <;> ring

lemma abs_encode (k : ℕ) (j : ℤ) : (encode k j).re.natAbs = 2*k+1 := by
  change (weight k j).natAbs = _
  have hc : 2*(k:ℤ)+1 = ((2*k+1:ℕ):ℤ) := by push_cast; ring
  rcases weight_cases k j with ⟨h,-⟩|⟨h,-⟩ <;> rw [h,hc] <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

lemma encode_injective {k l : ℕ} {j h : ℤ} (e : encode k j = encode l h) : k=l ∧ j=h := by
  have a := congrArg (fun z : GaussianInt => z.re.natAbs) e
  simp only [abs_encode] at a
  have b := congrArg Zsqrtd.im e
  change 2*j=2*h at b
  omega

lemma encode_surjective {z : GaussianInt} (hz : Primary z) :
    ∃ k : ℕ, ∃ j : ℤ, encode k j = z := by
  obtain ⟨hi,hr⟩ := (primary_iff _).mp hz
  let k := z.re.natAbs/2
  let j := z.im/2
  have hj : 2*j = z.im := by dsimp [j]; omega
  have habs : z.re = (z.re.natAbs : ℤ) ∨ z.re = -(z.re.natAbs : ℤ) := Int.natAbs_eq z.re
  have hk : z.re.natAbs = 2*k+1 := by dsimp [k]; omega
  refine ⟨k,j, ?_⟩
  have hp := (primary_iff _).mp (primary_encode k j)
  change _ ∧ (weight k j + 2*j)%4=1 at hp
  ext
  · change weight k j = z.re
    rcases weight_cases k j with ⟨he,-⟩|⟨he,-⟩ <;> omega
  · exact hj

def indices (n : ℕ) : Finset (ℕ × ℤ) :=
  ((range (n+1)) ×ˢ (Icc (-(n:ℤ)) (n:ℤ))).filter (fun kj =>
    (2*(kj.1:ℤ)+1)^2+4*kj.2^2 = n)

lemma indices_iff (n k : ℕ) (j : ℤ) :
    (k,j) ∈ indices n ↔ (2*(k:ℤ)+1)^2+4*j^2 = n := by
  simp only [indices,mem_filter,mem_product,mem_range,mem_Icc]
  refine ⟨And.right, fun h => ⟨⟨?_,?_,?_⟩,h⟩⟩
  · have hk : (k:ℤ) ≤ n := by nlinarith [sq_nonneg (k:ℤ),sq_nonneg j]
    omega
  · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j+1)]
  · nlinarith [sq_nonneg (2*(k:ℤ)+1),sq_nonneg (2*j-1)]

theorem mass_eq_lattice (n : ℕ) :
    (mass n).re = ∑ kj ∈ indices n, weight kj.1 kj.2 := by
  let re : GaussianInt →+ ℤ := { toFun := Zsqrtd.re, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change re (∑ z ∈ shell n, z) = _
  rw [map_sum]
  symm
  apply sum_bij (fun kj _ => encode kj.1 kj.2)
  · rintro ⟨k,j⟩ h
    have hn := (indices_iff _ _ _).mp h
    exact mem_shell.mpr ⟨primary_encode k j, by simp [norm_encode,hn]⟩
  · rintro ⟨k,j⟩ _ ⟨l,h⟩ _ e
    exact Prod.ext (encode_injective e).1 (encode_injective e).2
  · intro z h
    obtain ⟨hz,hn⟩ := mem_shell.mp h
    obtain ⟨k,j,e⟩ := encode_surjective hz
    have h := GaussianInt.abs_natCast_norm z
    rw [hn, ← e, norm_encode] at h
    exact ⟨(k,j),(indices_iff _ _ _).mpr h.symm,e⟩
  · intro _ _; rfl

end TunnellEtaLattice

/- Finite Gaussian binomials and their stabilized coefficients. -/

namespace TunnellQBin

open Polynomial Finset

variable {R : Type*} [CommRing R]

def choose (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose q n (k+1) + q^(n-k)*choose q n k

def fac (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))

lemma choose_zero (q : R) (n : ℕ) : choose q n 0 = 1 := by cases n <;> rfl

lemma choose_above (q : R) {n k : ℕ} (h : n < k) : choose q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [choose, ih (by omega), ih (by omega), mul_zero, add_zero]

lemma choose_self (q : R) (n : ℕ) : choose q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, choose_above _ (by omega), Nat.sub_self, pow_zero, one_mul, ih, zero_add]

lemma fac_succ (q : R) (n : ℕ) : fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..

theorem factorial_formula (q : R) (n k : ℕ) (hk : k ≤ n) :
    choose q n k * fac q k * fac q (n-k) = fac q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
    simp [choose,fac]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [choose_zero,fac]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    by_cases h : l=n
    · subst l; simp [choose_self,fac]
    have hl : l+1 ≤ n := by omega
    have ha := ih (l+1) hl
    have hb := ih l (by omega)
    have step : n - l = n - (l+1) + 1 := by omega
    have ep : n-l + (l+1) = n+1 := by omega
    rw [choose, Nat.succ_sub_succ_eq_sub]
    calc
      _ = (choose q n (l+1)*fac q (l+1)*fac q (n-(l+1))) * (1-q^(n-l)) +
          q^(n-l) * (choose q n l*fac q l*fac q (n-l)) * (1-q^(l+1)) := by
          have hfac : fac q (n-l) = fac q (n-(l+1))*(1-q^(n-l)) := by
            simpa only [← step] using fac_succ q (n-(l+1))
          rw [hfac,fac_succ q l]
          ring
      _ = _ := by rw [ha,hb,fac_succ,← ep,pow_add]; ring

noncomputable def product (q : R) (n : ℕ) : R[X] :=
  ∏ i ∈ range n, (1 + C (q^i) * X)

lemma product_coeff (q : R) (n k : ℕ) :
    (product q n).coeff k = q^(k.choose 2)*choose q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [product,choose,Polynomial.coeff_one]
  | succ n ih =>
    have e : product q (n+1) = product q n + C (q^n)*(product q n*X) := by
      rw [product,prod_range_succ]
      change product q n*(1+C (q^n)*X) = _
      ring
    rw [e,coeff_add,coeff_C_mul]
    cases k with
    | zero => simp [choose_zero,ih]
    | succ k =>
      rw [Polynomial.coeff_mul_X,ih,ih,choose]
      by_cases h : k ≤ n
      · have htri : (k+1).choose 2 = k.choose 2 + k := by rw [Nat.choose_succ_succ]; simp [add_comm]
        have hexp : n + k.choose 2 = (k+1).choose 2 + (n-k) := by omega
        rw [mul_add]
        congr 1
        rw [← mul_assoc,← pow_add,hexp,pow_add,mul_assoc]
      · rw [choose_above _ (by omega : n < k)]
        simp

theorem expansion (q : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k := by
  ext k
  change (product q n).coeff k = _
  rw [product_coeff, finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases hk : k < n+1
  · simp [hk]
  · simp [hk, choose_above q (show n < k by omega)]

lemma fac_unit (q : R) (hq : IsNilpotent q) (n : ℕ) : IsUnit (fac q n) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ]
    exact ih.mul ((hq.pow_of_pos (by omega : n+1 ≠ 0)).isUnit_one_sub)

lemma fac_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
    fac q n = fac q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,fac_succ,show d+k+1 = d+1+k by omega,pow_add,hq,zero_mul,
      sub_zero,mul_one,ih (by omega)]

theorem choose_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) (n k : ℕ)
    (hk : k ≤ n) (hd : d ≤ k) (ht : d ≤ n-k) : choose q n k * fac q d = 1 := by
  apply (fac_unit q ⟨_,hq⟩ d).mul_left_injective
  have h := factorial_formula q n k hk
  rw [fac_stable q hq hd,fac_stable q hq ht,fac_stable q hq (hd.trans hk)] at h
  simpa only [one_mul] using h

theorem map_choose {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (choose q n k) = choose (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih => cases k <;> simp [choose,ih]

theorem expansion_eval (q t : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k := by
  have h := congrArg (Polynomial.evalRingHom t) (expansion q n)
  simpa only [map_prod,map_sum,map_add,map_one,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] using h

end TunnellQBin

/- A finite balanced specialization of the Gaussian binomial theorem. -/

namespace TunnellBalanced

open Finset
variable {K : Type*} [Field K]

private lemma normalizer (t : K) (N : ℕ) :
    ∏ i ∈ range N, (-t^(2*i+1)) = (-1 : K)^N * t^(N^2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, show (n+1)^2 = n^2 + (2*n+1) by ring, pow_add, pow_succ (-1 : K)]
    ring

private lemma product_side (t : K) (ht : t ≠ 0) (N : ℕ) :
    ((-1 : K)^N * t^(N^2)) *
        (∏ j ∈ range (2*N), (1+(t^2)^j * (-t^(1-2*(N:ℤ))))) =
      ∏ i ∈ range N, (1-t^(2*i+1))^2 := by
  let F (j : ℕ) := 1 - t^(2*(j:ℤ)+1-2*(N:ℤ))
  have he (j : ℕ) : 1+(t^2)^j*(-t^(1-2*(N:ℤ))) = F j := by
    dsimp [F]
    rw [← pow_mul, ← zpow_natCast t (2*j), mul_neg, ← zpow_add₀ ht, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  have hs : (∏ j ∈ range (2*N), F j) =
      (∏ j ∈ range N, F (N-1-j)) * ∏ j ∈ range N, F (N+j) := by
    rw [Finset.prod_range_reflect, ←prod_range_add, two_mul]
  simp only [he]
  rw [hs, ←normalizer, ←mul_assoc, ←prod_mul_distrib, ←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hneg : (2*((N-1-i:ℕ):ℤ)+1-2*(N:ℤ)) = -((2*i+1:ℕ):ℤ) := by omega
  have hpos : (2*((N+i:ℕ):ℤ)+1-2*(N:ℤ)) = ((2*i+1:ℕ):ℤ) := by omega
  dsimp only [F]
  rw [hneg, hpos, zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma triangular (k : ℕ) : 2*k.choose 2 + k = k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma power_side (t : K) (ht : t ≠ 0) (N k : ℕ) :
    t^(N^2) * (t^2)^k.choose 2 * (t^(1-2*(N:ℤ)))^k
      = t^(((k:ℤ)-(N:ℤ)).natAbs^2) := by
  rw [← pow_mul, ← zpow_natCast t (N^2), ← zpow_natCast t (2*k.choose 2),
      ← zpow_natCast (t^(1-2*(N:ℤ))) k, ← zpow_mul, ← zpow_add₀ ht, ← zpow_add₀ ht,
      ← zpow_natCast t (((k:ℤ)-(N:ℤ)).natAbs^2)]
  congr 1
  push_cast
  rw [sq_abs]
  have h : (2:ℤ)*(k.choose 2:ℕ) + (k:ℤ) = (k:ℤ)^2 := by exact_mod_cast triangular k
  linarith only [h]

private theorem balanced_field (t : K) (ht : t ≠ 0) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs ^ 2) * TunnellQBin.choose (t^2) (2*N) k := by
  rw [←product_side t ht N, TunnellQBin.expansion_eval, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hs : ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) =
      (-1:K)^k * (-1:K)^N := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
      Int.cast_negOnePow_natCast]
  rw [hs, ← power_side t ht, neg_eq_neg_one_mul (t^(1-2*(N:ℤ))), mul_pow]
  ring

open Polynomial in
theorem balanced {R : Type*} [CommRing R] (t : R) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : R) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (t^2) (2*N) k := by
  let x : ℤ[X] := X
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hx : f x ≠ 0 := by
    rw [← map_zero f]
    exact fun h ↦ Polynomial.X_ne_zero (hf h)
  have hpoly : (∏ i ∈ range N, (1-x^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : ℤ[X]) *
        x ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (x^2) (2*N) k := by
    apply hf
    simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
      TunnellQBin.map_choose] using balanced_field (f x) hx N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hxt : g x = t := by simp [g,x]
  simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
    TunnellQBin.map_choose,hxt] using congrArg g hpoly

end TunnellBalanced

/- Finite Jacobi cubic identity by differentiating the Gaussian binomial theorem. -/

namespace TunnellCubicFinite

open Finset Polynomial TunnellQBin
open LaurentPolynomial hiding C

abbrev L := LaurentPolynomial ℤ
noncomputable abbrev q : L := T 1

lemma fac_ne (n : ℕ) : fac q n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have e : (1 : ℤ[X]) = X^(j+1) := by
    apply Polynomial.toLaurent_injective
    simpa only [map_one,map_pow,toLaurent_X,q] using sub_eq_zero.mp he
  have c := congrArg (fun p : ℤ[X] => p.coeff 0) e
  simp at c

lemma choose_symm (m k : ℕ) (hk : k ≤ m) :
    choose q m k = choose q m (m-k) := by
  have a := factorial_formula q m k hk
  have b := factorial_formula q m (m-k) (by omega)
  rw [Nat.sub_sub_self hk, mul_right_comm] at b
  exact mul_right_cancel₀ (fac_ne k) (mul_right_cancel₀ (fac_ne (m-k)) (a.trans b.symm))

lemma derivative_monom {S : Type*} [CommRing S] (t a : S) (k : ℕ) :
    t * (derivative (C a * X^k)).eval t = (k:S)*a*t^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_C_mul, derivative_X_pow_succ]
    simp only [eval_mul,eval_C,eval_pow,eval_X,pow_succ,Nat.cast_succ]
    ring

lemma weighted_expansion (n : ℕ) (t : L) :
    t * ((∏ j ∈ range n, (1 + C (q^j)*X)).derivative.eval t) =
      ∑ k ∈ range (n+1), (k:L)*(q^(k.choose 2)*choose q n k)*t^k := by
  rw [expansion, map_sum, eval_finsetSum, mul_sum]
  exact sum_congr rfl fun k _ => derivative_monom _ _ _

lemma reflected_fac (n : ℕ) :
    ∏ i ∈ range n, (1 - (T (-((i:ℤ)+1)) : L)) =
      (-1)^n * T (-((n+1).choose 2 : ℤ)) * fac q n := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [prod_range_succ, ih, fac_succ, pow_succ]
    have hp : (1 - (T (-((n:ℤ)+1)) : L)) =
      -T (-((n:ℤ)+1))*(1-q^(n+1)) := by
      simp only [q,T_pow,mul_one,Nat.cast_add,Nat.cast_one,mul_sub,neg_mul,← T_add,neg_add_cancel,T_zero]
      ring
    rw [hp]
    have he : ((n+1+1).choose 2 : ℤ) = ((n+1).choose 2 : ℤ) + (n+1:ℕ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      ring
    have ht : (T (-((n+1+1).choose 2:ℤ)) : L) =
        T (-((n+1).choose 2:ℤ)) * T (-((n:ℤ)+1)) := by
      rw [← T_add,he,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    rw [ht]
    ring

lemma weighted_root (n : ℕ) :
    let t : L := -T (-(n:ℤ))
    t * ((∏ j ∈ range (2*n+1), (1 + C (q^j)*X)).derivative.eval t) =
      (-1)^(n+1) * T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2 := by
  dsimp only
  let t : L := -T (-(n:ℤ))
  let f (j : ℕ) : L[X] := 1+C (q^j)*X
  change t*((∏ j ∈ range (2*n+1), f j).derivative.eval t) = _
  have ev (j : ℕ) : (f j).eval t = 1-T ((j:ℤ)-n) := by
    simp only [f,t,q,eval_add,eval_one,eval_mul,eval_C,eval_X,T_pow,mul_one,mul_neg,← T_add,sub_eq_add_neg]
  have ht : t*q^n = -1 := by
    simp only [t,q,T_pow,mul_one,neg_mul,← T_add,neg_add_cancel,T_zero]
  have center : (f n).eval t = 0 := by simp [ev]
  have dc : (f n).derivative.eval t = q^n := by simp [f]
  have left : ∏ j ∈ range n, (f j).eval t =
      (-1)^n*T (-((n+1).choose 2 : ℤ))*fac q n := by
    have hr := prod_range_reflect (fun j => (f j).eval t) n
    rw [← hr]
    convert reflected_fac n using 1
    apply prod_congr rfl
    intro i hi
    rw [ev]
    congr 2
    have := mem_range.mp hi
    omega
  have right : ∏ j ∈ range n, (f (n+1+j)).eval t = fac q n := by
    apply prod_congr rfl
    intro j _
    rw [ev]
    simp [q,T_pow]
    congr 1
    omega
  rw [show 2*n+1=n+1+n by omega, prod_range_add,prod_range_succ,derivative_mul,derivative_mul]
  simp only [eval_add,eval_mul,eval_prod,center,mul_zero,zero_mul,zero_add,add_zero,dc,left,right]
  calc _ = (t*q^n)*((-1)^n*T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2) := by ring
       _ = _ := by rw [ht,pow_succ]; ring

lemma double_choose (m : ℕ) : 2*(m.choose 2 : ℤ) = (m:ℤ)*(m-1:ℤ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

noncomputable def weight (n r : ℕ) : L :=
  (-1)^(n+1)*T ((n+1).choose 2 : ℤ) *
    ((r:L)*(q^(r.choose 2)*choose q (2*n+1) r)*(-T (-(n:ℤ)))^r)

lemma weight_clean (n r : ℕ) : weight n r =
    (-1)^(n+1+r)*T (((n+1).choose 2 : ℤ) + (r.choose 2:ℤ) - (n:ℤ)*r) *
      (r:L) * choose q (2*n+1) r := by
  simp only [weight,q,neg_pow (T (-(n:ℤ)) : L),T_pow,mul_one,pow_add,sub_eq_add_neg,T_add,
    mul_neg, mul_comm (r:ℤ) (n:ℤ)]
  ring

lemma weight_pair (n k : ℕ) (hk : k ≤ n) :
    weight n (n-k) + weight n (n+1+k) =
      (-1)^k*(2*k+1:L)*q^((k+1).choose 2)*choose q (2*n+1) (n+1+k) := by
  have hc := choose_symm (2*n+1) (n-k) (by omega)
  rw [show 2*n+1-(n-k)=n+1+k by omega] at hc
  have hsub : ((n-k:ℕ):ℤ) = (n:ℤ)-k := Nat.cast_sub hk
  have eL : ((n+1).choose 2:ℤ) + ((n-k).choose 2:ℤ) - n*(n-k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n-k)
    have c := double_choose (k+1)
    rw [hsub] at b ⊢
    push_cast at a c
    nlinarith
  have eR : ((n+1).choose 2:ℤ) + ((n+1+k).choose 2:ℤ) - n*(n+1+k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n+1+k)
    have c := double_choose (k+1)
    push_cast at a b c ⊢
    nlinarith
  have sign (a b : ℕ) : (-1:L)^(a+a+b) = (-1)^b := by
    rw [← two_mul, pow_add,pow_mul]
    norm_num
  rw [weight_clean,weight_clean,eL,eR, hc,
    show n+1+(n-k)=(n-k)+(n-k)+(k+1) by omega, sign,
    show n+1+(n+1+k)=(n+1)+(n+1)+k by omega,sign,pow_succ]
  rw [show (q^((k+1).choose 2):L)=T ((k+1).choose 2:ℤ) by simp only [q,T_pow,mul_one]]
  rw [Nat.cast_sub hk]
  push_cast
  ring

theorem cubic_laurent (n : ℕ) : fac q n ^ 2 =
    ∑ k ∈ range (n+1), (-1)^k * (2*k+1:L) * q^((k+1).choose 2) *
      choose q (2*n+1) (n+1+k) := by
  have h := (weighted_root n).symm.trans (weighted_expansion (2*n+1) (-T (-(n:ℤ))))
  have h' := congrArg (fun u:L => (-1)^(n+1)*T ((n+1).choose 2:ℤ) * u) h
  rw [mul_sum] at h'
  change _ = ∑ r ∈ range (2*n+1+1), weight n r at h'
  have hunit (a:ℕ) (b:ℤ) : ((-1)^a * T b:L) * ((-1)^a * T (-b)*fac q n^2) = fac q n^2 := by
    calc _ = (-1)^(a+a) * (T b*T (-b)) * fac q n^2 := by rw [pow_add]; ring
         _ = _ := by rw [← two_mul,pow_mul,← T_add,add_neg_cancel,T_zero]; norm_num
  rw [hunit,show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add] at h'
  rw [h',← sum_range_reflect (weight n) (n+1), ←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simpa only [Nat.add_sub_cancel] using weight_pair n k (by omega)

end TunnellCubicFinite

/- Specialize the finite Jacobi identity from the universal Laurent polynomial. -/

namespace TunnellCubicFinite

open Polynomial Finset TunnellQBin

theorem cubic {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    fac q N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:R) *
      q^((k+1).choose 2) * TunnellQBin.choose q (2*N+1) (N+1+k) := by
  have hp : fac (X : ℤ[X]) N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:ℤ[X]) *
      X^((k+1).choose 2) * TunnellQBin.choose (X : ℤ[X]) (2*N+1) (N+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
      map_neg, map_ofNat, map_natCast, map_choose, toLaurent_X] using cubic_laurent N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hx : g X = q := by simp [g]
  simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
    map_neg, map_ofNat, map_natCast, map_choose, hx] using congrArg g hp


end TunnellCubicFinite

/- Truncate the centered finite Jacobi identities at arbitrary degree. -/

namespace TunnellTruncated

open TunnellQBin Polynomial Finset

variable {R : Type*} [CommRing R]

lemma triangle_ge (k : ℕ) : k ≤ (k+1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega

theorem cubic_stabilized (q : R) (d N : ℕ) (hN : 2*d ≤ N) (hq : q^(d+1)=0)
    (h : fac q N ^ 2 = ∑ k ∈ range (N+1),
      ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
    fac q d ^ 3 = ∑ k ∈ range (d+1), ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) := by
  let f (k : ℕ) := ((-1:R)^k*(2*(k:R)+1))*q^((k+1).choose 2)
  change _ = ∑ k ∈ range (d+1), f k
  change fac q N ^ 2 = ∑ k ∈ range (N+1), f k * choose q (2*N+1) (N+1+k) at h
  have htail (k : ℕ) (hk : d < k) : f k = 0 := by
    have hpow := pow_eq_zero_of_le (show d+1 ≤ (k+1).choose 2 by have := triangle_ge k; omega) hq
    simp [f,hpow]
  have hs : ∑ k ∈ range (N+1), (f k * choose q (2*N+1) (N+1+k))*fac q d =
      ∑ k ∈ range (d+1), (f k * choose q (2*N+1) (N+1+k))*fac q d := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range,not_lt] at hk
    rw [htail k (by omega),zero_mul,zero_mul]
  rw [fac_stable q hq (n:=N) (by omega)] at h
  calc
    _ = (fac q d)^2 * fac q d := by ring
    _ = _ := by
      rw [h,sum_mul,hs]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [mul_assoc,choose_stable q hq _ _ (by omega) (by omega) (by omega),mul_one]

lemma map_fac {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n : ℕ) :
    f (fac q n) = fac (f q) n := by simp [fac]

lemma poly_fac (s n : ℕ) :
    fac ((X : ℤ[X])^s) n = ∏ t ∈ Icc 1 n, (1-X^(s*t)) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ,ih,prod_Icc_succ_top (by omega : 1 ≤ n+1),← pow_mul]

noncomputable def trunc (d : ℕ) := AdjoinRoot.mk ((X : ℤ[X])^(d+1))

lemma nilpotent_trunc (d : ℕ) : (trunc d X)^(d+1)=0 := by
  rw [← map_pow]
  exact AdjoinRoot.mk_self

lemma trunc_pow (d s : ℕ) (hs : s ≠ 0) : (trunc d (X^s))^(d+1)=0 := by
  rw [map_pow,← pow_mul,mul_comm,pow_mul,nilpotent_trunc,zero_pow hs]

theorem cubic_congruence
    (hc : ∀ N : ℕ, let q := (X:ℤ[X])^8
      fac q N ^ 2 = ∑ k ∈ range (N+1),
        ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
    TunnellJacobiFiniteBridge.H1 := by
  intro d
  let t := trunc d
  let q := (X:ℤ[X])^8
  apply (AdjoinRoot.mk_eq_mk).mp
  change t _ = t _
  have he := congrArg t (hc (2*d))
  change t (fac q (2*d)^2) = t (∑ k ∈ range (2*d+1),
    ((-1:ℤ[X])^k * (2*(k:ℤ[X])+1)) * q^((k+1).choose 2)*choose q (2*(2*d)+1) (2*d+1+k)) at he
  simp only [map_pow,map_fac,map_sum,map_mul,map_add,map_neg,map_one,map_ofNat,map_natCast,map_choose] at he
  have hh := cubic_stabilized (t q) d (2*d) (by omega) (trunc_pow d 8 (by decide)) he
  rw [← poly_fac]
  simp only [map_pow,map_fac,map_sum,map_mul]
  apply hh.trans
  apply sum_congr rfl
  intro k _
  have hcst (a : ℤ) : t (C a) = (a : _) := by
    rw [show C a = (a : ℤ[X]) by simp, map_intCast]
  simp only [hcst]
  push_cast
  dsimp only [q]
  rw [map_pow,← pow_mul]

lemma fac_even_odd (t : R) (N : ℕ) :
    fac t (2*N) = fac (t^2) N * (∏ i ∈ range N, (1-t^(2*i+1))) := by
  induction N with
  | zero => simp [fac]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,fac_succ,fac_succ,ih,fac_succ,prod_range_succ,
      ← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
    ring

lemma centered_sum (N : ℕ) (f : ℤ → R) :
    ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) = ∑ j ∈ Icc (-(N:ℤ)) (N:ℤ), f j := by
  apply sum_bij (fun (k : ℕ) _ => (k:ℤ)-(N:ℤ))
  · intro k hk
    simp only [mem_range] at hk
    rw [mem_Icc]; omega
  · intro k _ l _ he; omega
  · intro j hj
    rw [mem_Icc] at hj
    refine ⟨(j+N).toNat,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

theorem theta_stabilized (t : R) (d N : ℕ) (hN : 2*d ≤ N) (ht : t^(d+1)=0)
    (h : (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
      (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : R) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
        choose (t^2) (2*N) k) :
    fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
      ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)) * fac (t^2) d := by
  let f (j : ℤ) := ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)
  change fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), f j) * fac (t^2) d
  have hq : (t^2)^(d+1)=0 := by rw [← pow_mul,mul_comm,pow_mul,ht,zero_pow (by decide : 2≠0)]
  have htail (j : ℤ) (hj : ¬ j ∈ Icc (-(d:ℤ)) (d:ℤ)) : f j = 0 := by
    have habs := Int.natAbs_eq j
    simp only [mem_Icc,not_and_or,not_le] at hj
    have hjd : d+1 ≤ j.natAbs := by omega
    have hd : d+1 ≤ j.natAbs^2 := by nlinarith [Nat.le_mul_self j.natAbs]
    simp [f,pow_eq_zero_of_le hd ht]
  have hside : fac t d ^ 2 = (∏ i ∈ range N, (1-t^(2*i+1))^2) * fac (t^2) d ^ 2 := by
    have hfac := fac_even_odd t N
    rw [fac_stable t ht (n:=2*N) (by omega),fac_stable (t^2) hq (n:=N) (by omega)] at hfac
    rw [hfac,prod_pow]; ring
  rw [hside,h,pow_two (fac (t^2) d),← mul_assoc]
  congr 1
  rw [sum_mul]
  calc
    _ = ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) := by
      apply sum_congr rfl
      intro k hk
      change f ((k:ℤ)-N) * _ * _ = _
      by_cases hj : ((k:ℤ)-N) ∈ Icc (-(d:ℤ)) (d:ℤ)
      · rw [mem_Icc] at hj
        rw [mul_assoc,choose_stable (t^2) hq _ _ (by omega) (by omega) (by omega),mul_one]
      · rw [htail _ hj,zero_mul,zero_mul]
    _ = _ := by
      rw [centered_sum]
      symm
      apply sum_subset (fun j hj => ?_) (fun j _ hj => htail j hj)
      simp only [mem_Icc] at hj ⊢
      omega

theorem theta_congruence
    (hc : ∀ (d N : ℕ), let t := trunc d (X^4)
      (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
        (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : _) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
          choose (t^2) (2*N) k) : TunnellJacobiFiniteBridge.H2 := by
  intro d
  apply (AdjoinRoot.mk_eq_mk).mp
  change trunc d _ = trunc d _
  have he := theta_stabilized (trunc d (X^4)) d (2*d) (by omega) (trunc_pow d 4 (by decide)) (hc d (2*d))
  rw [← poly_fac,← poly_fac]
  have hh : trunc d (X^8) = (trunc d (X^4))^2 := by rw [← map_pow,← pow_mul]
  simp only [map_pow,map_mul,map_sum,map_fac] at he ⊢
  rw [he]
  congr 1
  · apply sum_congr rfl
    intro j _
    have hC : trunc d (C (j.negOnePow : ℤ)) = ((j.negOnePow:ℤ) : _) := by
      rw [show C (j.negOnePow:ℤ) = ((j.negOnePow:ℤ):ℤ[X]) by simp, map_intCast]
    rw [hC,← pow_mul]
  · rw [← pow_mul]

end TunnellTruncated

/- The arithmetic of the base congruent-number cusp form. -/

namespace TunnellArithmetic

open Polynomial Finset TunnellGaussian TunnellEtaLattice

theorem eta_eq_mass (h₁ : TunnellJacobiFiniteBridge.H1) (h₂ : TunnellJacobiFiniteBridge.H2) (n : ℕ) :
    (X * ∏ i ∈ Icc 1 n, ((1-(X:ℤ[X])^(4*i))^2*(1-X^(8*i))^2)).coeff n = (mass n).re := by
  rw [TunnellJacobiFiniteBridge.unary_to_lattice h₁ h₂, mass_eq_lattice]
  unfold indices
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  have hsq : ((j.natAbs : ℤ)^2) = j^2 := by
    rcases Int.natAbs_eq j with h|h <;> nlinarith [congrArg (fun x : ℤ => x^2) h]
  have hiff : (2*k+1)^2+4*j.natAbs^2 = n ↔ (2*(k:ℤ)+1)^2+4*j^2 = n := by
    rw [← hsq]
    exact_mod_cast Iff.rfl
  simp only [hiff,weight]

theorem arithmetic_of_jacobi (h₁ : TunnellJacobiFiniteBridge.H1) (h₂ : TunnellJacobiFiniteBridge.H2) :
    OMA.R_CongruentNumber_Tunnell_even_R1_H1_R1.H2 := by
  dsimp only [OMA.R_CongruentNumber_Tunnell_even_R1_H1_R1.H2]
  simp only [eta_eq_mass h₁ h₂]
  exact ⟨fun _ _ => coefficient_mul, TunnellSplitMass.trace_mass_odd,
    fun p hp k => coefficient_prime_power p.val p.property hp k⟩

end TunnellArithmetic

private theorem h2_proof : OMA.R_CongruentNumber_Tunnell_even_R1_H1_R1.H2 :=
  TunnellArithmetic.arithmetic_of_jacobi
    (TunnellTruncated.cubic_congruence (fun N => TunnellCubicFinite.cubic (Polynomial.X^8) N))
    (TunnellTruncated.theta_congruence (fun d N =>
      TunnellBalanced.balanced (TunnellTruncated.trunc d (Polynomial.X^4)) N))
end

end


/- Source: BSDLocalModelTransport -/
section

/-! Transport of the local Euler polynomial under changes of Weierstrass
model and equivalences of discretely valued fields. Board note 487074 by
@paulogeyer identifies the slope substitution for the split-node test and
Silverman, The Arithmetic of Elliptic Curves, VII.1.3(b), for the integrality
of minimal-model changes. The proof below obtains the latter from a monic
quartic for r and two monic quadratics for s and t. -/

namespace BSDLocalModelTransport

open WeierstrassCurve Polynomial

section Points
variable {F : Type*} [Field F]

private def coord (C : VariableChange F) (p : F × F) : F × F :=
  (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)

private def coordEquiv (C : VariableChange F) : (F × F) ≃ (F × F) where
  toFun := coord C
  invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
  left_inv p := by ext <;> (simp [coord] <;> field_simp <;> ring)
  right_inv p := by ext <;> simp [coord] <;> field_simp <;> ring

private lemma origin_iff (W : WeierstrassCurve F) (C : VariableChange F) :
    ((VariableChange.mk C.u 0 C.s 0) • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, Affine.nonsingular_zero]
  by_cases h : W.a₃ = 0 <;>
    simp [variableChange_a₆, variableChange_a₄, variableChange_a₃, h]

/-- This change preserves nonsingularity even on a singular special fiber. -/
theorem nonsingular_coord (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    (C • W).toAffine.Nonsingular p.1 p.2 ↔
      W.toAffine.Nonsingular (coord C p).1 (coord C p).2 := by
  have h : VariableChange.mk 1 p.1 0 p.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (coord C p).1 0 (coord C p).2 := by
    ext <;> simp [VariableChange.mul_def, coord] <;> ring
  rw [Affine.nonsingular_iff_variableChange, ← mul_smul, h, mul_smul, origin_iff,
    ← Affine.nonsingular_iff_variableChange]

noncomputable def pointEquiv (W : WeierstrassCurve F) (C : VariableChange F) :
    (C • W).toAffine.Point ≃ W.toAffine.Point :=
  (C • W).toAffine.nonsingularPointEquiv.trans <|
    ((coordEquiv C).subtypeEquiv (nonsingular_coord W C)).optionCongr.trans
      W.toAffine.nonsingularPointEquiv.symm

end Points

section Polynomial

variable {R : Type*} [CommRing R]

noncomputable def nodePolynomial (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
    C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

theorem nodePolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (W : WeierstrassCurve R) :
    (nodePolynomial W).map φ = nodePolynomial (W.map φ) := by
  simp [nodePolynomial, map_ofNat]

private lemma quad_comp (a b c u s v : R) :
    C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
    C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
      C (v * (c - a * s ^ 2 - b * s)) := by
  simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
    map_sub, map_pow, map_ofNat]
  ring

variable {F : Type*} [Field F]

/-- Integral polynomial identity for the split-node test, with no inverses of
2, 3, or the discriminant. The only denominator is a power of the unit scale. -/
theorem nodePolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    nodePolynomial (V • W) =
      C ((V.u⁻¹ : Fˣ) : F) ^ 6 * (nodePolynomial W).comp (C (V.u : F) * X + C V.s) := by
  rw [← map_pow, nodePolynomial, nodePolynomial, quad_comp]
  simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  congr 3
  all_goals congr 1
  all_goals field_simp <;> unfold WeierstrassCurve.c₄ <;> ring

theorem nodePolynomial_splits_iff (W : WeierstrassCurve F) (V : VariableChange F) :
    (nodePolynomial (V • W)).Splits ↔ (nodePolynomial W).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F) (h : (nodePolynomial U).Splits) :
      (nodePolynomial (C' • U)).Splits := by
    rw [nodePolynomial_change]
    refine ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one ?_)
    compute_degree
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩

end Polynomial

section Fiber
variable {F : Type*} [Field F]

/-- The Euler polynomial read directly from a special fiber. -/
noncomputable def fiberPolynomial (W : WeierstrassCurve F) : ℤ[X] := by
  classical
  let q : ℤ := Nat.card F
  let a : ℤ := q + 1 - Nat.card W.toAffine.Point
  exact if W.Δ ≠ 0 then 1 - C a * X + C q * X ^ 2
    else if W.c₄ ≠ 0 ∧ (nodePolynomial W).Splits then 1 - X
    else if W.c₄ ≠ 0 then 1 + X else 1

theorem fiberPolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    fiberPolynomial (V • W) = fiberPolynomial W := by
  classical
  simp [fiberPolynomial, variableChange_Δ, variableChange_c₄, nodePolynomial_splits_iff,
    Nat.card_congr (pointEquiv W V)]

variable {F' : Type*} [Field F']

theorem fiberPolynomial_map (W : WeierstrassCurve F) (e : F ≃+* F') :
    fiberPolynomial (W.map e.toRingHom) = fiberPolynomial W := by
  classical
  have hp : W.toAffine.Point ≃ (W.map e.toRingHom).toAffine.Point :=
    W.toAffine.nonsingularPointEquiv.trans <|
      ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv (fun p ↦
        (W.toAffine.map_nonsingular e.injective p.1 p.2).symm)).optionCongr.trans
          (W.map e.toRingHom).toAffine.nonsingularPointEquiv.symm
  have hsplit : (nodePolynomial (W.map e.toRingHom)).Splits ↔ (nodePolynomial W).Splits := by
    rw [← nodePolynomial_map]
    refine ⟨fun h ↦ ?_, fun h ↦ h.map _⟩
    simpa [Polynomial.map_map] using h.map e.symm.toRingHom
  unfold fiberPolynomial
  rw [hsplit, ← Nat.card_congr hp, ← Nat.card_congr e.toEquiv]
  simp

end Fiber

section IntegralChange

variable {F : Type*} [Field F]

/-- Subtracting the b₈ transformation from r times the b₆ transformation
gives a monic quartic for r in every characteristic. -/
theorem r_quartic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.r ^ 4 = W.b₄ * V.r ^ 2 + (2 * W.b₆ + (V.u : F) ^ 6 * (V • W).b₆) * V.r +
      (W.b₈ - (V.u : F) ^ 8 * (V • W).b₈) := by
  rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma s_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.s ^ 2 = -W.a₁ * V.s + (W.a₂ + 3 * V.r - (V.u : F) ^ 2 * (V • W).a₂) := by
  rw [variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma t_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.t ^ 2 = (-W.a₃ - V.r * W.a₁) * V.t +
      (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - (V.u : F) ^ 6 * (V • W).a₆) := by
  rw [variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma lift_quartic (x : K) (a b c : R) (h : x ^ 4 = algebraMap R K a * x ^ 2 +
    algebraMap R K b * x + algebraMap R K c) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - (C a * X ^ 2 + C b * X + C c),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

private lemma lift_quadratic (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x +
    algebraMap R K b) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - (C a * X + C b),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

/-- Silverman VII.1.3(b) follows over any integrally closed domain: a change
between integral models whose scale lifts to a unit is itself integral. -/
theorem change_lifts (U W : WeierstrassCurve R) (V : VariableChange K) (u : Rˣ)
    (hu : algebraMap R K (u : R) = (V.u : K)) (hw : V • U⁄K = W⁄K) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = V := by
  obtain ⟨r, hr⟩ := lift_quartic V.r U.b₄ (2 * U.b₆ + (u : R) ^ 6 * W.b₆)
    (U.b₈ - (u : R) ^ 8 * W.b₈) (by
      have h := r_quartic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, map_ofNat] using h)
  obtain ⟨s, hs⟩ := lift_quadratic V.s (-U.a₁) (U.a₂ + 3 * r - (u : R) ^ 2 * W.a₂) (by
    have h := s_quadratic (U⁄K) V
    rw [hw] at h
    simpa [baseChange, hu, hr, map_ofNat] using h)
  obtain ⟨t, ht⟩ := lift_quadratic V.t (-U.a₃ - r * U.a₁)
    (U.a₆ + r * U.a₄ + r ^ 2 * U.a₂ + r ^ 3 - (u : R) ^ 6 * W.a₆) (by
      have h := t_quadratic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, hr] using h)
  exact ⟨⟨u, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩

end IntegralChange

section Local

open IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

/-- This formula unfolds the registered local polynomial on its actual chosen
minimal model, including the split/nonsplit and additive branches. -/
theorem localPolynomial_eq_fiber (W : WeierstrassCurve K) :
    W.localPolynomial R = fiberPolynomial ((W.minimal R).reduction R) := by
  classical
  let U := W.minimal R
  let D := U.reduction R
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 := by
    rw [hasGoodReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, val_one_iff]
    simp [D, reduction]
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U), ← integralModel_Δ_eq R U,
      ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ (nodePolynomial D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mp hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map]
      exact hs
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mpr hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map] at hs
      exact hs
  unfold localPolynomial fiberPolynomial
  change (if U.HasGoodReduction R then _ else if U.HasSplitMultiplicativeReduction R then _
    else if U.HasMultiplicativeReduction R then _ else _) = _
  rw [good, split, mult]
  by_cases h : D.Δ = 0 <;> simp [h, D, U] at *

/-- An integral variable change descends to the special fibers of minimal models. -/
theorem reduction_change {U V : WeierstrassCurve K} [IsMinimal R U] [IsMinimal R V]
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • U = V) :
    V.reduction R = C'.map (residue R) • U.reduction R := by
  have hi : C' • U.integralModel R = V.integralModel R := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (C' • U.integralModel R).map (algebraMap R K) = (V.integralModel R).map (algebraMap R K)
    rw [← map_variableChange]
    change C'.map (algebraMap R K) • ((U.integralModel R)⁄K) = (V.integralModel R)⁄K
    rwa [baseChange_integralModel_eq, baseChange_integralModel_eq]
  rw [reduction, reduction, map_variableChange, hi]

/-- Equality of the registered local polynomials when an integral unit-scale
change joins their chosen minimal representatives. -/
theorem localPolynomial_eq_of_integral_change (W V : WeierstrassCurve K)
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • W.minimal R = V.minimal R) :
    W.localPolynomial R = V.localPolynomial R := by
  rw [localPolynomial_eq_fiber, localPolynomial_eq_fiber, reduction_change R C' h,
    fiberPolynomial_change]

private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma unit_lifts (u : Kˣ)
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u : K) = 1) :
    ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = u := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
      ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = x := by
    obtain ⟨a, ha⟩ := hint
    rw [← ha] at hv
    have hau : IsUnit a := notMem_maximalIdeal.mp
      ((valuation_eq_one_iff_notMem (IsDiscreteValuationRing.maximalIdeal R)).mp hv)
    exact ⟨hau.unit, Units.ext (by simpa using ha)⟩
  rcases ValuationRing.isInteger_or_isInteger R (u : K) with hu | hu
  · exact lift u h hu
  · have hinv : v ((u⁻¹ : Kˣ) : K) = 1 := by simpa [v, Units.val_inv_eq_inv_val] using h
    obtain ⟨w, hw⟩ := lift u⁻¹ hinv (by simpa [Units.val_inv_eq_inv_val] using hu)
    exact ⟨w⁻¹, by rw [map_inv, hw, inv_inv]⟩

/-- A change between two minimal models of an elliptic curve is integral,
including when the residue characteristic is two or three. -/
theorem minimal_change_lifts {U W : WeierstrassCurve K} [U.IsElliptic] [IsMinimal R U]
    [IsMinimal R W] (J : VariableChange K) (hJ : J • U = W) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = J := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hJi : J⁻¹ • W = U := by rw [← hJ, inv_smul_smul]
  let : IsIntegral R (J • U) := hJ ▸ inferInstance
  let : IsIntegral R (J⁻¹ • W) := hJi ▸ inferInstance
  have hD : v (J • U).Δ = v U.Δ := le_antisymm (val_le_minimal R U J)
    (by simpa only [hJi, hJ] using val_le_minimal R W J⁻¹)
  rw [variableChange_Δ, map_mul, map_pow] at hD
  have hne : v U.Δ ≠ 0 := (map_ne_zero v).mpr U.isUnit_Δ.ne_zero
  have hp : v ((J.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hne (by simpa using hD)
  have hu := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨u, hu'⟩ := unit_lifts R J.u (by simpa [Units.val_inv_eq_inv_val] using hu)
  apply change_lifts (U.integralModel R) (W.integralModel R) J u (congrArg Units.val hu')
  simpa only [baseChange_integralModel_eq] using hJ

/-- The registered local polynomial at a DVR is invariant under arbitrary
changes of variables over its fraction field. -/
theorem localPolynomial_change (W : WeierstrassCurve K) [W.IsElliptic] (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • W.minimal R = (J • W).minimal R := by simp [D, minimal, mul_smul]
  let : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  obtain ⟨C', hC'⟩ := minimal_change_lifts R D hD
  exact (localPolynomial_eq_of_integral_change R W (J • W) C' (by rw [hC', hD])).symm

end Local

section Transport

open IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  {K L : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra S L] [IsFractionRing S L]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
  [IsFractionRing R K] [IsFractionRing S L] in
private lemma map_base (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x)) (M : WeierstrassCurve R) :
    (M⁄K).map e.toRingHom = (M.map r.toRingHom)⁄L := by
  ext <;> simp [baseChange, hι]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsDomain S] [IsDiscreteValuationRing S]
  [IsFractionRing R K] [IsFractionRing S L] in
private lemma integral_map (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x))
    (W : WeierstrassCurve K) [IsIntegral R W] : IsIntegral S (W.map e.toRingHom) := by
  refine ⟨(W.integralModel R).map r.toRingHom, ?_⟩
  rw [← map_base r e hι, baseChange_integralModel_eq]

/-- A compatible equivalence of discretely valued fraction fields preserves
minimality of each particular model. -/
theorem minimal_map (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x))
    (hv : ∀ x : K, valuation L (IsDiscreteValuationRing.maximalIdeal S) (e x) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x)
    (W : WeierstrassCurve K) [IsMinimal R W] : IsMinimal S (W.map e.toRingHom) := by
  let : IsIntegral S (W.map e.toRingHom) := integral_map r e hι W
  refine ⟨maximalFor_iff_forall_gt.mpr ⟨by simpa using (inferInstance : IsIntegral S (W.map e.toRingHom)),
    fun {J} hgt hJI ↦ ?_⟩⟩
  let V := J.map e.symm.toRingHom
  have hmap : (V • W).map e.toRingHom = J • W.map e.toRingHom := by
    rw [← map_variableChange]
    simp [V, VariableChange.map_map, VariableChange.map_id]
  have hι' (x : S) : e.symm (algebraMap S L x) = algebraMap R K (r.symm x) := by
    apply e.injective
    simp [hι]
  have hb := integral_map r.symm e.symm hι' (J • W.map e.toRingHom)
  rw [← hmap, WeierstrassCurve.map_map] at hb
  have : IsIntegral R (V • W) := by simpa [WeierstrassCurve.map_id] using hb
  have hle := val_le_minimal R W V
  rw [one_smul] at hgt
  change (valuation_Δ_aux S (W.map e.toRingHom)).val <
    (valuation_Δ_aux S (J • W.map e.toRingHom)).val at hgt
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, ← hmap,
    map_Δ, map_Δ] at hgt
  exact (not_lt_of_ge hle) (by simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hv] using hgt)

private lemma reduction_map (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x))
    (U : WeierstrassCurve K) [IsMinimal R U] [IsMinimal S (U.map e.toRingHom)] :
    (U.map e.toRingHom).reduction S =
      (U.reduction R).map (ResidueField.mapEquiv r).toRingHom := by
  have hi : (U.map e.toRingHom).integralModel S = (U.integralModel R).map r.toRingHom := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective S L)
    change ((U.map e.toRingHom).integralModel S)⁄L = _
    rw [baseChange_integralModel_eq]
    change U.map e.toRingHom = ((U.integralModel R).map r.toRingHom)⁄L
    rw [← map_base r e hι, baseChange_integralModel_eq]
  unfold reduction
  rw [hi, WeierstrassCurve.map_map, WeierstrassCurve.map_map]
  rfl

private lemma localPolynomial_of_minimal (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (U : WeierstrassCurve K) [U.IsElliptic] [IsMinimal R U] :
    U.localPolynomial R = fiberPolynomial (U.reduction R) := by
  let J := (U.exists_isMinimal R).choose
  have hJ : J • U = U.minimal R := rfl
  obtain ⟨C', hC'⟩ := minimal_change_lifts R J hJ
  rw [localPolynomial_eq_fiber, reduction_change R C' (by rw [hC', hJ]), fiberPolynomial_change]

/-- The registered local Euler polynomial transports through a commuting
equivalence of DVRs and their fraction fields preserving the normalized valuation. -/
theorem localPolynomial_map (r : R ≃+* S) (e : K ≃+* L)
    (hι : ∀ x : R, e (algebraMap R K x) = algebraMap S L (r x))
    (hv : ∀ x : K, valuation L (IsDiscreteValuationRing.maximalIdeal S) (e x) =
      valuation K (IsDiscreteValuationRing.maximalIdeal R) x)
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map e.toRingHom).localPolynomial S = W.localPolynomial R := by
  let U := W.minimal R
  let : U.IsElliptic := by dsimp [U, minimal]; infer_instance
  let : IsMinimal S (U.map e.toRingHom) := minimal_map r e hι hv U
  have hc : (U.map e.toRingHom).localPolynomial S = (W.map e.toRingHom).localPolynomial S := by
    change (((W.exists_isMinimal R).choose • W).map e.toRingHom).localPolynomial S = _
    rw [← map_variableChange, localPolynomial_change]
  rw [← hc, localPolynomial_of_minimal S, reduction_map r e hι, fiberPolynomial_map,
    localPolynomial_eq_fiber]

end Transport

end BSDLocalModelTransport

end


/- Source: BSDTwistPointTrace -/
section

/-! Point counts on the quadratic twists y²=x³−q²x. The supplementary
character count is Mathlib's quadraticChar_card_sqrts. -/

namespace BSDTwistPointTrace

open WeierstrassCurve
open scoped BigOperators Classical
noncomputable section

def curve {R : Type*} [CommRing R] (q : R) : WeierstrassCurve R := ⟨0,0,0,-q^2,0⟩

theorem curve_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R) :
    (curve q).map f = curve (f q) := by ext <;> simp [curve]

theorem delta_curve {R : Type*} [CommRing R] (q : R) : (curve q).Δ = (2*q)^6 := by
  simp [curve,Δ,b₂,b₄,b₆,b₈]
  ring

theorem c4_curve {R : Type*} [CommRing R] (q : R) : (curve q).c₄ = 48*q^2 := by
  simp [curve,c₄,b₂,b₄]
  ring

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def trace (q : F) : ℤ := (Nat.card F : ℤ)+1-Nat.card (curve q).toAffine.Point

omit [Fintype F] [DecidableEq F] in
private theorem two_ne (h : ringChar F ≠ 2) : (2:F) ≠ 0 :=
  Ring.two_ne_zero h

theorem trace_sum (hF : ringChar F ≠ 2) {q : F} (hq : q ≠ 0) :
    trace q = -∑ x : F, quadraticChar F (x^3-q^2*x) := by
  classical
  have hdisc : (curve q).Δ ≠ 0 := by rw [delta_curve]; exact pow_ne_zero _ (mul_ne_zero (two_ne hF) hq)
  have hns (x y : F) : (curve q).toAffine.Nonsingular x y ↔ y^2 = x^3-q^2*x := by
    rw [← (curve q).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hdisc,Affine.equation_iff]
    simp [curve,sub_eq_add_neg]
  let B := (x : F) × {y : F // y^2 = x^3-q^2*x}
  let e : {p : F×F // (curve q).toAffine.Nonsingular p.1 p.2} ≃ B := {
    toFun := fun p ↦ ⟨p.val.1,p.val.2,(hns _ _).mp p.property⟩
    invFun := fun p ↦ ⟨(p.1,p.2.val),(hns _ _).mpr p.2.property⟩
    left_inv := by rintro ⟨⟨x,y⟩,h⟩; rfl
    right_inv := by rintro ⟨x,y⟩; rfl }
  have hnum := Nat.card_congr ((curve q).toAffine.nonsingularPointEquiv.trans e.optionCongr)
  change Nat.card (curve q).toAffine.Point = Nat.card (Option B) at hnum
  rw [Finite.card_option] at hnum
  have hB : Nat.card B = ∑ x : F, Nat.card {y : F // y^2 = x^3-q^2*x} := Nat.card_sigma
  rw [hB] at hnum
  have hfib (s : F) : (Nat.card {y : F // y^2=s} : ℤ) = quadraticChar F s+1 := by
    have hs := quadraticChar_card_sqrts hF s
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at hs
    exact hs
  simp only [trace,hnum,Nat.cast_add,Nat.cast_one,Nat.cast_sum,hfib,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_one]
  rw [Nat.card_eq_fintype_card]
  ring

theorem trace_twist (hF : ringChar F ≠ 2) {q : F} (hq : q ≠ 0) :
    trace q = quadraticChar F q * trace (1:F) := by
  classical
  let f (x : F) := quadraticChar F (x^3-q^2*x)
  have he : ∑ x, f (q*x) = ∑ x, f x := Equiv.sum_comp (Equiv.mulLeft₀ q hq) f
  have hχ (x : F) : f (q*x) = quadraticChar F q * quadraticChar F (x^3-x) := by
    dsimp [f]
    rw [show (q*x)^3-q^2*(q*x)=q^2*(q*(x^3-x)) by ring,
      map_mul,map_mul,quadraticChar_sq_one' hq,one_mul]
  rw [trace_sum hF hq,trace_sum hF one_ne_zero]
  change -(∑ x, f x) = _
  rw [← he]
  simp only [hχ, ← Finset.mul_sum, one_pow,one_mul,mul_neg]

theorem prime_trace (l : ℕ) [hl : Fact l.Prime] (hl₂ : l ≠ 2) (q : ℕ) (hq : ¬l ∣ q) :
    trace (q:ZMod l) = legendreSym l q * trace (1:ZMod l) := by
  have hn : (q:ZMod l) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hq
  simpa [legendreSym] using trace_twist ((ZMod.ringChar_zmod_n l).trans_ne hl₂) hn

end
end BSDTwistPointTrace

end


/- Source: BSDTwistEulerLocal -/
section

/-! Local Euler polynomials for the genuine registered rational curves y²=x³−q²x.
The change between two minimal representatives uses the integral-model
comparison from BSDLocalModelTransport, based on Silverman VII.1.3(b). -/

namespace BSDTwistEulerLocal

open WeierstrassCurve Polynomial IsDedekindDomain HeightOneSpectrum IsLocalRing
open BSDLocalModelTransport BSDTwistPointTrace
open scoped WithZero Classical
noncomputable section

section DVR
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An integral Weierstrass model with discriminant order less than twelve
is minimal. The discriminant changes by a twelfth power, and every integral
model has nonnegative discriminant order. -/
theorem minimal_of_discriminant (W : WeierstrassCurve K) [hW : IsIntegral R W]
    (h : WithZero.exp (-12:ℤ) < (IsDiscreteValuationRing.maximalIdeal R).valuation K W.Δ) :
    IsMinimal R W := by
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hΔ : v W.Δ ≠ 0 := (WithZero.exp_pos.trans h).ne'
  have ha : -12 < WithZero.log (v W.Δ) := WithZero.lt_log_of_exp_lt h
  constructor
  apply maximalFor_iff_forall_gt.mpr
  refine ⟨by simpa using hW,?_⟩
  intro J hgt hJ
  let : IsIntegral R (J • W) := hJ
  have hL := (valuation_Δ_aux R (J • W)).property
  change (valuation_Δ_aux R ((1 : VariableChange K) • W)).val < (valuation_Δ_aux R (J • W)).val at hgt
  rw [one_smul,valuation_Δ_aux_eq_of_isIntegral,valuation_Δ_aux_eq_of_isIntegral] at hgt
  rw [valuation_Δ_aux_eq_of_isIntegral] at hL
  let z := v ((J.u⁻¹ : Kˣ) : K)
  have hz : z ≠ 0 := (_root_.map_ne_zero _).mpr (Units.ne_zero _)
  have he : v (J • W).Δ = z^12 * v W.Δ := by rw [variableChange_Δ,map_mul,map_pow]
  change v W.Δ < v (J • W).Δ at hgt
  change v (J • W).Δ ≤ 1 at hL
  rw [he] at hgt hL
  have hn := mul_ne_zero (pow_ne_zero 12 hz) hΔ
  have h₁ := (WithZero.log_lt_log hΔ hn).mpr hgt
  have h₂ := (WithZero.log_le_log hn one_ne_zero).mpr hL
  simp only [WithZero.log_mul (pow_ne_zero 12 hz) hΔ, WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at h₁ h₂
  omega

/-- This identity reads the registered factor using any integral representative
whose displayed parameter 2q is a unit or a uniformizer in the DVR. -/
theorem localPolynomial_curve (q : ℕ) [CharZero K] (hq : q ≠ 0)
    (hp : IsUnit (2*(q:R)) ∨ Irreducible (2*(q:R))) :
    (curve (q:K)).localPolynomial R = fiberPolynomial (curve (q:ResidueField R)) := by
  let W := curve (q:K)
  let M := curve (q:R)
  let v := (IsDiscreteValuationRing.maximalIdeal R).valuation K
  have hmap : M⁄K = W := by rw [baseChange,curve_map]; simp [W]
  let : IsIntegral R W := ⟨M,hmap.symm⟩
  let : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr (by
    change (curve (q:K)).Δ ≠ 0; rw [delta_curve]; exact pow_ne_zero _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hq)))⟩
  have hv : v (2*(q:K)) = 1 ∨ v (2*(q:K)) = WithZero.exp (-1:ℤ) := by
    have hh : algebraMap R K (2*(q:R)) = 2*(q:K) := by simp only [map_mul,map_natCast,map_ofNat]
    rw [← hh]
    rcases hp with hu | hir
    · exact Or.inl ((valuation_eq_one_iff_notMem _).mpr (notMem_maximalIdeal.mpr hu))
    · exact Or.inr (by rw [show v (algebraMap R K (2*(q:R))) = (IsDiscreteValuationRing.maximalIdeal R).intValuation (2*(q:R)) from valuation_of_algebraMap _ _,
          intValuation_singleton _ hir.ne_zero hir.maximalIdeal_eq])
  let : IsMinimal R W := minimal_of_discriminant R W (by
    change WithZero.exp (-12:ℤ) < v (curve (q:K)).Δ
    rw [delta_curve,map_pow]
    rcases hv with h | h
    · rw [h,one_pow,← (WithZero.exp_zero (M:=ℤ)),WithZero.exp_lt_exp]; decide
    · rw [h,← WithZero.exp_nsmul,WithZero.exp_lt_exp]; decide)
  have hred : W.reduction R = curve (q:ResidueField R) := by
    have hi : W.integralModel R = M := by
      apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      exact (baseChange_integralModel_eq R W).trans hmap.symm
    rw [reduction,hi,show M = curve (q:R) from rfl,curve_map,map_natCast]
  let J := (W.exists_isMinimal R).choose
  have hJ : J • W = W.minimal R := rfl
  obtain ⟨C,hC⟩ := minimal_change_lifts R J hJ
  change W.localPolynomial R = _
  rw [localPolynomial_eq_fiber,reduction_change R C (by rw [hC,hJ]),fiberPolynomial_change,hred]

end DVR

open NumberField

local instance primeFact (l : Nat.Primes) : Fact (Nat.Prime (l:ℕ)) := ⟨l.property⟩

abbrev placePrime (v : HeightOneSpectrum (𝓞 ℚ)) : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v

abbrev registeredPolynomial (q : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) : ℤ[X] :=
  ((curve (q:ℚ)).baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)

/-- Identifies the registered local polynomial at the rational prime ideal,
including the minimal-model choice, with the polynomial of this explicit
finite-field equation. Includes the untwisted parameter 1. -/
theorem registered_eq_fiber (q : ℕ) (hsq : Squarefree q) (hodd : Odd q)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    registeredPolynomial q v = fiberPolynomial (curve (q:ZMod (placePrime v))) := by
  let l := placePrime v
  let R := v.adicCompletionIntegers ℚ
  let k := v.adicCompletion ℚ
  let : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ k).injective
  let r : R ≃+* ℤ_[l] := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  let e : ResidueField R ≃+* ZMod l := (ResidueField.mapEquiv r).trans PadicInt.residueField
  have hi : Irreducible (l:R) := (MulEquiv.irreducible_iff r).mp
    (by rw [map_natCast]; exact PadicInt.irreducible_p)
  have hu (n : ℕ) (hn : ¬(l:ℕ) ∣ n) : IsUnit (n:R) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    apply fun h ↦ (show (n:ZMod l) ≠ 0 by simpa [ZMod.natCast_eq_zero_iff] using hn) ?_
    simpa only [map_natCast, map_zero] using congrArg e h
  have hu₂ (h : (l:ℕ) ≠ 2) : IsUnit (2:R) := by
    have hh : ¬(l:ℕ) ∣ 2 := by
      intro hh
      exact h ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left l.property.ne_one)
    simpa using hu 2 hh
  have h2q : IsUnit (2*(q:R)) ∨ Irreducible (2*(q:R)) := by
    by_cases h : (l:ℕ) = 2
    · have h₂ : Irreducible (2:R) := by simpa only [h, Nat.cast_ofNat] using hi
      have hunit : IsUnit (q:R) := hu q (by simpa only [h] using hodd.not_two_dvd_nat)
      exact Or.inr ((irreducible_mul_isUnit hunit).mpr h₂)
    by_cases hdiv : (l:ℕ) ∣ q
    · obtain ⟨t, ht⟩ := hdiv
      have hlt : ¬ (l:ℕ) ∣ t := by
        intro hd
        apply (Nat.squarefree_iff_prime_squarefree.mp hsq (l:ℕ) l.property)
        rw [ht]
        exact Nat.mul_dvd_mul_left _ hd
      have hqirr : Irreducible (q:R) := by
        rw [ht, Nat.cast_mul]
        exact (irreducible_mul_isUnit (hu t hlt)).mpr hi
      exact Or.inr ((irreducible_isUnit_mul (hu₂ h)).mpr hqirr)
    · exact Or.inl ((hu₂ h).mul (hu q hdiv))
  have hq0 : q ≠ 0 := hsq.ne_zero
  unfold registeredPolynomial
  rw [baseChange,curve_map,map_natCast]
  refine (localPolynomial_curve (K:=k) R q hq0 h2q).trans ?_
  exact (fiberPolynomial_map _ e).symm.trans (congrArg fiberPolynomial ((curve_map e.toRingHom _).trans (congrArg curve (map_natCast e.toRingHom q))))

/-- All bad factors (including the fiber in characteristic two) are additive. -/
theorem fiber_bad (l : ℕ) [Fact l.Prime] (q : ℕ) (h : l=2 ∨ l ∣ q) :
    fiberPolynomial (curve (q:ZMod l)) = 1 := by
  have hh : (2:ZMod l)=0 ∨ (q:ZMod l)=0 := h.elim
    (by rintro rfl; exact Or.inl (ZMod.natCast_self 2)) (fun hq ↦ Or.inr ((ZMod.natCast_eq_zero_iff _ _).mpr hq))
  have hd : (curve (q:ZMod l)).Δ = 0 := by rcases hh with he | he <;> simp [delta_curve, he]
  have hc : (curve (q:ZMod l)).c₄ = 0 := by
    rcases hh with he | he
    · rw [c4_curve,show (48:ZMod l)=24*2 by norm_num,he]; simp
    · simp [c4_curve,he]
  simp [fiberPolynomial,hd,hc]

theorem fiber_good (l : ℕ) [Fact l.Prime] (q : ℕ) (hl : l ≠ 2) (hq : ¬l ∣ q) :
    fiberPolynomial (curve (q:ZMod l)) =
      1 - C (legendreSym l q * trace (1:ZMod l))*X + C (l:ℤ)*X^2 := by
  have h1 : (2:ZMod l) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n l).trans_ne hl)
  have hq' : (q:ZMod l) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hq
  have hd : (curve (q:ZMod l)).Δ ≠ 0 := by rw [delta_curve]; exact pow_ne_zero 6 (mul_ne_zero h1 hq')
  have hcard : Nat.card (ZMod l) = l := by simp [Nat.card_eq_fintype_card]
  rw [fiberPolynomial,if_pos hd]
  change 1-C (trace (q:ZMod l))*X+C (Nat.card (ZMod l):ℤ)*X^2=_
  rw [prime_trace l hl q hq,hcard]

/-- Twisting the parameter by q substitutes (q/l)X for X in the genuine
registered polynomial at every rational prime, including every prime dividing 2q. -/
theorem registered_twist (q : ℕ) (hq : Squarefree q) (hodd : Odd q)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    registeredPolynomial q v = (registeredPolynomial 1 v).comp (C (legendreSym (placePrime v) q)*X) := by
  let l := placePrime v
  rw [registered_eq_fiber q hq hodd, registered_eq_fiber 1 squarefree_one (by decide)]
  change fiberPolynomial (curve (q:ZMod l)) = (fiberPolynomial (curve ((1:ℕ):ZMod l))).comp (C (legendreSym l q)*X)
  by_cases h2 : (l:ℕ)=2
  · rw [fiber_bad l q (Or.inl h2),fiber_bad l 1 (Or.inl h2),one_comp]
  rw [fiber_good l 1 h2 l.property.not_dvd_one]
  have hone : legendreSym l (1:ℕ)=1 := by simp
  rw [hone,one_mul]
  by_cases hq' : (l:ℕ) ∣ q
  · have hzero : legendreSym l q=0 := (legendreSym.eq_zero_iff l _).mpr (by
      exact_mod_cast (ZMod.natCast_eq_zero_iff q l).mpr hq')
    rw [fiber_bad l q (Or.inr hq'),hzero]
    simp
  · rw [fiber_good l q h2 hq']
    have hs : legendreSym l q ^ 2 = 1 := legendreSym.sq_one l (by
      exact_mod_cast (show (q:ZMod l) ≠ 0 by simpa [ZMod.natCast_eq_zero_iff] using hq'))
    simp only [add_comp,sub_comp,mul_comp,one_comp,C_comp,X_comp,pow_comp,mul_pow,← map_pow,hs,map_one,one_mul,map_mul]
    ring

end
end BSDTwistEulerLocal

end


/- Source: BSDTwistLFunction -/
section

/-! Quadratic twists of the registered Euler factors and Dirichlet coefficients.
Uses the checked point-count twist and local minimality at all rational primes. -/

namespace BSDTwistLFunction

open WeierstrassCurve Polynomial BSDTwistPointTrace BSDTwistEulerLocal
open IsDedekindDomain HeightOneSpectrum NumberField IsLocalRing ArithmeticFunction
open Filter
open scoped Classical BigOperators
noncomputable section

local instance (l : Nat.Primes) : Fact (Nat.Prime (l:ℕ)) := ⟨l.property⟩

private theorem rescale_poly (a : ℤ) (P : ℤ[X]) :
    ((P.comp (C a * X) : ℤ[X]) : PowerSeries ℤ) = PowerSeries.rescale a (P : PowerSeries ℤ) := by
  have hc (b : ℤ) : PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b := by
    have hb : PowerSeries.C b = (b:PowerSeries ℤ) := map_intCast PowerSeries.C b
    rw [hb,map_intCast]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [add_comp,coe_add,map_add,hP,hQ]
  | monomial n b => simp only [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,Polynomial.coe_mul,
      coe_C,coe_X,coe_pow,map_mul,map_pow,hc,PowerSeries.rescale_X]

private theorem constant_polynomial (q : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    PowerSeries.constantCoeff (registeredPolynomial q v : PowerSeries ℤ) = 1 := by
  unfold registeredPolynomial localPolynomial
  split_ifs <;> simp

abbrev localSeries (q : ℕ) (v : HeightOneSpectrum (𝓞 ℚ)) :=
  ((curve (q:ℚ)).baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)

theorem localSeries_twist (q : ℕ) (hq : Squarefree q) (hodd : Odd q) (v : HeightOneSpectrum (𝓞 ℚ)) :
    localSeries q v = PowerSeries.rescale (legendreSym (placePrime v) q) (localSeries 1 v) := by
  let χ := legendreSym (placePrime v) q
  let P := (registeredPolynomial 1 v : PowerSeries ℤ)
  let Q := (registeredPolynomial q v : PowerSeries ℤ)
  have hpoly : Q = PowerSeries.rescale χ P := by
    dsimp [Q,P,χ]; rw [registered_twist q hq hodd v,rescale_poly]
  apply inv_unique (x:=Q)
  · exact PowerSeries.mul_invOfUnit Q 1 (constant_polynomial q v)
  · have h1 : P * localSeries 1 v = 1 := PowerSeries.mul_invOfUnit P 1 (constant_polynomial 1 v)
    rw [hpoly,←map_mul,h1,map_one]

theorem local_coeff_twist (q : ℕ) (hq : Squarefree q) (hodd : Odd q) (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    PowerSeries.coeff k (localSeries q v) =
      legendreSym (placePrime v) q ^ k * PowerSeries.coeff k (localSeries 1 v) := by
  rw [localSeries_twist q hq hodd,PowerSeries.coeff_rescale]

theorem residue_card (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (ResidueField (v.adicCompletionIntegers ℚ)) = placePrime v := by
  let e := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv
  let f := (ResidueField.mapEquiv e).trans PadicInt.residueField
  exact (Nat.card_congr f.toEquiv).trans (by simp [Nat.card_eq_fintype_card,placePrime])

/-- Multiplication coefficientwise by the Jacobi symbol respects Dirichlet
convolution. At positive indices its complete multiplicativity suffices. -/
def twist (q : ℕ) : ArithmeticFunction ℤ →* ArithmeticFunction ℤ where
  toFun f := ⟨fun n ↦ jacobiSym q n * f n,by simp⟩
  map_one' := by
    ext n
    change jacobiSym q n * (1:ArithmeticFunction ℤ) n = _
    by_cases hn : n=1 <;> simp [hn]
  map_mul' f g := by
    ext n
    change jacobiSym q n * ((f*g) n) = _
    change jacobiSym q n * (∑ z ∈ n.divisorsAntidiagonal, f z.1*g z.2) = ∑ z ∈ n.divisorsAntidiagonal, (jacobiSym q z.1*f z.1)*(jacobiSym q z.2*g z.2)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    have ha : a ≠ 0 := fun h ↦ hn (by rw [← he,h,zero_mul])
    have hb : b ≠ 0 := fun h ↦ hn (by rw [← he,h,mul_zero])
    change jacobiSym q n*(f a*g b) = (jacobiSym q a*f a)*(jacobiSym q b*g b)
    rw [← he,jacobiSym.mul_right' _ ha hb]
    ring

theorem local_factor_twist (q : ℕ) (hq : Squarefree q) (hodd : Odd q) (v : HeightOneSpectrum (𝓞 ℚ)) :
    ofPowerSeries (placePrime v) (localSeries q v) =
      twist q (ofPowerSeries (placePrime v) (localSeries 1 v)) := by
  ext n
  let l := placePrime v
  have hl : 1 < (l:ℕ) := l.property.one_lt
  change ofPowerSeries l (localSeries q v) n = jacobiSym q n * ofPowerSeries l (localSeries 1 v) n
  by_cases hn : ∃ k : ℕ, (l:ℕ)^k=n
  · obtain ⟨k,rfl⟩ := hn
    rw [ofPowerSeries_apply_pow hl,ofPowerSeries_apply_pow hl,jacobiSym.pow_right,
      ←jacobiSym.legendreSym.to_jacobiSym (l:ℕ) q,local_coeff_twist q hq hodd]
  · simp only [ofPowerSeries_apply hl,Function.extend_apply' _ _ _ hn,Pi.zero_apply,mul_zero]

private theorem convergence (q n : ℕ) :
    ∀ᶠ s : Finset (HeightOneSpectrum (𝓞 ℚ)) in atTop,
      (∏ v ∈ s, ofPowerSeries (placePrime v) (localSeries q v)) n = (curve (q:ℚ)).LFunction n := by
  let u (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ := placePrime v
  have hu : Function.Injective u := fun a b h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  let : Northcott u := ⟨fun n ↦ (Set.finite_Iic n).preimage hu.injOn⟩
  have h := tendsTo_eulerProduct_ofPowerSeries u (localSeries q)
    (fun v ↦ PowerSeries.constantCoeff_invOfUnit _ 1) n
  change ∀ᶠ s in atTop, _ = eulerProduct _ n
  simpa only [LFunction,localEulerFactor,residue_card,u] using h

/-- Every registered Dirichlet coefficient on the entire odd squarefree family:
a_n(E_q) = (q/n) a_n(E_1). -/
theorem lfunction_coeff_twist (q : ℕ) (hq : Squarefree q) (hodd : Odd q) (n : ℕ) :
    (curve (q:ℚ)).LFunction n = jacobiSym q n * (curve (1:ℚ)).LFunction n := by
  obtain ⟨s,hs,ht⟩ := ((convergence q n).and (convergence 1 n)).exists
  rw [← hs,show (curve (1:ℚ)).LFunction n = _ from (by simpa using ht.symm)]
  simp_rw [local_factor_twist q hq hodd,← map_prod]
  rfl

/-- The registered complex L-series itself is the twisted Dirichlet series
of the fixed curve y²=x³−x, for every complex input under Lean's LSeries
convention. -/
theorem lseries_twist (q : ℕ) (hq : Squarefree q) (hodd : Odd q) (s : ℂ) :
    (curve (q:ℚ)).LSeries s =
      LSeries (fun n ↦ (jacobiSym q n : ℂ) * ((curve (1:ℚ)).LFunction n : ℂ)) s := by
  unfold WeierstrassCurve.LSeries
  apply congrArg (fun f : ℕ → ℂ ↦ LSeries f s)
  funext n
  simp only [Function.comp_apply,lfunction_coeff_twist q hq hodd,Int.cast_mul]

end
end BSDTwistLFunction

end


/- Source: BSDTwistBaseCoefficients -/
section

/-! Prime-power coefficients of the registered congruent-number curve over Q.
We isolate the unique rational place with the given residue characteristic. -/
namespace BSDTwistBaseCoefficients

open BSDTwistPointTrace BSDTwistEulerLocal BSDTwistLFunction ArithmeticFunction
open IsDedekindDomain HeightOneSpectrum NumberField WeierstrassCurve Filter
open scoped Classical BigOperators
noncomputable section

abbrev V := HeightOneSpectrum (𝓞 ℚ)
abbrev base := (curve (1:ℚ)).LFunction
abbrev factor (v : V) := ofPowerSeries (placePrime v) (localSeries 1 v)

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem base_mult : base.IsMultiplicative := by
  apply isMultiplicative_eulerProduct
  intro v
  unfold localEulerFactor
  rw [residue_card]
  apply isMultiplicative_ofPowerSeries_of_isPrimePow
  · exact (Nat.prime_iff.mp (placePrime v).property).isPrimePow
  · exact PowerSeries.constantCoeff_invOfUnit _ 1

private theorem away {p : Nat.Primes} {v : V} (hne : placePrime v ≠ p) {j : ℕ} (hj : 0<j) :
    factor v (p.val^j) = 0 := by
  apply (ofPowerSeries_apply (placePrime v).property.one_lt _ _).trans
  rw [Function.extend_apply']; rfl
  rintro ⟨k,hk⟩
  have hd : p.val ∣ (placePrime v:ℕ)^k := hk ▸ dvd_pow_self _ hj.ne'
  exact hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.property (placePrime v).property).mp
    (p.property.dvd_of_dvd_pow hd)).symm)

private theorem mul_neutral {p : Nat.Primes} (a b : ArithmeticFunction ℤ)
    (h1 : b 1=1) (h : ∀ j, 0<j → b (p.val^j)=0) (k : ℕ) :
    (a*b) (p.val^k) = a (p.val^k) := by
  classical
  rw [ArithmeticFunction.mul_apply]
  rw [Finset.sum_eq_single (p.val^k,1)]
  · simp [h1]
  · rintro ⟨i,j⟩ hij hne
    obtain ⟨hm,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hij
    have hd : j ∣ p.val^k := hm ▸ dvd_mul_left j i
    obtain ⟨t,_,rfl⟩ := (Nat.dvd_prime_pow p.property).mp hd
    have ht : 0<t := by
      by_contra! ht
      have hh : t=0 := by omega
      subst t; simp at hm; subst i; exact hne rfl
    simp [h t ht]
  · intro hnot
    exact (hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,pow_ne_zero _ p.property.ne_zero⟩)).elim

private theorem prod_neutral {p : Nat.Primes} (s : Finset V)
    (h : ∀ v∈s, placePrime v≠p) (a : ArithmeticFunction ℤ) (k : ℕ) :
    (a * ∏ v∈s, factor v) (p.val^k) = a (p.val^k) := by
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert v s hv ih =>
      rw [Finset.prod_insert hv,←mul_assoc,ih (fun w hw ↦ h w (Finset.mem_insert_of_mem hw))]
      apply mul_neutral
      · rw [ofPowerSeries_apply_one]; exact PowerSeries.constantCoeff_invOfUnit _ 1
      · exact fun j hj ↦ away (h v (Finset.mem_insert_self ..)) hj

theorem prime_power (p : Nat.Primes) (k : ℕ) :
    base (p.val^k) = PowerSeries.coeff k (localSeries 1 (Rat.HeightOneSpectrum.primesEquiv.symm p)) := by
  classical
  let v : V := Rat.HeightOneSpectrum.primesEquiv.symm p
  let u (w : V) : ℕ := placePrime w
  have hu : Function.Injective u := fun a b h ↦ Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  let : Northcott u := ⟨fun n ↦ (Set.finite_Iic n).preimage hu.injOn⟩
  have h := tendsTo_eulerProduct_ofPowerSeries u (localSeries 1)
    (fun w ↦ PowerSeries.constantCoeff_invOfUnit _ 1) (p.val^k)
  have hh : ∀ᶠ s : Finset V in atTop, (∏ w∈s, factor w) (p.val^k) = base (p.val^k) := by
    simpa only [base,LFunction,localEulerFactor,residue_card,u,factor,localSeries,Nat.cast_one] using h
  obtain ⟨s,hs,hv'⟩ := (hh.and (eventually_ge_atTop ({v}:Finset V))).exists
  have hv : v∈s := hv' (Finset.mem_singleton_self v)
  rw [←hs,← Finset.mul_prod_erase s (fun w ↦ factor w) hv,
    prod_neutral (s.erase v) (fun w hw he ↦ (Finset.mem_erase.mp hw).1
      (Rat.HeightOneSpectrum.primesEquiv.injective (he.trans (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p).symm)))]
  change ofPowerSeries (placePrime v) _ _ = _
  rw [show placePrime v=p from Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p,
    ofPowerSeries_apply_pow p.property.one_lt]

abbrev vOf (p : Nat.Primes) : V := Rat.HeightOneSpectrum.primesEquiv.symm p
abbrev loc (p : Nat.Primes) := localSeries 1 (vOf p)

private theorem norm_eq (p : Nat.Primes) : placePrime (vOf p) = p :=
  Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply p

private theorem polynomial_good (p : Nat.Primes) (hp : p.val≠2) :
    registeredPolynomial 1 (vOf p) =
      1 - Polynomial.C (trace (1:ZMod p.val))*Polynomial.X + Polynomial.C (p.val:ℤ)*Polynomial.X^2 := by
  rw [registered_eq_fiber 1 squarefree_one (by decide), norm_eq,
    fiber_good p.val 1 hp p.property.not_dvd_one]
  simp

private theorem loc_times (p : Nat.Primes) :
    loc p * (registeredPolynomial 1 (vOf p) : PowerSeries ℤ) = 1 := by
  apply PowerSeries.invOfUnit_mul _ 1
  unfold localPolynomial
  split_ifs <;> simp

theorem zero_at_two (k : ℕ) (hk : 0<k) : base (2^k) = 0 := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have h := loc_times p
  rw [registered_eq_fiber 1 squarefree_one (by decide),norm_eq,
    fiber_bad p.val 1 (Or.inl rfl),Polynomial.coe_one,mul_one] at h
  rw [show 2^k=p.val^k from rfl,prime_power,show localSeries 1 (vOf p)=1 from h]
  simp [PowerSeries.coeff_one,hk.ne']

private theorem coefficient_equation (p : Nat.Primes) (hp : p.val≠2) :
    loc p - (PowerSeries.C (trace (1:ZMod p.val)) * loc p)*PowerSeries.X +
      (PowerSeries.C (p.val:ℤ) * loc p)*PowerSeries.X^2 = 1 := by
  have h := loc_times p
  rw [polynomial_good p hp] at h
  simp only [Polynomial.coe_add,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,
    Polynomial.coe_X,Polynomial.coe_C,Polynomial.coe_pow] at h
  linear_combination h

theorem good_first (p : Nat.Primes) (hp : p.val≠2) : base p.val = trace (1:ZMod p.val) := by
  have h := congrArg (PowerSeries.coeff 1) (coefficient_equation p hp)
  have h0 : PowerSeries.coeff 0 (loc p)=1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  rw [show base p.val=PowerSeries.coeff 1 (loc p) by simpa only [pow_one] using prime_power p 1]
  simp only [map_add,map_sub,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_one] at h
  norm_num [h0] at h
  omega

theorem good_recurrence (p : Nat.Primes) (hp : p.val≠2) (k : ℕ) :
    base (p.val^(k+2)) = trace (1:ZMod p.val) * base (p.val^(k+1)) - (p.val:ℤ)*base (p.val^k) := by
  have h := congrArg (PowerSeries.coeff (k+2)) (coefficient_equation p hp)
  simp only [map_add,map_sub,PowerSeries.coeff_mul_X_pow,PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_one] at h
  rw [prime_power,prime_power,prime_power]
  simp at h
  linear_combination h


end
end BSDTwistBaseCoefficients

end


/- Source: BSDTwistContinuation -/
section

/-! Passage from an actual width-one weight-two cusp witness to the
registered Hasse–Weil continuation on the normalizing half-plane Re(s)>2 by the cusp-form Dirichlet series. -/
namespace BSDTwistContinuation

open UpperHalfPlane MatrixGroups
open scoped Topology

/-- The original cusp form and its L-function are retained in the conclusion. -/
theorem continuation_of_coefficients {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty=1) (F : CuspForm Γ 2)
    (hc : ∀ n:ℕ, (qExpansion 1 F).coeff n = (E.LFunction n : ℂ)) :
    TunnellTwistEntireness E (ModularForm.L (by decide : (0:ℤ)<2) F) := by
  let L := ModularForm.L (by decide : (0:ℤ)<2) F
  have hL : ∀ s, AnalyticAt ℂ L s := (CuspForm.differentiable_L (by decide : (0:ℤ)<2) F).analyticAt
  refine ⟨hL, ?_⟩
  intro s hs
  have h := CuspForm.hasSum_L (by decide : (0:ℤ)<2) F (s:=s) (by norm_num; exact hs)
  rw [hw] at h
  simp only [Complex.ofReal_one,Complex.one_cpow,one_mul,hc] at h
  have hs0 : s≠0 := by rintro rfl; norm_num at hs
  simpa only [L,WeierstrassCurve.LSeries,LSeries,LSeries.term_of_ne_zero' hs0,Function.comp_apply] using h.tsum_eq.symm

end BSDTwistContinuation

end


/- Source: BSDTwistCuspFamily -/
section

/-! Registered coefficients of y²=x³−q²x as Fourier coefficients.
The base eta form, the arithmetic of its coefficients, and periodic twisting
are @ysanatomic's merged Tunnell even development, reduction #1145 and
modularity #1189, with children #1240 and #1485. The character-periodicity
calculation below follows the argument in its twist_modularity. -/

namespace BSDTwistCuspFamily

open BSDTwistPointTrace BSDTwistBaseCoefficients BSDTwistLFunction
open OMA.R_CongruentNumber_Tunnell_even_R1_H1_R1
open UpperHalfPlane MatrixGroups ArithmeticFunction
open scoped BigOperators Classical
noncomputable section

open Polynomial in
def etaCoeff (n : ℕ) : ℤ :=
  (X * ∏ k ∈ Finset.Icc 1 n, ((1-(X:ℤ[X])^(4*k))^2 * (1-X^(8*k))^2)).coeff n

open Polynomial in
theorem eta_even (n : ℕ) (hn : Even n) : etaCoeff n = 0 := by
  cases n with
  | zero => simp [etaCoeff]
  | succ n =>
    have hn' : ¬2∣n := by obtain ⟨k,hk⟩ := hn; omega
    let P : ℤ[X] := ∏ k∈Finset.Icc 1 (n+1), ((1-X^(2*k))^2 * (1-X^(4*k))^2)
    have hp : expand ℤ 2 P = ∏ k∈Finset.Icc 1 (n+1), ((1-(X:ℤ[X])^(4*k))^2*(1-X^(8*k))^2) := by
      simp only [P,map_prod,map_mul,map_sub,map_pow,map_one,expand_X,←pow_mul,←Nat.mul_assoc]
    rw [etaCoeff,coeff_X_mul,←hp,coeff_expand (by decide : 0<2),if_neg hn']

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The two finite Jacobi identities proved in @ysanatomic's #1485. -/
private theorem base_arithmetic : OMA.R_CongruentNumber_Tunnell_even_R1_H1_R1.H2 :=
  TunnellArithmetic.arithmetic_of_jacobi
    (TunnellTruncated.cubic_congruence (fun N ↦ TunnellCubicFinite.cubic (Polynomial.X^8) N))
    (TunnellTruncated.theta_congruence (fun d N ↦
      TunnellBalanced.balanced (TunnellTruncated.trunc d (Polynomial.X^4)) N))

private theorem eta_trace (p : Nat.Primes) (hp : p.val≠2) :
    etaCoeff p.val = trace (1:ZMod p.val) := by
  have h := base_arithmetic.2.1 p hp
  let : (TunnellCoates.E (1:ZMod p.val)).IsElliptic :=
    TunnellCoates.E_elliptic (Ring.two_ne_zero ((ZMod.ringChar_zmod_n p.val).trans_ne hp)) one_ne_zero
  have hcard := TunnellCoates.card_points (1:ZMod p.val)
  change Nat.card (curve (1:ZMod p.val)).toAffine.Point = _ at hcard
  simp only [one_pow,one_mul] at hcard
  unfold trace
  rw [hcard,show Nat.card (ZMod p.val)=p.val by simp [Nat.card_eq_fintype_card]]
  change etaCoeff p.val = _ at h
  push_cast; omega

theorem base_coeff (n : ℕ) : etaCoeff n = base n := by
  have hmul := base_arithmetic.1
  have hr := base_arithmetic.2.2
  have h1 : etaCoeff 1=1 := eta_one
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [etaCoeff]
  | one => exact h1.trans base_mult.map_one.symm
  | coprime a b _ _ hc ha hb =>
      exact (hmul a b hc).trans ((congrArg₂ (·*·) ha hb).trans (base_mult.map_mul_of_coprime hc).symm)
  | prime_pow l k hl hk =>
      by_cases h2 : l=2
      · subst l; rw [eta_even _ (Even.pow_of_ne_zero (by decide : Even 2) hk.ne'),zero_at_two _ hk]
      let p : Nat.Primes := ⟨l,hl⟩
      have hp : etaCoeff l=base l := (eta_trace p h2).trans (good_first p h2).symm
      clear hk
      induction k using Nat.twoStepInduction with
      | zero => simpa only [pow_zero] using h1.trans base_mult.map_one.symm
      | one => simpa only [pow_one] using hp
      | more k h₀ h₁ =>
          change etaCoeff (p.val^(k+2))=base (p.val^(k+2))
          rw [show etaCoeff (p.val^(k+2))=etaCoeff p.val*etaCoeff (p.val^(k+1))-(p.val:ℤ)*etaCoeff (p.val^k) from hr p h2 k,
            good_recurrence p h2,eta_trace p h2,h₁,h₀]

/-- The actual coefficients, including index zero, for any given base eta-form witness. -/
theorem base_qExpansion {Γ : Subgroup (GL (Fin 2) ℝ)} (F : CuspForm Γ 2)
    (h : ∀ n, (qExpansion 1 F).coeff n = (etaCoeff n : ℂ)) (n : ℕ) :
    (qExpansion 1 F).coeff n = (base n : ℂ) := by rw [h,base_coeff]

/-- Retain the literal analytic eta-product witness from @ysanatomic's #1240
as well as all registered coefficients. -/
theorem base_eta_form : ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.strictWidthInfty=1 ∧
    ∃ F : CuspForm Γ 2, ⇑F=TunnellEtaValue.etaValue ∧
      ∀ m, (qExpansion 1 F).coeff m = (base m : ℂ) := by
  obtain ⟨Γ,hΓ,hw,F,hF⟩ := TunnellRoot.exists_eta_base_cusp TunnellEtaValue.etaValue
    TunnellEtaValue.etaValue_hol TunnellEtaValue.etaValue_ne
    TunnellEtaValue.etaValue_period TunnellEtaValue.etaValue_pow
  let : Γ.IsArithmetic := hΓ
  refine ⟨Γ,hΓ,hw,F,hF,base_qExpansion F ?_⟩
  intro m
  rw [qExpansion_coeff,(TunnellEtaValue.cusp_disk_near_zero hw F hF).iteratedDeriv_eq]
  apply TunnellTaylor.base_taylor
  unfold TunnellEtaValue.diskValue
  convert TunnellEtaUniform.base_locallyUniform using 1
  funext D z
  simp only [Polynomial.eval_mul,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_X]

private def weight (q n : ℕ) : ℤ := if Odd n then jacobiSym q n else 0

private theorem weight_mod (q n : ℕ) : weight q (n%(4*q)) = weight q n := by
  have he : Even (4*q) := Even.mul_right (by decide) _
  have h : Odd (n%(4*q)) ↔ Odd n := by
    simp only [Nat.odd_iff,Nat.mod_mod_of_dvd _ he.two_dvd]
  by_cases hn : Odd n
  · simpa [weight,h,hn] using (jacobiSym.mod_right' q hn).symm
  · simp [weight,h,hn]

theorem cusp_witness (q : ℕ) (hq : Squarefree q) (ho : Odd q) :
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.strictWidthInfty = 1 ∧
      ∃ F : CuspForm Γ 2, ∀ n, (qExpansion 1 F).coeff n = ((curve (q:ℚ)).LFunction n : ℂ) := by
  obtain ⟨Γ,hΓ,hw,F,_,hF⟩ := base_eta_form
  let : Γ.IsArithmetic := hΓ
  let : NeZero (4*q) := ⟨Nat.mul_ne_zero (by decide) hq.ne_zero⟩
  let w (a : ZMod (4*q)) : ℂ := weight q a.val
  obtain ⟨H,hH,hwH,G,hG⟩ := TunnellTwistFourier.periodic_twist w hw F
  refine ⟨H,hH,hwH,G,fun n ↦ ?_⟩
  have Hn : (qExpansion 1 G).coeff n = (weight q n:ℂ)*(etaCoeff n:ℂ) := by
    simpa only [w,ZMod.val_natCast,weight_mod,hF,base_coeff] using hG n
  rw [Hn,lfunction_coeff_twist q hq ho,Int.cast_mul,←base_coeff]
  by_cases hn : Odd n
  · simp [weight,hn]
  · simp [weight,hn,eta_even _ (Nat.not_odd_iff_even.mp hn)]

/-- Entire continuation of the registered L-series for every odd squarefree twist. -/
theorem odd_squarefree_continuation (q : ℕ) (hq : Squarefree q) (ho : Odd q) :
    ∃ L, TunnellTwistEntireness (curve (q:ℚ)) L := by
  obtain ⟨Γ,hΓ,hw,F,hF⟩ := cusp_witness q hq ho
  let : Γ.IsArithmetic := hΓ
  exact ⟨_,BSDTwistContinuation.continuation_of_coefficients _ hw F hF⟩

end
end BSDTwistCuspFamily

end
end


section

/-! The Fricke, Γ₀(2) generator and Γ₀(32) transformation proofs below are by
@ysanatomic, merged PR #8470, Git blob 851edfa937279eec5429e780023d3b2fad77ae3a.
The previously registered Fourier coefficient calculation uses their #1240 and #1485. -/

section
/- Disk primitive and level-two Fricke transformation for the conductor-32 eta product. -/

namespace TunnellFricke

open Complex hiding eta
open Function ModularForm Set Filter Metric
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable def h (z : ℂ) := eta z ^2 * eta (2*z)^2
noncomputable def W (z : ℂ) := -1/(2*z)
noncomputable def disk (q : ℂ) := (∏' n : ℕ, (1-(q^4)^(n+1)))^2 *
  (∏' n : ℕ, (1-(q^8)^(n+1)))^2

lemma disk_rot (q : ℂ) : disk (I*q) = disk q := by
  simp [disk,mul_pow,I_pow_four,show Complex.I^8=1 by rw [show 8=4*2 by decide,pow_mul,I_pow_four,one_pow]]

lemma present (z : ℂ) : h z = Periodic.qParam 4 z * disk (Periodic.qParam 4 z) := by
  have h1 : Periodic.qParam 1 z = Periodic.qParam 4 z ^4 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h2 : Periodic.qParam 1 (2*z) = Periodic.qParam 4 z ^8 := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul]; push_cast; congr 1; ring
  have h0 : Periodic.qParam 24 z ^2 * Periodic.qParam 24 (2*z)^2 = Periodic.qParam 4 z := by
    simp only [Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_add]; push_cast; congr 1; ring
  simp only [h,eta,eta_q,h1,h2,mul_pow,disk]
  linear_combination (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 4)^(k+1)))^2 *
    (∏' k : ℕ, (1-(Periodic.qParam 4 z ^ 8)^(k+1)))^2 * h0

lemma sq_csqrt (z : ℂ) (hz : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz,← exp_nat_mul]
  convert Complex.exp_log hz using 2 <;> ring

lemma eta_S_sq (z : ℂ) (hz : 0<z.im) : eta (-1/z)^2 = (-I)*z*eta z^2 := by
  have e : eta (-1/z) = (sqrt I)⁻¹*(sqrt z * eta z) := eta_comp_eq_csqrt_I_inv hz
  rw [e,mul_pow,mul_pow,inv_pow,sq_csqrt I I_ne_zero,sq_csqrt z (ne_zero (⟨z,hz⟩:ℍ)),inv_I]
  ring

lemma h_fricke (z : ℂ) (hz : 0<z.im) : h (W z) = -2*z^2*h z := by
  have hz' : 0<(2*z).im := by simpa [mul_im] using hz
  have hz0 := ne_zero (⟨z,hz⟩:ℍ)
  simp only [h,W,eta_S_sq _ hz',show 2*(-1/(2*z)) = -1/z by field_simp,eta_S_sq _ hz]
  linear_combination 2*z^2*eta z^2*eta (2*z)^2*I_sq

lemma W_mem {z : ℂ} (hz : 0<z.im) : 0<(W z).im := by
  have h2 : 0<(2*z).im := by simpa [mul_im] using hz
  simpa [W,neg_div] using (⟨2*z,h2⟩:ℍ).im_inv_neg_coe_pos

lemma q_T (z : ℂ) : Periodic.qParam 4 (z+1) = I*Periodic.qParam 4 z := by
  simp only [Periodic.qParam]
  push_cast
  rw [show 2*(Real.pi:ℂ)*I*(z+1)/4 = Real.pi/2*I + 2*Real.pi*I*z/4 by ring,
    exp_add,exp_pi_div_two_mul_I]

end TunnellFricke
end
section
/- A reduction proof for Γ₀(2) in the coordinates (a,b,c,d) representing
the integer matrix with rows (a,b) and (2c,d). -/
namespace TunnellEtaLevel

lemma centered (b a : ℤ) (ha : a≠0) :
    ∃ n : ℤ, 2*(b+n*a).natAbs≤a.natAbs := by
  have pos : 0<a.natAbs := Int.natAbs_pos.mpr ha
  let r := b.bmod a.natAbs
  let q := b.bdiv a.natAbs
  have bound := (Int.bmod_eq_iff (a:=b) pos).mp (rfl : b.bmod a.natAbs=r)
  have he : r+(a.natAbs:ℤ)*q=b := by simpa [q,r,mul_comm] using Int.bmod_add_bdiv b a.natAbs
  by_cases h : 0≤a
  · have ee : (a.natAbs:ℤ)=a := by omega
    rw [ee] at he
    refine ⟨-q,?_⟩
    rw [show b+ -q*a=r by linear_combination -he]
    omega
  · have ee : (a.natAbs:ℤ)= -a := by omega
    rw [ee] at he
    refine ⟨q,?_⟩
    rw [show b+q*a=r by linear_combination -he]
    omega

theorem gamma_two_induction (P : ℤ→ℤ→ℤ→ℤ→Prop)
    (base : ∀ a b d, a*d=1 → P a b 0 d)
    (T : ∀ n a b c d, P (a+2*n*c) (b+n*d) c d → P a b c d)
    (U : ∀ n a b c d, P a b (c+n*a) (d+2*n*b) → P a b c d)
    {a b c d : ℤ} (det : a*d-2*b*c=1) : P a b c d := by
  suffices ∀ m : ℕ, ∀ a b c d : ℤ, a.natAbs=m → a*d-2*b*c=1 → P a b c d by exact this _ _ _ _ _ rfl det
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b c d hm det
    have ha : a≠0 := by
      intro h
      have he : 2*(b*c) = -1 := by rw [h] at det; linear_combination -det
      omega
    obtain ⟨n,hn⟩ := centered c a ha
    let r := c+n*a
    let e := d+2*n*b
    apply U n
    change P a b r e
    have det' : a*e-2*b*r=1 := by dsimp [e,r]; linear_combination det
    by_cases hr : r=0
    · subst_vars; rw [hr]; apply base; simpa [hr] using det'
    · obtain ⟨j,hj⟩ := centered a (2*r) (mul_ne_zero (by decide) hr)
      apply T j
      let u := a+2*j*r
      have hu : u.natAbs < m := by
        change 2*r.natAbs≤a.natAbs at hn
        rw [show a+j*(2*r)=u by dsimp [u]; ring,Int.natAbs_mul] at hj
        norm_num at hj
        omega
      apply ih _ hu _ _ _ _ rfl
      linear_combination det'

end TunnellEtaLevel
end

section
/- Translation and lower unipotent laws for the level-two eta product. -/
namespace TunnellEtaLevel
open Complex TunnellFricke Matrix MatrixGroups ModularGroup
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section

lemma trans_one (z : ℂ) : h (z+1)=I*h z := by
  rw [present,q_T,disk_rot,present z,mul_assoc]

lemma trans (n : ℤ) (z : ℂ) : h (z+(n:ℂ))=I^n*h z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simpa [zpow_add₀ I_ne_zero,add_assoc,mul_left_comm,mul_comm,mul_assoc] using
      (trans_one (z+k)).trans (congrArg (I*·) ih)
  | pred k ih =>
    let m : ℤ := -(k:ℤ)
    change h (z+(m:ℂ))=I^m*h z at ih
    change h (z+((m-1:ℤ):ℂ))=I^(m-1)*h z
    have he := trans_one (z+(m:ℂ)-1)
    rw [sub_add_cancel,ih] at he
    simp only [Int.cast_sub,Int.cast_one]
    rw [show z+((m:ℂ)-1)=z+(m:ℂ)-1 by ring]
    apply mul_left_cancel₀ I_ne_zero
    rw [←he,zpow_sub₀ I_ne_zero,zpow_one]
    field_simp

lemma lower (n : ℤ) (z : ℍ) :
    h ((z:ℂ)/(2*(n:ℂ)*z+1))=I^(-n)*(2*(n:ℂ)*z+1)^2*h z := by
  let w := W (z:ℂ) + ((-n:ℤ):ℂ)
  have hw : 0<w.im := by simpa [w] using W_mem z.im_pos
  have hw₀ := ne_zero (⟨w,hw⟩:ℍ)
  have hden : 2*(n:ℂ)*z+1≠0 := by
    have H := linear_ne_zero (cd:=![(2*(n:ℝ)),1]) z (by
      intro he; have hh := congrFun he 1; norm_num at hh)
    simpa using H
  have hW : W w=(z:ℂ)/(2*(n:ℂ)*z+1) := by
    rw [W,div_eq_div_iff (mul_ne_zero two_ne_zero hw₀) hden]
    dsimp [w,W]; push_cast; field_simp [z.ne_zero]; ring
  rw [←hW,h_fricke _ hw,show h w=I^(-n)*h (W z) from trans (-n) _,h_fricke _ z.im_pos]
  dsimp [w,W]; push_cast; field_simp [z.ne_zero]; ring

def mat (a b c d : ℤ) (hd : a*d-2*b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;2*c,d],by simp [Matrix.det_fin_two]; linear_combination hd⟩

def H (z : ℍ) := h (z:ℂ)

lemma slash_mat (a b c d : ℤ) (hd : a*d-2*b*c=1) (z : ℍ) :
    (H ∣[(2:ℤ)] (mat a b c d hd)) z =
      h (((a:ℂ)*z+b)/(2*(c:ℂ)*z+d))*(2*(c:ℂ)*z+d)^(-(2:ℤ)) := by
  rw [ModularForm.SL_slash_apply]
  unfold H
  rw [UpperHalfPlane.coe_specialLinearGroup_apply,ModularGroup.denom_apply]
  simp [mat]

lemma upper_slash (n : ℤ) : H ∣[(2:ℤ)] (mat 1 n 0 1 (by ring)) = I^n • H := by
  ext z : 1
  simp [slash_mat,trans,H]

lemma lower_slash (n : ℤ) : H ∣[(2:ℤ)] (mat 1 0 n 1 (by ring)) = I^(-n) • H := by
  ext z : 1
  rw [slash_mat]
  simp only [Int.cast_one,one_mul,Int.cast_zero,add_zero,lower,Pi.smul_apply,smul_eq_mul,H,
    _root_.zpow_neg,zpow_ofNat]
  have hden : 2*(n:ℂ)*z+1≠0 := by
    have HH := linear_ne_zero (cd:=![(2*(n:ℝ)),1]) z (by
      intro he; have hh := congrFun he 1; norm_num at hh)
    simpa using HH
  field_simp [hden]

lemma phase {u v : ℤ} (e : (u:ZMod 4)=(v:ZMod 4)) : I^u=I^v := by
  rw [I_zpow_eq_zpow_mod u,I_zpow_eq_zpow_mod v]
  exact congrArg (I^·) ((ZMod.intCast_eq_intCast_iff' u v 4).mp e)

set_option maxRecDepth 8000 in
lemma phase_upper (a b c d n : ℤ) (det : a*d-2*b*c=1) :
    I^((a+2*n*c)*(b+n*d-c))=I^n*I^(a*(b-c)) := by
  rw [←zpow_add₀ I_ne_zero]
  apply phase
  push_cast
  have t : ∀ a b c d n : ZMod 4, a*d-2*b*c=1 →
      (a+2*n*c)*(b+n*d-c)=n+a*(b-c) := by decide
  apply t a b c d n
  simpa using congrArg (fun x : ℤ => (x:ZMod 4)) det

set_option maxRecDepth 8000 in
lemma phase_lower (a b c d n : ℤ) (det : a*d-2*b*c=1) :
    I^(a*(b-(c+n*a)))=I^(-n)*I^(a*(b-c)) := by
  rw [←zpow_add₀ I_ne_zero]
  apply phase
  push_cast
  have t : ∀ a b c d n : ZMod 4, a*d-2*b*c=1 →
      a*(b-(c+n*a))= -n+a*(b-c) := by decide
  apply t a b c d n
  simpa using congrArg (fun x : ℤ => (x:ZMod 4)) det
end
end TunnellEtaLevel
end

section
/- The conductor-32 eta product transforms with trivial character on Γ₀(32). -/
namespace TunnellEtaLevel
open Complex TunnellFricke Matrix MatrixGroups ModularGroup CongruenceSubgroup TunnellEtaValue
open UpperHalfPlane hiding I
open scoped ModularForm
noncomputable section

lemma left_upper (a b c d n : ℤ) (hd : a*d-2*b*c=1) :
    mat 1 n 0 1 (by ring)*mat a b c d hd=
      mat (a+2*n*c) (b+n*d) c d (by linear_combination hd) := by
  apply Subtype.ext
  change !![(1:ℤ),n;0,1]*!![a,b;2*c,d]=!![a+2*n*c,b+n*d;2*c,d]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> ring

lemma left_lower (a b c d n : ℤ) (hd : a*d-2*b*c=1) :
    mat 1 0 n 1 (by ring)*mat a b c d hd=
      mat a b (c+n*a) (d+2*n*b) (by linear_combination hd) := by
  apply Subtype.ext
  change !![(1:ℤ),0;2*n,1]*!![a,b;2*c,d]=!![a,b;2*(c+n*a),d+2*n*b]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two] <;> ring

lemma cancel_phase (w : ℂ) (nw : w≠0) (f g : ℍ → ℂ) (e : w • f = w • g) : f=g := by
  ext z : 1
  exact mul_left_cancel₀ nw (congrFun e z)

lemma gamma_two (a b c d : ℤ) (hd : a*d-2*b*c=1) :
    H ∣[(2:ℤ)] (mat a b c d hd)= I^(a*(b-c)) • H := by
  let P (a b c d : ℤ) := ∀ hd : a*d-2*b*c=1,
    H ∣[(2:ℤ)] (mat a b c d hd)=I^(a*(b-c)) • H
  suffices P a b c d from this hd
  apply gamma_two_induction P _ _ _ hd
  · intro a b d e hd
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using upper_slash b
    · ext z : 1
      rw [slash_mat]
      simp [H,show -(z:ℂ)+(b:ℂ) = -(z+(-b:ℤ)) by push_cast; ring,trans]
      rw [show ((b:ℂ)+ -(z:ℂ)) / -1=(z:ℂ)+((-b:ℤ):ℂ) by push_cast; ring,trans,_root_.zpow_neg]
  · intro n a b c d ih hd
    have he := ih (by linear_combination hd)
    rw [←left_upper a b c d n hd,SlashAction.slash_mul,upper_slash,ModularForm.SL_smul_slash,phase_upper _ _ _ _ _ hd,mul_smul] at he
    exact cancel_phase _ (zpow_ne_zero _ I_ne_zero) _ _ he
  · intro n a b c d ih hd
    have he := ih (by linear_combination hd)
    rw [←left_lower a b c d n hd,SlashAction.slash_mul,lower_slash,ModularForm.SL_smul_slash,phase_lower _ _ _ _ _ hd,mul_smul] at he
    exact cancel_phase _ (zpow_ne_zero _ I_ne_zero) _ _ he

lemma physical (z : ℍ) : etaValue z = h (4*(z:ℂ)) := by
  simp [etaValue,h,show 2*(4*(z:ℂ))=8*z by ring]

theorem eta_level (g : SL(2,ℤ)) (hg : g∈Gamma0 32) (z : ℍ) :
    etaValue (g • z)=denom g z^2*etaValue z := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  let a := g 0 0
  let b := g 0 1
  let d := g 1 1
  have hdet : a*d-2*(4*b)*(4*c)=1 := by
    have e := g.property
    rw [Matrix.det_fin_two,hc] at e
    dsimp [a,b,d]; norm_num at e; linear_combination e
  let w : ℍ := ⟨4*(z:ℂ),by simpa [Complex.mul_im] using z.im_pos⟩
  have ee := congrFun (gamma_two a (4*b) (4*c) d hdet) w
  have ep : I^(a*(4*b-4*c))=1 := by
    rw [show a*(4*b-4*c)=4*(a*(b-c)) by ring,_root_.zpow_mul]
    simp [zpow_ofNat,I_pow_four]
  rw [slash_mat,ep,one_smul] at ee
  have hd : denom g z=2*((4*c:ℤ):ℂ)*(w:ℂ)+(d:ℂ) := by
    simp [ModularGroup.denom_apply,hc,w,d]; ring
  have he : 4*((g • z:ℍ):ℂ)=((a:ℂ)*(w:ℂ)+((4*b:ℤ):ℂ))/denom g z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [ModularGroup.denom_apply,a,b,w,mul_div_assoc',mul_add]; ring
  rw [physical,physical,he,hd]
  change h _ * _ = h (w:ℂ) at ee
  have hn := hd ▸ denom_ne_zero g z
  rw [_root_.zpow_neg,zpow_ofNat,←div_eq_mul_inv,div_eq_iff (pow_ne_zero _ hn)] at ee
  simpa [mul_comm,w] using ee
end
end TunnellEtaLevel
end

namespace BSDEtaLevel32
open WeierstrassCurve UpperHalfPlane ModularForm MatrixGroups CongruenceSubgroup

/-- A width-one witness for this eta product gives the same cusp form on
Γ₀(32). The earlier level transformation is @ysanatomic's merged #8470. -/
theorem promote {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (F : CuspForm Γ 2)
    (hf : ⇑F=TunnellEtaValue.etaValue) :
    ∃ G : CuspForm (Gamma0 32) 2, ⇑G=⇑F := by
  refine ⟨{ toFun := F, slash_action_eq' := ?_, holo' := F.holo', zero_at_cusps' := ?_ },rfl⟩
  · rintro _ ⟨g,hg,rfl⟩
    funext z
    change ((F:ℍ→ℂ) ∣[(2:ℤ)] g) z=F z
    rw [SL_slash_apply,hf,TunnellEtaLevel.eta_level g hg z,_root_.zpow_neg,zpow_ofNat]
    field_simp [denom_ne_zero g z]
  · intro c hc
    apply F.zero_at_cusps'
    apply (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mpr
    exact hc.mono (Subgroup.map_le_range _ _)

/-- The exact level-32 eta-product form with every registered Euler
coefficient of the congruent-number curve of parameter one. -/
theorem base_eta_level32 :
    ∃ G : CuspForm (Gamma0 32) 2, ⇑G=TunnellEtaValue.etaValue ∧
      ∀ n : ℕ, (qExpansion 1 G).coeff n =
        ((BSDTwistPointTrace.curve (1:ℚ)).LFunction n : ℂ) := by
  obtain ⟨Γ,hΓ,_,F,hf,hc⟩ := BSDTwistCuspFamily.base_eta_form
  letI : Γ.IsArithmetic := hΓ
  obtain ⟨G,hG⟩ := promote F hf
  refine ⟨G,hG.trans hf,fun n ↦ ?_⟩
  change (qExpansion 1 (G : ℍ → ℂ)).coeff n=_
  rw [hG]
  exact hc n

end BSDEtaLevel32
end

section

/-! Finite quadratic Fourier transform of the registered coefficients for the
odd-prime congruent-number twists. The underlying eta coefficients use
@ysanatomic's merged #1240 and #1485. The positive q-parameter translation
adapts the negative shift in their merged modularity proof #1189. -/

namespace BSDPrimeTwistFourier
open Complex hiding eta
open UpperHalfPlane hiding I
open Function Filter MatrixGroups ModularForm BSDTwistCuspFamily BSDTwistBaseCoefficients
open BSDTwistLFunction BSDTwistPointTrace
open scoped Real Topology

open Polynomial in
theorem base_support (n:ℕ) (hn : n%4≠1) : base n=0 := by
  rw [←base_coeff]
  cases n with
  | zero => simp [etaCoeff]
  | succ n =>
    have hn' : ¬4∣n := by omega
    let P : ℤ[X] := ∏ k∈Finset.Icc 1 (n+1), ((1-(X:ℤ[X])^k)^2*(1-X^(2*k))^2)
    have hp : expand ℤ 4 P = ∏ k∈Finset.Icc 1 (n+1), ((1-(X:ℤ[X])^(4*k))^2*(1-X^(8*k))^2) := by
      simp only [P,map_prod,map_mul,map_sub,map_pow,map_one,expand_X,←pow_mul,←Nat.mul_assoc]
    rw [etaCoeff,coeff_X_mul,←hp,coeff_expand (by decide : 0<4),if_neg hn']


end BSDPrimeTwistFourier
end

section

/-! The finite Fourier transform of the Jacobi symbol for odd squarefree
modulus. At a nonunit frequency a quadratic nonresidue at one common
prime factor fixes the additive character and reverses the Jacobi sign. -/

namespace BSDJacobiFourier
open Finset

variable (q : ℕ) [NeZero q]

private def value (k : ZMod q) : ℤ := jacobiSym k.val q

private theorem value_intCast (a:ℤ) : value q (a:ZMod q)=jacobiSym a q := by
  rw [value,ZMod.val_intCast,←jacobiSym.mod_left]

def character : MulChar (ZMod q) ℤ where
  toFun := value q
  map_one' := by simpa using value_intCast q 1
  map_mul' a b := by
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
    rw [←Int.cast_mul,value_intCast,value_intCast,value_intCast,jacobiSym.mul_left]
  map_nonunit' a ha := by
    apply jacobiSym.eq_zero_iff_not_coprime.mpr
    rw [Int.gcd_natCast_natCast]
    intro h
    exact ha (by simpa using (ZMod.isUnit_iff_coprime a.val q).mpr h)

theorem char_intCast (a : ℤ) : character q (a:ZMod q) = jacobiSym a q := value_intCast q a

theorem char_natCast (a : ℕ) : character q (a:ZMod q) = jacobiSym a q := by
  simpa using char_intCast q (a:ℤ)

theorem sign_unit (u:(ZMod q)ˣ) : character q u=1 ∨ character q u= -1 := by
  change jacobiSym (u:ZMod q).val q = 1 ∨ jacobiSym (u:ZMod q).val q = -1
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_natCast_natCast]
  exact ZMod.val_coe_unit_coprime u

/-- A unit fixing any nonunit frequency and reversing the Jacobi symbol. -/
theorem reversing_unit (hs:Squarefree q) (ho:Odd q) (k:ZMod q) (hk:¬IsUnit k) :
    ∃ u:(ZMod q)ˣ, (u:ZMod q)*k=k ∧ character q u= -1 := by
  classical
  have hnc : ¬k.val.Coprime q := by
    intro h
    exact hk (by simpa using (ZMod.isUnit_iff_coprime k.val q).mpr h)
  obtain ⟨p,hp,hpk,m,rfl⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  let : Fact p.Prime := ⟨hp⟩
  have hm : m ≠ 0 := fun hh ↦ (NeZero.ne (p*m)) (by simp [hh])
  let : NeZero m := ⟨hm⟩
  have hpm := Nat.coprime_of_squarefree_mul hs
  obtain ⟨r,hr⟩ := quadraticChar_exists_neg_one (F:=ZMod p)
    ((ZMod.ringChar_zmod_n p).trans_ne (ho.ne_two_of_dvd_nat (dvd_mul_right p m)))
  obtain ⟨t,htp,htm⟩ := Nat.chineseRemainder hpm r.val 1
  have htp' : (t:ZMod p)=r := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr htp
  have htm' : (t:ZMod m)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr htm
  have hjp : jacobiSym t p = -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym]
    simpa [legendreSym,htp'] using hr
  have hjm : jacobiSym t m=1 := by rw [←char_natCast,htm',map_one]
  have ht : character (p*m) (t:ZMod (p*m))= -1 := by
    rw [char_natCast,jacobiSym.mul_right' _ hp.ne_zero hm,hjp,hjm,mul_one]
  have hu : IsUnit (t:ZMod (p*m)) := by
    by_contra hn
    rw [MulChar.map_nonunit _ hn] at ht
    norm_num at ht
  refine ⟨hu.unit,?_,by rwa [hu.unit_spec]⟩
  rw [hu.unit_spec,← ZMod.natCast_zmod_val k,←Nat.cast_mul]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  apply Nat.modEq_and_modEq_iff_modEq_mul hpm |>.mp
  constructor
  · have h0 : k.val ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
    simpa using (Nat.ModEq.refl t).mul h0 |>.trans (by simpa using h0.symm)
  · simpa using htm.mul_right k.val

noncomputable abbrev tau := gaussSum ((character q).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar

/-- Fourier transform of the positive-exponent convention. -/
theorem frequency (hs:Squarefree q) (ho:Odd q) (k:ZMod q) :
    ∑ j:ZMod q,(character q j:ℂ)*ZMod.stdAddChar (j*k) = (character q k:ℂ)*tau q := by
  let χ := (character q).ringHomComp (Int.castRingHom ℂ)
  let ψ := ZMod.stdAddChar (N:=q)
  let S (k:ZMod q) := gaussSum χ (ψ.mulShift k)
  have hs' (k:ZMod q) : S k=∑ j:ZMod q,(character q j:ℂ)*ψ (j*k) := by
    simp [S,gaussSum,χ,AddChar.mulShift_apply,mul_comm]
  change _ = (character q k:ℂ)*gaussSum χ ψ
  rw [←hs']
  by_cases hk : IsUnit k
  · have he := gaussSum_mulShift χ ψ hk.unit
    rw [hk.unit_spec] at he
    change (character q k:ℂ)*S k = gaussSum χ ψ at he
    rcases sign_unit q hk.unit with hh|hh <;> rw [hk.unit_spec] at hh <;>
      simp [hh] at he ⊢ <;> first | exact he | linear_combination -he
  · obtain ⟨u,hu,hχ⟩ := reversing_unit q hs ho k hk
    have he := gaussSum_mulShift χ (ψ.mulShift k) u
    have eq : (ψ.mulShift k).mulShift u = ψ.mulShift k := by
      ext j
      simp only [AddChar.mulShift_apply]
      congr 1
      linear_combination j*hu
    rw [eq] at he
    change (character q u:ℂ)*S k=S k at he
    rw [hχ] at he
    rw [MulChar.map_nonunit _ hk]; push_cast at he ⊢; linear_combination -he/2

theorem tau_ne (hs:Squarefree q) (ho:Odd q) : tau q≠0 := by
  intro h
  let χ (k:ZMod q) : ℂ := character q k
  have hz : ZMod.dft χ=0 := by
    funext k
    have e := frequency q hs ho (-k)
    simpa [ZMod.dft_apply,χ,h,smul_eq_mul,mul_comm] using e
  have he := ZMod.dft.injective (hz.trans (map_zero _).symm)
  have he' := congrFun he 1
  simp [χ] at he'

end BSDJacobiFourier
end

section

/-! Central vanishing for the registered conductor-32 congruent-number
twists with negative root number. The base eta product and coefficients
use @ysanatomic's merged #1189, #1240, #1485 and #8470. -/

namespace BSDTwistRootNumber
open BSDJacobiFourier BSDTwistPointTrace BSDTwistBaseCoefficients TunnellFricke
open UpperHalfPlane hiding I
open Complex hiding eta
open MatrixGroups ModularForm Function Filter MeasureTheory Set
open scoped Topology

variable (q:ℕ) [NeZero q]

noncomputable def weighted (z:ℂ) : ℂ :=
  ∑ u:(ZMod q)ˣ, (character q (u:ZMod q):ℂ)*h (4*(z+((u:ZMod q).val:ℂ)/q))

private theorem positive_qpow (j:ZMod q) (z:ℍ) (m:ℕ) :
    Periodic.qParam 1 (((j.val:ℝ)/(q:ℝ))+ᵥz)^m =
      ZMod.stdAddChar (j*(m:ZMod q))*Periodic.qParam 1 (z:ℂ)^m := by
  have e := ZMod.stdAddChar_coe (N:=q) ((j.val:ℤ)*m)
  push_cast at e
  rw [ZMod.natCast_zmod_val] at e
  rw [e]
  simp only [Periodic.qParam,coe_vadd,ofReal_div,ofReal_natCast,ofReal_one,div_one,
    ←exp_nat_mul,←exp_add]
  congr 1; ring

/-- Jacobi-weighted positive translates give exactly the registered twist. -/
theorem translates (hs:Squarefree q) (ho:Odd q)
    (hreg:∀ n, (curve (q:ℚ)).LFunction n=jacobiSym q n*base n)
    {Γ Δ:Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Δ.IsArithmetic]
    (hΓ:Γ.strictWidthInfty=1) (hΔ:Δ.strictWidthInfty=1) (F:CuspForm Γ 2) (G:CuspForm Δ 2)
    (hF : (⇑F:ℍ→ℂ)=TunnellEtaValue.etaValue)
    (hf:∀ n,(qExpansion 1 F).coeff n=(base n:ℂ))
    (hg:∀ n,(qExpansion 1 G).coeff n=((curve (q:ℚ)).LFunction n:ℂ)) (z:ℍ) :
    tau q*G z=weighted q z := by
  classical
  have hper : (1:ℝ)∈Γ.strictPeriods := hΓ ▸ Γ.strictWidthInfty_mem_strictPeriods
  have hper' : (1:ℝ)∈Δ.strictPeriods := hΔ ▸ Δ.strictWidthInfty_mem_strictPeriods
  let term (j:ZMod q) := (character q j:ℂ)*F (((j.val:ℝ)/q)+ᵥz)
  have sum_units : (∑ u:(ZMod q)ˣ,term u)=∑ j:ZMod q,term j := by
    apply Fintype.sum_of_injective Units.val Units.val_injective _ _ _ (fun _ ↦ rfl)
    intro j hj
    have hnu : ¬IsUnit j := fun h ↦ hj ⟨h.unit,h.unit_spec⟩
    simp only [term,MulChar.map_nonunit _ hnu,Int.cast_zero,zero_mul]
  have e : weighted q z = ∑ j:ZMod q,term j := by
    rw [←sum_units]; apply Finset.sum_congr rfl
    intro u _
    dsimp only [term]
    rw [congrFun hF _,TunnellEtaLevel.physical,coe_vadd,ofReal_div,ofReal_natCast,add_comm]
    simp only [ofReal_natCast]
  rw [e]
  have a := (ModularForm.hasSum_qExpansion G zero_lt_one hper' z).mul_left (tau q)
  have b := hasSum_sum (s:=Finset.univ) (fun j (_:j∈(Finset.univ:Finset (ZMod q))) ↦
    (ModularForm.hasSum_qExpansion F zero_lt_one hper (((j.val:ℝ)/q)+ᵥz)).mul_left (character q j:ℂ))
  apply a.unique (b.congr_fun ?_)
  intro n
  simp only [hg,hf,positive_qpow,hreg,Int.cast_mul]
  rw [show (∑ j:ZMod q,(character q j:ℂ)*((base n:ℂ)*(ZMod.stdAddChar (j*(n:ZMod q))*Periodic.qParam 1 (z:ℂ)^n))) =
    (∑ j:ZMod q,(character q j:ℂ)*ZMod.stdAddChar (j*(n:ZMod q)))*((base n:ℂ)*Periodic.qParam 1 (z:ℂ)^n) by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intros; ring,frequency q hs ho]
  by_cases hn:n%4=1
  · rw [char_natCast,jacobiSym.quadratic_reciprocity_one_mod_four hn ho]; ring
  · rw [BSDPrimeTwistFourier.base_support n hn]; simp


end BSDTwistRootNumber
end

section

/-! Modular symbols at ±1/3 for the congruent-number eta form.
The two transformations of the differential use @ysanatomic's merged
even Tunnell proof #8470, specifically TunnellFricke.h_fricke and q_T. -/

namespace BSDThreePeriods
open Complex hiding eta
open Function ModularForm Set Filter Metric TunnellFricke
open UpperHalfPlane hiding I
open scoped Real Topology

private theorem hol_disk : DifferentiableOn ℂ disk (ball 0 1) := by
  let E (a : ℕ) (q : ℂ) : ℂ := ∏' n : ℕ, (1 - (q^a)^(n+1))
  have he (a : ℕ) (ha : 0<a) : DifferentiableOn ℂ (E a) (ball 0 1) := by
    apply differentiableOn_tprod_one_sub_pow.comp (by fun_prop)
    intro q hq
    simp only [Metric.mem_ball,dist_zero_right,norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  exact ((he 4 (by decide)).fun_pow 2).mul ((he 8 (by decide)).fun_pow 2)

/-- A primitive on the disk, normalized at zero, rotates by i. -/
theorem disk_primitive : ∃ D : ℂ → ℂ, D 0=0 ∧
    (∀ q∈ball 0 1, HasDerivAt D (disk q) q) ∧
    ∀ q∈ball 0 1, D (I*q) = I*D q := by
  obtain ⟨D,h0,hD⟩ := hol_disk.isExactOn_ball.with_val_at 0 0
  refine ⟨D,h0,hD,?_⟩
  have hrot {q : ℂ} (hq:q∈ball 0 1) : I*q∈ball 0 1 := by simpa [Metric.mem_ball,norm_mul] using hq
  have hd {q : ℂ} (hq:q∈ball 0 1) : HasDerivAt (fun z ↦ D (I*z)-I*D z) 0 q := by
    apply (((hD _ (hrot hq)).comp q ((hasDerivAt_id q).const_mul I)).sub ((hD q hq).const_mul I)).congr_deriv
    simp only [id_eq,mul_one,disk_rot]; ring
  intro q hq
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) 1).isPreconnected
    (fun z hz ↦ (hd hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ (hd hz).deriv)
    hq (show (0:ℂ)∈ball 0 1 by simp)
  simpa [h0,sub_eq_zero] using he

/-- The normalized primitive of the conductor-32 differential. Its
translation and Fricke identities hold everywhere in the upper half plane. -/
theorem primitive : ∃ (P : ℂ → ℂ) (C : ℂ),
    (∀ z, 0<z.im → HasDerivAt P (h z) z) ∧
    Tendsto P (comap Complex.im atTop) (𝓝 0) ∧
    (∀ z, 0<z.im → P (z+1)=I*P z) ∧
    (∀ z, 0<z.im → P (W z)=C-P z) := by
  obtain ⟨D,h0,hD,hr⟩ := disk_primitive
  let Q := Periodic.qParam 4
  let a : ℂ := 2*Real.pi*I/4
  have ha : a≠0 := by dsimp [a]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero) (by norm_num)
  have hQ (z:ℂ) : HasDerivAt Q (Q z * a) z := by
    have hd := ((hasDerivAt_id z).const_mul a).cexp
    have hh (x:ℂ) : Q x = cexp (a*x) := by dsimp [Q,Periodic.qParam,a]; congr 1; ring
    simpa only [show Q=(fun x => cexp (a*x)) from funext hh, id_eq, mul_one] using hd
  have hB (z:ℂ) (hz:0<z.im) : Q z∈ball 0 1 := by
    exact mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one (by norm_num : (0:ℝ)<4) hz)
  let P (z:ℂ) := D (Q z)/a
  have hP (z:ℂ) (hz:0<z.im) : HasDerivAt P (h z) z := by
    apply (((hD _ (hB z hz)).comp z (hQ z)).div_const a).congr_deriv
    rw [present]; change _ = Q z * disk (Q z); field_simp
  have hInf : Tendsto P (comap Complex.im atTop) (𝓝 0) := by
    have he := ((hD 0 (by simp)).continuousAt.tendsto.comp
      ((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<4)).mono_right nhdsWithin_le_nhds)).div_const a
    simpa only [P,Q,h0,zero_div,Function.comp_def] using he
  have hT (z:ℂ) (hz:0<z.im) : P (z+1)=I*P z := by
    simp only [P,Q,q_T,hr _ (hB z hz)]; ring
  have hW (z:ℂ) (hz:0<z.im) : HasDerivAt (fun t ↦ P (W t)+P t) 0 z := by
    have hz0 : z ≠ 0 := ne_zero (⟨z,hz⟩:ℍ)
    have hw : HasDerivAt W (1/(2*z^2)) z := by
      apply ((hasDerivAt_const z (-1:ℂ)).div ((hasDerivAt_id z).const_mul 2) (mul_ne_zero (by norm_num) hz0)).congr_deriv
      simp only [id_eq]; field_simp; ring
    apply (((hP _ (W_mem hz)).comp z hw).add (hP z hz)).congr_deriv
    rw [h_fricke _ hz]
    field_simp; ring
  obtain ⟨C,hC⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz ↦ (hW z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ (hW z hz).deriv)
  exact ⟨P,C,hP,hInf,hT,fun z hz ↦ eq_sub_of_add_eq (hC z hz)⟩


private noncomputable def move (s : ℝ) (z : ℂ) := W (W (W z-s)-2*s)+s

private lemma W_mul {z : ℂ} (hz : 0<z.im) : W z * (2*z) = -1 := by
  rw [W,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (ne_zero (⟨z,hz⟩:ℍ)))]

private lemma im_sub_real (z : ℂ) (s : ℝ) : (z-s).im=z.im := by simp

/-- The three Fricke involutions and three real translations carrying
infinity to 4s/3, with s equal to either sign. -/
private theorem move_eq (s : ℝ) (hs : s=1 ∨ s= -1) {z:ℂ} (hz:0<z.im) :
    move s z = 4*s/3-1/(18*z+12*s) := by
  let a := W z
  let b := W (a-s)
  let c := W (b-2*s)
  have hss : (s:ℂ)^2=1 := by rcases hs with rfl|rfl <;> norm_num
  have ha : a*(2*z) = -1 := W_mul hz
  have haz : 0<(a-s).im := by simpa [a] using W_mem hz
  have hb : b*(2*(a-s)) = -1 := W_mul haz
  have hbz : 0<(b-2*s).im := by simpa [b,Complex.mul_im] using W_mem haz
  have hc : c*(2*(b-2*s)) = -1 := W_mul hbz
  have hb' : b*(1+2*s*z) = z := by linear_combination b*ha-z*hb
  have hc' : c*(6*z+4*s) = 1+2*s*z := by
    linear_combination (2*c)*hb' - (1+2*s*z)*hc - (8*c*z)*hss
  have hn : 18*z+12*s ≠ 0 := by
    intro hn
    have hh := congrArg Complex.im hn
    simp [Complex.mul_im] at hh
    linarith
  change c+s=_
  have he : 4*(s:ℂ)/3-(c+s)=1/(18*z+12*s) := (eq_div_iff hn).mpr (by
    linear_combination -3*hc' + 4*hss)
  linear_combination -he

private theorem move_period (P:ℂ→ℂ) (C u:ℂ) (s:ℝ)
    (hu : u^2= -1) (ht : ∀ z:ℂ, 0<z.im → P (z+s)=u*P z)
    (hw : ∀ z:ℂ, 0<z.im → P (W z)=C-P z) {z:ℂ} (hz:0<z.im) :
    P (move s z)=(-1+2*u)*C+P z := by
  have hm (w:ℂ) (hz':0<w.im) : P (w-s)= -u*P w := by
    have ht' := ht (w-s) (by simpa using hz')
    rw [sub_add_cancel] at ht'
    linear_combination u*ht' + P (w-s)*hu
  let a := W z
  let b := W (a-s)
  have haz : 0<(a-s).im := by simpa [a] using W_mem hz
  have hbz : 0<(b-s).im := by simpa [b] using W_mem haz
  have hbz' : 0<(b-2*s).im := by simpa [b,Complex.mul_im] using W_mem haz
  have hmm : P (b-2*s) = -P b := by
    rw [show b-2*s=b-s-s by ring,hm _ hbz,hm _ (W_mem haz)]
    linear_combination P b * hu
  change P (W (b-2*s)+s) = _
  rw [ht _ (W_mem hbz'),hw _ hbz',hmm,show P b=C-P (a-s) from hw _ haz,hm _ (W_mem hz),show P a=C-P z from hw _ hz]
  linear_combination (C-P z)*hu


noncomputable def axis (x t : ℝ) : ℂ := (x:ℂ)+I*(t:ℂ)

@[simp] theorem im_axis (x t:ℝ) : (axis x t).im=t := by simp [axis]

private theorem infinity_axis {P : ℂ → ℂ} (hP : Tendsto P (comap Complex.im atTop) (𝓝 0))
    {α : Type*} {l : Filter α} {v : α→ℝ} (hv : Tendsto v l atTop) (x:ℝ) :
    Tendsto (fun t ↦ P (axis x (v t))) l (𝓝 0) := by
  exact hP.comp (tendsto_comap_iff.mpr <| by simpa only [Function.comp_def,im_axis] using hv)

private theorem inv_height (d : ℝ) (hd : 0<d) :
    Tendsto (fun t:ℝ ↦ 1/(d*t)) (𝓝[>] 0) atTop := by
  simpa only [one_div,mul_inv_rev,mul_comm] using
    (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).const_mul_atTop (inv_pos.mpr hd)

/-- The vertical limit at zero reads the Fricke constant C. -/
theorem zero_symbol {P:ℂ→ℂ} {C:ℂ} (hP : Tendsto P (comap Complex.im atTop) (𝓝 0))
    (hw : ∀ z:ℂ, 0<z.im → P (W z)=C-P z) :
    Tendsto (fun t ↦ P (axis 0 t)) (𝓝[>] 0) (𝓝 C) := by
  have hl := (infinity_axis hP (inv_height 2 (by norm_num)) 0).const_sub C
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  rw [← hw _ (by simpa using (show 0<1/(2*t) by positivity))]
  congr 1
  simp only [axis,W,Complex.ofReal_zero,zero_add,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [ht.ne']; ring_nf; rw [I_sq]

private theorem symbol {P:ℂ→ℂ} {C u:ℂ} {s:ℝ} (hs : s=1 ∨ s= -1)
    (hu : u^2= -1) (hP : Tendsto P (comap Complex.im atTop) (𝓝 0))
    (ht : ∀ z:ℂ, 0<z.im → P (z+s)=u*P z) (hw : ∀ z:ℂ, 0<z.im → P (W z)=C-P z) :
    Tendsto (fun t ↦ P (axis (4*s/3) t)) (𝓝[>] 0) (𝓝 ((-1+2*u)*C)) := by
  have hl := (infinity_axis hP (inv_height 18 (by norm_num)) (-2*s/3)).const_add ((-1+2*u)*C)
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht':0<t)
  let z := axis (-2*s/3) (1/(18*t))
  have hz : 0<z.im := by simp only [z,im_axis]; positivity
  rw [← move_period P C u s hu ht hw hz, move_eq s hs hz]
  congr 1
  simp only [z,axis,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  have hden : 18*((-(2:ℂ)*s/3)+I*(1/(18*(t:ℂ))))+12*s = I/(t:ℂ) := by ring
  rw [hden]
  field_simp; ring_nf; rw [I_sq]; ring

/-- Exact modular symbols for the two translates needed by the mod-three
quadratic twist. -/
theorem three_symbols {P:ℂ→ℂ} {C:ℂ} (hP : Tendsto P (comap Complex.im atTop) (𝓝 0))
    (ht : ∀ z:ℂ, 0<z.im → P (z+1)=I*P z) (hw : ∀ z:ℂ, 0<z.im → P (W z)=C-P z) :
    Tendsto (fun t ↦ P (axis (4/3) t)) (𝓝[>] 0) (𝓝 ((-1+2*I)*C)) ∧
    Tendsto (fun t ↦ P (axis (-4/3) t)) (𝓝[>] 0) (𝓝 ((-1-2*I)*C)) := by
  have hp := symbol (s:=1) (Or.inl rfl) I_sq hP (by simpa using ht) hw
  have hm (w:ℂ) (hw':0<w.im) : P (w+((-1:ℝ):ℂ))= -I*P w := by
    have ht' := ht (w-1) (by simpa using hw')
    rw [sub_add_cancel] at ht'
    simp only [Complex.ofReal_neg,Complex.ofReal_one,← sub_eq_add_neg]
    linear_combination I*ht' + P (w-1)*I_sq
  have hn := symbol (s:= -1) (Or.inr rfl) (show (-I)^2= -1 by rw [neg_sq,I_sq]) hP hm hw
  exact ⟨by simpa using hp,by simpa [sub_eq_add_neg] using hn⟩


open MeasureTheory

private theorem integral_from_limits {p f : ℝ → ℂ} {B:ℂ}
    (hd : ∀ t, 0<t → HasDerivAt p (f t) t)
    (h0 : Tendsto p (𝓝[>] 0) (𝓝 B)) (hI : Tendsto p atTop (𝓝 0))
    (hi : IntegrableOn f (Ioi 0)) : ∫ t in Ioi 0, f t = -B := by
  let v (t:ℝ) := if t=0 then B else p t
  have hv : v 0=B := by simp [v]
  have he : ∀ t:ℝ, 0<t → v t=p t := fun t ht ↦ if_neg ht.ne'
  have hc : ContinuousWithinAt v (Ici 0) 0 := by
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto v (𝓝[>] 0) (𝓝 (v 0))
    rw [hv]
    apply h0.congr'; filter_upwards [self_mem_nhdsWithin] with t (ht:0<t); exact (he t ht).symm
  have hd' (t:ℝ) (ht:t∈Ioi 0) : HasDerivAt v (f t) t :=
    (hd t ht).congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun w hw ↦ he w hw)
  simpa [hv] using integral_Ioi_of_hasDerivAt_of_tendsto hc hd' hi
    (hI.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ (he t ht).symm))

private theorem scaled_symbol {P:ℂ→ℂ} {x:ℝ} {B:ℂ}
    (h0 : Tendsto (fun t ↦ P (axis x t)) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun t ↦ P (axis x (4*t))) (𝓝[>] 0) (𝓝 B) := by
  apply h0.comp
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [id_eq,mul_zero] using (((continuousAt_id (x:=(0:ℝ))).const_mul 4).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  · filter_upwards [self_mem_nhdsWithin] with t (ht:0<t); change 0<4*t; positivity

private theorem scaled_hasDeriv {P:ℂ→ℂ} (hP : ∀ z:ℂ, 0<z.im → HasDerivAt P (h z) z)
    (x:ℝ) {t:ℝ} (ht:0<t) : HasDerivAt (fun y:ℝ ↦ P (axis x (4*y)))
      (4*I*h (axis x (4*t))) t := by
  have harg : HasDerivAt (fun w:ℂ ↦ (x:ℂ)+I*(4*w)) (I*4) (t:ℂ) := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id (t:ℂ)).const_mul 4).const_mul I).const_add (x:ℂ)
  have hz : 0<(axis x (4*t)).im := by simp; positivity
  have hd := hP _ hz
  simp only [axis,Complex.ofReal_mul,Complex.ofReal_ofNat] at hd
  have hh := (hd.comp (t:ℂ) harg).comp_ofReal
  simpa only [axis,Complex.ofReal_mul,Complex.ofReal_ofNat,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using hh

/-- The difference of the two translated period integrals is four i times
the untwisted integral. Integrability of both expressions suffices. -/
theorem period_integrals
    (hb : IntegrableOn (fun t:ℝ ↦ h (axis 0 (4*t))) (Ioi 0))
    (hg : IntegrableOn (fun t:ℝ ↦ h (axis (4/3) (4*t))-h (axis (-4/3) (4*t))) (Ioi 0)) :
    (∫ t in Ioi (0:ℝ), (h (axis (4/3) (4*t)) - h (axis (-4/3) (4*t)))) =
      4*I*(∫ t in Ioi (0:ℝ), h (axis 0 (4*t))) := by
  obtain ⟨P,C,hP,hInf,hT,hW⟩ := primitive
  obtain ⟨hp,hm⟩ := three_symbols hInf hT hW
  have hi (x:ℝ) : Tendsto (fun t:ℝ ↦ P (axis x (4*t))) atTop (𝓝 0) :=
    infinity_axis hInf (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<4)) x
  have hbc := integral_from_limits (fun t ht ↦ scaled_hasDeriv hP 0 ht)
    (scaled_symbol (zero_symbol hInf hW)) (hi 0) (hb.const_mul (4*I))
  have hd (t:ℝ) (ht:0<t) : HasDerivAt (fun y ↦ P (axis (4/3) (4*y))-P (axis (-4/3) (4*y)))
      (4*I*(h (axis (4/3) (4*t))-h (axis (-4/3) (4*t)))) t := by
    simpa only [mul_sub,Pi.sub_def] using (scaled_hasDeriv hP (4/3) ht).sub (scaled_hasDeriv hP (-4/3) ht)
  have hgc := integral_from_limits hd ((scaled_symbol hp).sub (scaled_symbol hm))
    (by simpa only [sub_zero] using (hi (4/3)).sub (hi (-4/3))) (hg.const_mul (4*I))
  rw [integral_const_mul] at hbc hgc
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ)≠0) I_ne_zero)
  rw [hgc]
  linear_combination -(4*I)*hbc

end BSDThreePeriods
end

section

/-! Positivity at the center of the weight-two eta product associated to
the congruent-number base curve y²=x³−x. -/

namespace BSDEtaCentral

open Complex hiding eta
open UpperHalfPlane hiding I
open MeasureTheory Set ModularForm
open scoped Real Topology

private lemma qparam_imaginary (h t : ℝ) :
    Function.Periodic.qParam h (I * t) = (Real.exp (-(2 * Real.pi * t / h)) : ℝ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp]
  congr 1
  push_cast
  rw [show 2 * (Real.pi : ℂ) * I * (I * (t : ℂ)) = 2 * Real.pi * (I*I) * t by ring,
    I_mul_I]
  ring

/-- On the imaginary axis the eta value is real. Nonvanishing will then
suffice for strict positivity of its square. -/
theorem eta_real (t : ℝ) : ∃ a : ℝ, eta (I * t) = (a : ℂ) := by
  let f (n : ℕ) : ℝ := 1 - Real.exp (-(2 * Real.pi * t / 1)) ^ (n+1)
  refine ⟨Real.exp (-(2 * Real.pi * t / 24)) * ∏' n, f n, ?_⟩
  rw [eta, qparam_imaginary, Complex.ofReal_mul]
  congr 1
  have hf : ∀ n, (1 - eta_q n (I * (t : ℂ))) = (f n : ℂ) := by
    intro n
    simp [eta_q, qparam_imaginary, f]
  simp_rw [hf]
  exact (Complex.isometry_ofReal.isClosedEmbedding.map_tprod (g := Complex.ofRealHom) f).symm

private lemma eta_sq_pos (t : ℝ) (ht : 0 < t) : ∃ a : ℝ, 0 < a ∧
    eta (I * t)^2 = (a : ℂ) := by
  obtain ⟨a, ha⟩ := eta_real t
  have hn : a ≠ 0 := by
    have h := eta_ne_zero (z := I * (t : ℂ)) (by simpa [upperHalfPlaneSet] using ht)
    simpa [ha] using h
  exact ⟨a^2, sq_pos_of_ne_zero hn, by rw [ha, Complex.ofReal_pow]⟩

/-- A cusp form whose real part is positive on the positive imaginary
axis has nonzero L-value at the central point in weight two. -/
theorem nonzero_of_pos_axis {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (F : CuspForm Γ 2) (hF : ∀ t : ℝ, 0 < t → 0 < (F (ofComplex (I * t))).re) :
    ModularForm.L (by decide : (0 : ℤ) < 2) F 1 ≠ 0 := by
  let f (t : ℝ) := F (ofComplex (I * t))
  have hi : IntegrableOn f (Ioi 0) := by
    have h := (CuspForm.isStrongFEPair (by decide : (0 : ℤ) < 2) F).hasMellin (1 : ℂ)
    simpa [MellinConvergent, ModularForm.weakFEPair, f] using h.1
  have hp : 0 < ∫ t in Ioi 0, (f t).re := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi.re).mpr
    · apply lt_of_lt_of_le (isOpen_Ioi.measure_pos volume (nonempty_Ioi : (Ioi (0:ℝ)).Nonempty))
      exact measure_mono (fun t ht ↦ ⟨(hF t ht).ne', ht⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hF t ht).le
  have hΛ : ModularForm.Λ (by decide : (0 : ℤ) < 2) F 1 ≠ 0 := by
    rw [CuspForm.Λ_eq_mellin, mellin]
    simp only [sub_self, cpow_zero, one_smul]
    intro h
    have h' := congrArg Complex.re h
    change (∫ t in Ioi 0, f t).re = 0 at h'
    have hm : ∫ t in Ioi 0, (f t).re = (∫ t in Ioi 0, f t).re := integral_re hi
    exact hp.ne' (hm.trans h')
  rw [ModularForm.L, Gammaℂ_one]
  exact mul_ne_zero hΛ (div_ne_zero (by norm_num) (one_div_ne_zero (by exact_mod_cast Real.pi_ne_zero)))

/-- Nonvanishing for the explicit eta product, without any assumed
special-value formula. -/
theorem eta_central_nonzero {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (F : CuspForm Γ 2) (hF : ∀ z : ℍ, F z = eta (4*(z:ℂ))^2 * eta (8*(z:ℂ))^2) :
    ModularForm.L (by decide : (0 : ℤ) < 2) F 1 ≠ 0 := by
  apply nonzero_of_pos_axis
  intro t ht
  obtain ⟨a, ha, he⟩ := eta_sq_pos (4*t) (by positivity)
  obtain ⟨b, hb, hf⟩ := eta_sq_pos (8*t) (by positivity)
  rw [hF, ofComplex_apply_of_im_pos (by simpa using ht)]
  push_cast at he hf
  rw [show 4*(I*(t:ℂ)) = I*(4*t) by ring, show 8*(I*(t:ℂ)) = I*(8*t) by ring, he, hf]
  exact_mod_cast mul_pos ha hb

end BSDEtaCentral
end

section

/-! Finite weighted sums of the rational cusp periods give central Mellin
values of the registered congruent-number twists. -/

namespace BSDPrimePeriodMellin
open Complex hiding eta
open UpperHalfPlane hiding I
open Filter Set MeasureTheory ModularForm MatrixGroups BSDThreePeriods
open TunnellFricke BSDPrimeTwistFourier BSDTwistBaseCoefficients BSDTwistPointTrace
open scoped Topology

private theorem integral_from_limits {p f : ℝ → ℂ} {B:ℂ}
    (hd : ∀ t, 0<t → HasDerivAt p (f t) t)
    (h0 : Tendsto p (𝓝[>] 0) (𝓝 B)) (hI : Tendsto p atTop (𝓝 0))
    (hi : IntegrableOn f (Ioi 0)) : ∫ t in Ioi 0, f t = -B := by
  let v (t:ℝ) := if t=0 then B else p t
  have hv : v 0=B := by simp [v]
  have he : ∀ t:ℝ, 0<t → v t=p t := fun t ht ↦ if_neg ht.ne'
  have hc : ContinuousWithinAt v (Ici 0) 0 := by
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto v (𝓝[>] 0) (𝓝 (v 0))
    rw [hv]
    apply h0.congr'; filter_upwards [self_mem_nhdsWithin] with t (ht:0<t); exact (he t ht).symm
  have hd' (t:ℝ) (ht:t∈Ioi 0) : HasDerivAt v (f t) t :=
    (hd t ht).congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun w hw ↦ he w hw)
  simpa [hv] using integral_Ioi_of_hasDerivAt_of_tendsto hc hd' hi
    (hI.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ (he t ht).symm))

private theorem scaled_symbol {P:ℂ→ℂ} {x:ℝ} {B:ℂ}
    (h0 : Tendsto (fun t ↦ P (axis x t)) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun t ↦ P (axis x (4*t))) (𝓝[>] 0) (𝓝 B) := by
  apply h0.comp
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · simpa only [id_eq,mul_zero] using (((continuousAt_id (x:=(0:ℝ))).const_mul 4).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  · filter_upwards [self_mem_nhdsWithin] with t (ht:0<t); change 0<4*t; positivity

private theorem scaled_hasDeriv {P:ℂ→ℂ} (hP : ∀ z:ℂ, 0<z.im → HasDerivAt P (h z) z)
    (x:ℝ) {t:ℝ} (ht:0<t) : HasDerivAt (fun y:ℝ ↦ P (axis x (4*y)))
      (4*I*h (axis x (4*t))) t := by
  have harg : HasDerivAt (fun w:ℂ ↦ (x:ℂ)+I*(4*w)) (I*4) (t:ℂ) := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id (t:ℂ)).const_mul 4).const_mul I).const_add (x:ℂ)
  have hz : 0<(axis x (4*t)).im := by simp; positivity
  have hd := hP _ hz
  simp only [axis,Complex.ofReal_mul,Complex.ofReal_ofNat] at hd
  have hh := (hd.comp (t:ℂ) harg).comp_ofReal
  simpa only [axis,Complex.ofReal_mul,Complex.ofReal_ofNat,Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using hh



private theorem cusp_integrable {Γ:Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (F:CuspForm Γ 2) : IntegrableOn (fun t:ℝ ↦ F (ofComplex (I*t))) (Ioi 0) := by
  simpa [MellinConvergent,ModularForm.weakFEPair] using
    ((CuspForm.isStrongFEPair (by decide : (0:ℤ)<2) F).hasMellin (1:ℂ)).1

/-- Integrating a finite family of vertical derivatives extracts the
corresponding finite sum of modular symbols at the center. -/
theorem weighted_center {ι:Type*} [Fintype ι] (w:ι→ℂ) (x:ι→ℝ) (P:ℂ→ℂ) (B A:ℂ)
    (hd:∀ z:ℂ,0<z.im → HasDerivAt P (h z) z)
    (hInf:Tendsto P (comap Complex.im atTop) (𝓝 0))
    (h0:Tendsto (fun t ↦ ∑ j, w j*P (axis (x j) t)) (𝓝[>] 0) (𝓝 B))
    {Γ:Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (G:CuspForm Γ 2)
    (hg:∀ t:ℝ,0<t → A*G (ofComplex (I*t))=∑ j,w j*h (axis (x j) (4*t))) :
    4*I*A*ModularForm.Λ (by decide : (0:ℤ)<2) G 1 = -B := by
  let f (t:ℝ) := ∑ j,w j*P (axis (x j) (4*t))
  have hf (t:ℝ) (ht:0<t) : HasDerivAt f (4*I*A*G (ofComplex (I*t))) t := by
    have hh := HasDerivAt.sum (u:=Finset.univ)
      (fun j (_:j∈(Finset.univ:Finset ι)) ↦ (scaled_hasDeriv hd (x j) ht).const_mul (w j))
    have he : f = ∑ j, fun y:ℝ ↦ w j*P (axis (x j) (4*y)) := by funext t; simp [f]
    rw [he]; apply hh.congr_deriv
    rw [mul_assoc (4*I),hg t ht,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  have htop : Tendsto f atTop (𝓝 0) := by
    have hx (j:ι) : Tendsto (fun t:ℝ ↦ P (axis (x j) (4*t))) atTop (𝓝 0) := by
      apply hInf.comp
      apply tendsto_comap_iff.mpr
      simpa only [Function.comp_def,im_axis,id_eq] using (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<4))
    simpa only [mul_zero,Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun j _ ↦ (hx j).const_mul (w j)))
  have hpos : Tendsto (fun t:ℝ ↦ 4*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [id_eq,mul_zero] using (((continuousAt_id (x:=(0:ℝ))).const_mul 4).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
    · filter_upwards [self_mem_nhdsWithin] with t (ht:0<t); change 0<4*t; positivity
  have he := integral_from_limits hf (h0.comp hpos) htop ((cusp_integrable G).const_mul (4*I*A))
  rw [integral_const_mul] at he
  simpa [CuspForm.Λ_eq_mellin,mellin] using he

/-- The Fricke constant of any normalized eta primitive is nonzero. -/
theorem period_ne {P:ℂ→ℂ} {C:ℂ} (hd:∀ z:ℂ,0<z.im → HasDerivAt P (h z) z)
    (hInf:Tendsto P (comap Complex.im atTop) (𝓝 0))
    (hW:∀ z:ℂ,0<z.im → P (W z)=C-P z) : C≠0 := by
  obtain ⟨Γ,hΓ,_,F,hF,_⟩ := BSDTwistCuspFamily.base_eta_form
  let : Γ.IsArithmetic := hΓ
  have hc := (BSDEtaCentral.eta_central_nonzero F (fun z ↦ congrFun hF z))
  have hΛ : ModularForm.Λ (by decide : (0:ℤ)<2) F 1 ≠ 0 := by
    intro hh; exact hc (by rw [ModularForm.L,hh,zero_mul])
  have hx (t:ℝ) (ht:0<t) : (1:ℂ)*F (ofComplex (I*t)) =
      ∑ _j:Unit, (1:ℂ)*h (axis 0 (4*t)) := by
    simp only [one_mul,Fintype.sum_unique]
    have he := (congrFun hF (ofComplex (I*t))).trans (TunnellEtaLevel.physical _)
    rw [he,ofComplex_apply_of_im_pos (z:=I*t) (by simpa using ht)]
    congr 1; simp [axis]; ring
  have he := weighted_center (ι:=Unit) (fun _ ↦ 1) (fun _ ↦ 0) P C 1 hd hInf
    (by simpa using zero_symbol hInf hW) F hx
  intro hC; rw [hC,neg_zero] at he
  exact mul_ne_zero (by simp [I_ne_zero]) hΛ he


end BSDPrimePeriodMellin
end

section


/-! Gaussian modular symbols for all cusps of the conductor-32 eta form
with odd denominator. The integral Γ₀(2) generator induction and the eta
transformation laws are due to @ysanatomic, merged even Tunnell #8470.
The Gaussian residue calculation and its application to the rational cusps
of prime twists use the normalized primitive of BSDThreePeriods. -/

namespace BSDOddSymbols
open Complex UpperHalfPlane MatrixGroups TunnellEtaLevel BSDThreePeriods TunnellFricke
open Filter Set
open scoped Topology

private def rot {R:Type*} [Neg R] (j:ZMod 4) (xy:R×R) : R×R :=
  match j.val with
  | 0 => xy
  | 1 => (-xy.2,xy.1)
  | 2 => (-xy.1,-xy.2)
  | _ => (xy.2,-xy.1)

private def val (m:ℤ×ℤ) : ℂ := m.1 + Complex.I*m.2

private def mod4 (m:ℤ×ℤ) : ZMod 4 × ZMod 4 := (m.1,m.2)

private abbrev residue (j:ZMod 4) (v:ZMod 4 × ZMod 4) : Prop :=
  let e := rot j (1,0)
  v.1+v.2=e.1+e.2 ∧ v.1-v.2=e.1-e.2

private lemma mod4_rot (j:ZMod 4) (m:ℤ×ℤ) : mod4 (rot j m)=rot j (mod4 m) := by
  have hlt := j.val_lt
  generalize he : j.val=k at hlt
  interval_cases k <;> simp [rot,he,mod4]

private lemma val_rot (n:ℤ) (m:ℤ×ℤ) : val (rot (n:ZMod 4) m)=Complex.I^n*val m := by
  rw [Complex.I_zpow_eq_zpow_mod,show n%4=((n:ZMod 4).val:ℤ) from (ZMod.val_intCast (n:=4) n).symm,zpow_natCast]
  generalize (n:ZMod 4)=j
  have hlt := j.val_lt
  generalize he : j.val=k at hlt
  interval_cases k <;> norm_num [rot,he,val,Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq,Complex.I_pow_three]

private lemma residue_upper (b d n : ZMod 4) (hd : d^2=1) (m:ZMod 4 × ZMod 4)
    (h : residue ((b+n*d)*d) m) : residue (b*d) (rot (-n) m) := by
  revert b d n m
  decide

private def aroundOne {R:Type*} [Ring R] (n:ZMod 4) (m:R×R) : R×R :=
  (1,0) + rot n (m-(1,0))

private lemma residue_lower (b d n : ZMod 4) (hd : d^2=1) (m:ZMod 4 × ZMod 4)
    (h : residue (b*(d+2*n*b)) m) : residue (b*d) (aroundOne n m) := by
  revert b d n m
  decide


private def laws (P:ℂ→ℂ) (C:ℂ) : Prop :=
  (∀ z:ℂ,0<z.im → P (z+1)=Complex.I*P z) ∧
  (∀ z:ℂ,0<z.im → P (W z)=C-P z)

private theorem translate {P : ℂ→ℂ} {C:ℂ} (h:laws P C) (n:ℤ) {z:ℂ} (hz : 0<z.im) :
    P (z+(n:ℂ))=Complex.I^n*P z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    simpa [zpow_add₀ I_ne_zero,add_assoc,mul_left_comm,mul_comm,mul_assoc] using
      (h.1 (z+k) (by simpa using hz)).trans (congrArg (Complex.I*·) ih)
  | pred k ih =>
    let m : ℤ := -(k:ℤ)
    change P (z+(m:ℂ))=Complex.I^m*P z at ih
    change P (z+((m-1:ℤ):ℂ))=Complex.I^(m-1)*P z
    have he := h.1 (z+(m:ℂ)-1) (by simpa using hz)
    rw [sub_add_cancel,ih] at he
    simp only [Int.cast_sub,Int.cast_one]
    rw [show z+((m:ℂ)-1)=z+(m:ℂ)-1 by ring]
    apply mul_left_cancel₀ I_ne_zero
    rw [←he,zpow_sub₀ I_ne_zero,zpow_one]; field_simp

private lemma mat_value (a b c d:ℤ) (hd:a*d-2*b*c=1) (z:ℍ) :
    ((mat a b c d hd • z:ℍ):ℂ) = ((a:ℂ)*z+b)/(2*(c:ℂ)*z+d) := by
  rw [coe_specialLinearGroup_apply]
  simp [mat]

private theorem lower_value {P : ℂ→ℂ} {C:ℂ} (h:laws P C) (n:ℤ) (z:ℍ) :
    P ((mat 1 0 n 1 (by ring) • z : ℍ):ℂ) = C + Complex.I^(-n)*(P z-C) := by
  rw [mat_value]
  simp only [Int.cast_one,Int.cast_zero,one_mul,add_zero]
  let w := W (z:ℂ)+((-n:ℤ):ℂ)
  have hw : 0<w.im := by simpa [w] using W_mem z.im_pos
  have hw₀ := ne_zero (⟨w,hw⟩:ℍ)
  have hd : 2*(n:ℂ)*z+1 ≠ 0 := by
    have he := linear_ne_zero (cd:=![(2*(n:ℝ)),1]) z (by
      intro he; have hh := congrFun he 1; norm_num at hh)
    simpa using he
  have he : W w=(z:ℂ)/(2*(n:ℂ)*z+1) := by
    rw [W,div_eq_div_iff (mul_ne_zero two_ne_zero hw₀) hd]
    dsimp [w,W]; push_cast; field_simp [z.ne_zero]; ring
  rw [←he,h.2 _ hw,show P w = Complex.I^(-n)*P (W z) from translate h _ (W_mem z.im_pos),h.2 _ z.im_pos]
  ring

private lemma val_around (n:ℤ) (m:ℤ×ℤ) :
    val (aroundOne (n:ZMod 4) m)=1+Complex.I^n*(val m-1) := by
  have he := val_rot n (m-(1,0))
  simp [aroundOne,val,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at he ⊢
  linear_combination he

private lemma mod4_around (n:ZMod 4) (m:ℤ×ℤ) :
    mod4 (aroundOne n m)=aroundOne n (mod4 m) := by
  have hlt := n.val_lt
  generalize he : n.val=k at hlt
  interval_cases k <;> simp [mod4,aroundOne,rot,he]

private lemma d_odd (a b c d:ℤ) (hd:a*d-2*b*c=1) : (d:ZMod 4)^2=1 := by
  have e : ∀ a b c d : ZMod 4, a*d-2*b*c=1 → d^2=1 := by decide
  apply e a b c
  simpa using (congrArg (fun t:ℤ ↦ (t:ZMod 4)) hd)

private def certificate (a b c d:ℤ) : Prop :=
  ∀ hd:a*d-2*b*c=1, ∃ (m:ℤ×ℤ) (e:ℂ), residue ((b:ZMod 4)*d) (mod4 m) ∧
    ∀ P C, laws P C → ∀ z:ℍ, P ((mat a b c d hd • z:ℍ):ℂ)=val m*C+e*(P z-C)

private theorem matrix_certificate (a b c d:ℤ) (hd:a*d-2*b*c=1) : certificate a b c d := by
  apply gamma_two_induction certificate _ _ _ hd
  · intro a b d h hdet
    let n := b*d
    refine ⟨rot (n:ZMod 4) (1,0),Complex.I^n,?_,?_⟩
    · rw [mod4_rot]; simp [residue,n,mod4]
    · intro P C hp z
      rw [mat_value,val_rot]
      have he : ((a:ℂ)*z+b)/(2*((0:ℤ):ℂ)*z+d)=(z:ℂ)+(n:ℂ) := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [n] <;> ring
      rw [he,translate hp _ z.im_pos]
      simp [val]; ring
  · intro n a b c d ih hdet
    obtain ⟨m,e,hm,he⟩ := ih (by linear_combination hdet)
    refine ⟨rot ((-n:ℤ):ZMod 4) m,Complex.I^(-n)*e,?_,?_⟩
    · rw [mod4_rot,Int.cast_neg]
      apply residue_upper b d n (d_odd _ _ _ _ hdet) _; simpa using hm
    · intro P C hp z
      have hx := he P C hp z
      rw [← left_upper a b c d n hdet,mul_smul,mat_value] at hx
      simp only [Int.cast_zero,Int.cast_one,one_mul,mul_zero,zero_mul,zero_add,div_one] at hx
      rw [translate hp _ (mat a b c d hdet • z).im_pos] at hx
      rw [val_rot,_root_.zpow_neg]
      field_simp [zpow_ne_zero n I_ne_zero]
      linear_combination hx
  · intro n a b c d ih hdet
    obtain ⟨m,e,hm,he⟩ := ih (by linear_combination hdet)
    refine ⟨aroundOne (n:ZMod 4) m,Complex.I^n*e,?_,?_⟩
    · rw [mod4_around]
      apply residue_lower b d n (d_odd _ _ _ _ hdet) _; simpa using hm
    · intro P C hp z
      have hx := he P C hp z
      rw [← left_lower a b c d n hdet,mul_smul,lower_value hp,_root_.zpow_neg] at hx
      field_simp [zpow_ne_zero n I_ne_zero] at hx
      rw [val_around]
      linear_combination hx


private theorem matrix_boundary (a b c d:ℤ) (hd:a*d-2*b*c=1) (hd0 : d≠0)
    {P : ℂ→ℂ} {C:ℂ} (hp:laws P C)
    (hi:Tendsto P (comap Complex.im atTop) (𝓝 0)) {m:ℤ×ℤ} {e:ℂ}
    (hm:∀ z:ℍ, P ((mat a b c d hd • z:ℍ):ℂ)=val m*C+e*(P z-C)) :
    Tendsto (fun t ↦ P (axis ((b:ℝ)/d) t)) (𝓝[>] 0) (𝓝 (val m*C)) := by
  have hdR : (d:ℝ)≠0 := by exact_mod_cast hd0
  have hdC : (d:ℂ)≠0 := by exact_mod_cast hd0
  let y (t:ℝ) := 1/(2*(d:ℝ)^2*t)
  let w (t:ℝ) := axis ((c:ℝ)/d) (y t)
  have htop : Tendsto y (𝓝[>] 0) atTop := by
    simpa only [y,one_div,mul_inv_rev,mul_comm] using
      (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).const_mul_atTop (show 0<(2*(d:ℝ)^2)⁻¹ by positivity)
  have hlim : Tendsto (fun t ↦ P (w t)) (𝓝[>] 0) (𝓝 0) := by
    apply hi.comp
    apply tendsto_comap_iff.mpr
    simpa only [w,Function.comp_def,im_axis] using htop
  have hl := ((hlim.const_sub C).sub_const C).const_mul e |>.const_add (val m*C)
  rw [sub_zero,sub_self,mul_zero,add_zero] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  have hpos : 0<(w t).im := by simp only [w,im_axis,y]; positivity
  let u : ℍ := ⟨W (w t),W_mem hpos⟩
  have hu : P (u:ℂ)=C-P (w t) := hp.2 _ hpos
  rw [←hu,←hm u]
  congr 1
  rw [mat_value]
  have hden : 2*(c:ℂ)*u+d ≠ 0 := by
    have he := linear_ne_zero (cd:=![(2*(c:ℝ)),(d:ℝ)]) u (by
      intro he; have hh := congrFun he 1; simp at hh; exact hd0 hh)
    simpa using he
  apply (div_eq_iff hden).mpr
  have hw : w t≠0 := ne_zero (⟨w t,hpos⟩:ℍ)
  have hW : (u:ℂ)*(2*w t) = -1 := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hw)
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ)≠0) hw)
  have h1 : ((a:ℂ)*u+b)*(2*w t)= -(a:ℂ)+b*(2*w t) := by linear_combination (a:ℂ)*hW
  have h2 : (2*(c:ℂ)*u+d)*(2*w t)= -(2*(c:ℂ))+d*(2*w t) := by linear_combination (2*(c:ℂ))*hW
  rw [h1,mul_assoc,h2]
  simp only [w,axis,y,ofReal_div,ofReal_intCast,ofReal_mul,ofReal_pow,ofReal_ofNat,ofReal_one]
  have hd' : (a:ℂ)*d-2*b*c=1 := by exact_mod_cast hd
  have ht' : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  field_simp [hdC,ht']; ring_nf; rw [Complex.I_sq]
  linear_combination -(d:ℂ)*(t:ℂ)*hd'


open BSDTwistPointTrace MatrixGroups ModularForm
open scoped Classical
noncomputable section

/-- The two integral elementary row operations give a finite recurrence
in Gaussian integers for the limiting cusp values. -/
def rules (M:ℤ→ℤ→ℤ→ℤ→ℂ) : Prop :=
  (∀ a b d:ℤ, a*d=1 → M a b 0 d=Complex.I^(b*d)) ∧
  ∀ a b c d:ℤ, a*d-2*b*c=1 → ∀ j:ℤ,
    M (a+2*j*c) (b+j*d) c d=Complex.I^j*M a b c d ∧
    M a b (c+j*a) (d+2*j*b)=1+Complex.I^(-j)*(M a b c d-1)

/-- The normalized table is determined on every determinant-one matrix. -/
theorem table_unique {M N:ℤ→ℤ→ℤ→ℤ→ℂ} (hM:rules M) (hN:rules N)
    {a b c d:ℤ} (hd:a*d-2*b*c=1) : M a b c d=N a b c d := by
  apply gamma_two_induction (fun a b c d ↦ a*d-2*b*c=1 → M a b c d=N a b c d) _ _ _ hd hd
  · intro a b d h _
    rw [hM.1 _ _ _ h,hN.1 _ _ _ h]
  · intro j a b c d ih hdet
    have eq := ih (by linear_combination hdet)
    rw [(hM.2 _ _ _ _ hdet j).1,(hN.2 _ _ _ _ hdet j).1] at eq
    exact mul_left_cancel₀ (zpow_ne_zero j Complex.I_ne_zero) eq
  · intro j a b c d ih hdet
    have eq := ih (by linear_combination hdet)
    rw [(hM.2 _ _ _ _ hdet j).2,(hN.2 _ _ _ _ hdet j).2] at eq
    have he := mul_left_cancel₀ (zpow_ne_zero (-j) Complex.I_ne_zero) (add_left_cancel eq)
    linear_combination he

private theorem intercept {P:ℂ→ℂ} {C u v e f:ℂ} (hc:C≠0)
    (h0:Tendsto (fun t ↦ P (axis 0 t)) (𝓝[>] 0) (𝓝 C))
    (eq:∀ z:ℍ, u*C+e*(P z-C)=v*C+f*(P z-C)) : u=v := by
  have hp := ((h0.sub_const C).const_mul e).const_add (u*C)
  have hq := ((h0.sub_const C).const_mul f).const_add (v*C)
  have same : (fun t ↦ u*C+e*(P (axis 0 t)-C)) =ᶠ[𝓝[>] 0] (fun t ↦ v*C+f*(P (axis 0 t)-C)) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
    exact eq ⟨axis 0 t,by simpa using ht⟩
  exact mul_right_cancel₀ hc (by simpa using tendsto_nhds_unique (hp.congr' same) hq)

/-- One table of normalized modular symbols works for every odd denominator. -/
theorem integral_period_table {P:ℂ→ℂ} {C:ℂ} (hc:C≠0) (hl:laws P C)
    (hi:Tendsto P (comap Complex.im atTop) (𝓝 0)) :
    ∃ M:ℤ→ℤ→ℤ→ℤ→ℂ, rules M ∧
      (∀ a b c d:ℤ, ∃ x y:ℤ, M a b c d = (x:ℂ)+Complex.I*y) ∧
      ∀ a b c d:ℤ, a*d-2*b*c=1 → d≠0 →
        Tendsto (fun t ↦ P (axis ((b:ℝ)/d) t)) (𝓝[>] 0) (𝓝 (M a b c d*C)) := by
  classical
  let M (a b c d:ℤ) := if hd:a*d-2*b*c=1 then val (matrix_certificate _ _ _ _ hd hd).choose else 0
  have rep (a b c d:ℤ) (hd:a*d-2*b*c=1) :
      ∃ e:ℂ, ∀ z:ℍ, P ((mat a b c d hd • z:ℍ):ℂ)=M a b c d*C+e*(P z-C) := by
    let mm := matrix_certificate _ _ _ _ hd hd
    obtain ⟨e,_,hh⟩ := mm.choose_spec
    exact ⟨e,by simpa only [M,dif_pos hd] using hh P C hl⟩
  have h0 := zero_symbol hi hl.2
  refine ⟨M,⟨?_,?_⟩,?_,?_⟩
  · intro a b d h
    have hd : a*d-2*b*0=1 := by simpa using h
    obtain ⟨e,he⟩ := rep a b 0 d hd
    apply intercept (e:=e) (f:=Complex.I^(b*d)) hc h0
    intro z
    rw [←he,mat_value]
    have hx : ((a:ℂ)*z+b)/(2*((0:ℤ):ℂ)*z+d)=(z:ℂ)+((b*d:ℤ):ℂ) := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> ring
    rw [hx,translate hl _ z.im_pos]; ring
  · intro a b c d hd j
    obtain ⟨e,he⟩ := rep a b c d hd
    constructor
    · obtain ⟨f,hf⟩ := rep (a+2*j*c) (b+j*d) c d (by linear_combination hd)
      apply intercept (e:=f) (f:=Complex.I^j*e) hc h0
      intro z
      rw [←hf,←left_upper _ _ _ _ _ hd,mul_smul,mat_value]
      simp only [Int.cast_zero,Int.cast_one,one_mul,mul_zero,zero_mul,zero_add,div_one]
      rw [translate hl _ (mat a b c d hd • z).im_pos,he]; ring
    · obtain ⟨f,hf⟩ := rep a b (c+j*a) (d+2*j*b) (by linear_combination hd)
      apply intercept (e:=f) (f:=Complex.I^(-j)*e) hc h0
      intro z
      rw [←hf,←left_lower _ _ _ _ _ hd,mul_smul,lower_value hl,he]; ring
  · intro a b c d
    by_cases hdet : a*d-2*b*c=1
    · let z := (matrix_certificate a b c d hdet hdet).choose
      exact ⟨z.1,z.2,by simp only [M,dif_pos hdet,val,z]⟩
    · exact ⟨0,0,by simp [M,hdet]⟩
  · intro a b c d hd hd0
    let mm := matrix_certificate _ _ _ _ hd hd
    obtain ⟨e,_,hh⟩ := mm.choose_spec
    simpa only [M,dif_pos hd] using matrix_boundary _ _ _ _ hd hd0 hl hi (hh P C hl)

theorem period_table {P:ℂ→ℂ} {C:ℂ} (hc:C≠0) (hl:laws P C)
    (hi:Tendsto P (comap Complex.im atTop) (𝓝 0)) :
    ∃ M:ℤ→ℤ→ℤ→ℤ→ℂ, rules M ∧ ∀ a b c d:ℤ, a*d-2*b*c=1 → d≠0 →
      Tendsto (fun t ↦ P (axis ((b:ℝ)/d) t)) (𝓝[>] 0) (𝓝 (M a b c d*C)) := by
  obtain ⟨M,hM,_,hm⟩ := integral_period_table hc hl hi
  exact ⟨M,hM,hm⟩

end
end BSDOddSymbols

namespace BSDOddSymbols
open Complex UpperHalfPlane Filter Set MatrixGroups ModularForm
open TunnellFricke BSDThreePeriods BSDTwistPointTrace BSDTwistBaseCoefficients BSDJacobiFourier
open scoped Topology
noncomputable section

/-- For each reduced cusp 4a/q, Bézout's identity gives the matrix used
in the two integer recurrences. -/
def entry (M:ℤ→ℤ→ℤ→ℤ→ℂ) (q a:ℕ) : ℂ :=
  M (Nat.gcdA q (8*a)) (4*(a:ℤ)) (-(Nat.gcdB q (8*a))) q

def total (M:ℤ→ℤ→ℤ→ℤ→ℂ) (q:ℕ) [NeZero q] : ℂ :=
  ∑ u:(ZMod q)ˣ, (jacobiSym ((u:ZMod q).val:ℤ) q:ℂ)*entry M q (u:ZMod q).val

theorem at_cusp (q:ℕ) [NeZero q] (ho:Odd q) (u:(ZMod q)ˣ)
    {P:ℂ→ℂ} {C:ℂ} {M:ℤ→ℤ→ℤ→ℤ→ℂ}
    (hm:∀ a b c d:ℤ,a*d-2*b*c=1 → d≠0 →
      Tendsto (fun t ↦ P (axis ((b:ℝ)/d) t)) (𝓝[>] 0) (𝓝 (M a b c d*C))) :
    Tendsto (fun t ↦ P (axis (4*(u:ZMod q).val/q) t)) (𝓝[>] 0)
      (𝓝 (entry M q (u:ZMod q).val*C)) := by
  let a := (u:ZMod q).val
  have hu : Nat.Coprime a q := (ZMod.isUnit_iff_coprime _ _).mp (by simpa [a] using u.isUnit)
  have h2 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat
  have hc : Nat.Coprime q (8*a) := (show Nat.Coprime 8 q by simpa using h2.pow_left 3).symm.mul_right hu.symm
  have hdet : Nat.gcdA q (8*a)*(q:ℤ)-2*(4*(a:ℤ))*(-Nat.gcdB q (8*a))=1 := by
    have hh := Nat.gcd_eq_gcd_ab q (8*a)
    rw [hc.gcd_eq_one] at hh
    push_cast at hh
    linear_combination -hh
  simpa [entry,a] using hm _ _ _ _ hdet (Int.natCast_ne_zero.mpr (NeZero.ne q))

/-- Any odd squarefree registered twist has central value zero exactly when
its finite Jacobi-weighted Gaussian modular-symbol sum is zero. -/
theorem all_centers :
    ∃ M:ℤ→ℤ→ℤ→ℤ→ℂ, rules M ∧ ∀ q:ℕ, ∀ hs:Squarefree q, Odd q →
      letI : NeZero q := ⟨hs.ne_zero⟩
      ∀ {Γ:Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic], Γ.strictWidthInfty=1 →
        ∀ G:CuspForm Γ 2, (∀ n,(qExpansion 1 G).coeff n=((curve (q:ℚ)).LFunction n:ℂ)) →
        (∀ n,(curve (q:ℚ)).LFunction n=jacobiSym q n*base n) →
        (ModularForm.L (by decide : (0:ℤ)<2) G 1=0 ↔ total M q=0) := by
  obtain ⟨P,C,hd,hInf,hT,hW⟩ := BSDThreePeriods.primitive
  have hC := BSDPrimePeriodMellin.period_ne hd hInf hW
  obtain ⟨M,hM,hm⟩ := period_table hC ⟨hT,hW⟩ hInf
  refine ⟨M,hM,?_⟩
  intro q hs ho
  letI : NeZero q := ⟨hs.ne_zero⟩
  intro Γ hΓ hw G hg hreg
  obtain ⟨Δ,hΔ,hw',F,hF,hf⟩ := BSDTwistCuspFamily.base_eta_form
  letI : Δ.IsArithmetic := hΔ
  let weight (u:(ZMod q)ˣ) : ℂ := (character q (u:ZMod q):ℂ)
  let shift (u:(ZMod q)ˣ) : ℝ := 4*((u:ZMod q).val:ℝ)/q
  have hweight (u:(ZMod q)ˣ) : weight u=(jacobiSym ((u:ZMod q).val:ℤ) q:ℂ) := by
    change (character q (u:ZMod q):ℂ)=_
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun t:ℤ ↦ (t:ℂ)) (char_natCast q (u:ZMod q).val)
  have hlim := tendsto_finsetSum Finset.univ (fun u (_:u∈(Finset.univ:Finset (ZMod q)ˣ)) ↦
    (at_cusp q ho u hm).const_mul (weight u))
  have htop : Tendsto (fun t ↦ ∑ u:(ZMod q)ˣ, weight u*P (axis (shift u) t)) (𝓝[>] 0) (𝓝 (total M q*C)) := by
    simpa only [total,Finset.sum_mul,mul_assoc,shift,hweight] using hlim
  have hg' (t:ℝ) (ht:0<t) : tau q*G (ofComplex (Complex.I*t))=
      ∑ u:(ZMod q)ˣ,weight u*h (axis (shift u) (4*t)) := by
    rw [BSDTwistRootNumber.translates q hs ho hreg hw' hw F G hF hf hg,BSDTwistRootNumber.weighted]
    apply Finset.sum_congr rfl; intro u _
    congr 2
    simp only [shift,axis,ofReal_div,ofReal_mul,ofReal_ofNat,ofReal_natCast,
      ofComplex_apply_of_im_pos (z:=Complex.I*t) (by simpa using ht)]
    ring
  have hc := BSDPrimePeriodMellin.weighted_center weight shift P _ (tau q) hd hInf htop G hg'
  have hA : 4*Complex.I*tau q≠0 := mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (tau_ne q hs ho)
  have hl : ModularForm.Λ (by decide : (0:ℤ)<2) G 1=0 ↔ total M q=0 := by
    constructor
    · intro hz; rw [hz,mul_zero,zero_eq_neg] at hc
      exact (mul_eq_zero.mp hc).resolve_right hC
    · intro hz; rw [hz,zero_mul,neg_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left hA
  rw [ModularForm.L,Gammaℂ_one,mul_eq_zero]
  have hn : (2:ℂ)/(1/(Real.pi:ℂ))≠0 := div_ne_zero (by norm_num) (one_div_ne_zero (by exact_mod_cast Real.pi_ne_zero))
  simpa [hn] using hl

end
end BSDOddSymbols
end

section

/-! The primitive quadratic Gauss sum on any odd squarefree modulus is a
Gaussian unit times the positive square root of the modulus. Fourier
inversion gives its square without choosing a sign or assuming primality. -/

namespace BSDOddQuadraticPeriod

open BSDJacobiFourier Complex

variable (q:ℕ) [NeZero q]

theorem tau_square (hs:Squarefree q) (ho:Odd q) :
    tau q ^ 2 = (q:ℂ)*(character q (-1):ℂ) := by
  let χ : ZMod q → ℂ := fun t ↦ (character q t:ℂ)
  let ε : ℂ := χ (-1)
  have hneg (k:ZMod q) : χ (-k)=ε*χ k := by
    change ((character q (-k):ℤ):ℂ) = _
    rw [← neg_one_mul k,map_mul,Int.cast_mul]
  have hsg : ε*ε=1 := by
    change ((character q (-1):ℤ):ℂ)*((character q (-1):ℤ):ℂ)=1
    rw [←Int.cast_mul,←map_mul]; simp
  have trans : ZMod.dft χ = (ε*tau q) • χ := by
    funext k
    have hh := frequency q hs ho (-k)
    change _ = (ε*tau q)*χ k
    rw [ZMod.dft_apply]
    simp only [smul_eq_mul]
    calc
      _ = χ (-k)*tau q := by simpa [χ,mul_comm,mul_left_comm,mul_assoc] using hh
      _ = _ := by rw [hneg]; ring
  have hh := congrFun (ZMod.dft_dft χ) 1
  rw [trans,map_smul,trans] at hh
  change (ε*tau q)*((ε*tau q)*χ 1)=(q:ℂ)*χ (-1) at hh
  have h1 : χ 1 = 1 := by simp [χ]
  rw [h1,mul_one] at hh
  change _ = (q:ℂ)*ε
  rw [←hh]
  linear_combination -(tau q)^2*hsg

theorem gaussian_phase (hs:Squarefree q) (ho:Odd q) :
    tau q=(Real.sqrt q:ℂ) ∨ tau q= -(Real.sqrt q:ℂ) ∨
    tau q=Complex.I*(Real.sqrt q:ℂ) ∨ tau q= -(Complex.I*(Real.sqrt q:ℂ)) := by
  have h := tau_square q hs ho
  have hr : (Real.sqrt q:ℂ)^2=(q:ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q : 0≤(q:ℝ))
  obtain hsg | hsg := sign_unit q (-1)
  · have he : character q (-1)=1 := by simpa using hsg
    rw [he] at h
    have ht : (tau q)^2=(Real.sqrt q:ℂ)^2 := by simpa [hr] using h
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ ht with H | H
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
  · have he : character q (-1)= -1 := by simpa using hsg
    rw [he] at h
    have ht : (tau q)^2=(Complex.I*(Real.sqrt q:ℂ))^2 := by
      rw [mul_pow,Complex.I_sq,hr]
      simpa using h
    exact Or.inr (Or.inr (eq_or_eq_neg_of_sq_eq_sq _ _ ht))

end BSDOddQuadraticPeriod
end

section

/-! A weight-two cusp form with integral Fourier coefficients has a real
central value. On the positive imaginary axis its Fourier parameter and all
terms of its convergent expansion are real. -/

namespace BSDRealMellin
open Complex UpperHalfPlane MeasureTheory Set ModularForm MatrixGroups
open scoped Topology

private theorem real_parameter (t : ℝ) :
    Function.Periodic.qParam 1 (Complex.I*t) = (Real.exp (-(2*Real.pi*t)):ℝ) := by
  rw [Function.Periodic.qParam,Complex.ofReal_exp]
  congr 1
  push_cast
  rw [show 2*(Real.pi:ℂ)*Complex.I*(Complex.I*(t:ℂ))=
    2*Real.pi*(Complex.I*Complex.I)*t by ring,Complex.I_mul_I]
  ring

theorem central_real {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (hw : Γ.strictWidthInfty=1) (G : CuspForm Γ 2)
    (a : ℕ→ℤ) (ha : ∀ n, (qExpansion 1 G).coeff n=(a n:ℂ)) :
    (ModularForm.L (by decide : (0:ℤ)<2) G 1).im=0 := by
  let f (t:ℝ) := G (ofComplex (Complex.I*t))
  have hp : (1:ℝ)∈Γ.strictPeriods := hw ▸ Γ.strictWidthInfty_mem_strictPeriods
  have haxis (t:ℝ) (ht:0<t) : (f t).im=0 := by
    have e := (ModularForm.hasSum_qExpansion G zero_lt_one hp (ofComplex (Complex.I*t))).tsum_eq
    let x := Real.exp (-(2*Real.pi*t))
    have he : (↑(∑' n, (a n:ℝ)*x^n):ℂ)=f t := by
      rw [Complex.ofReal_tsum]
      refine Eq.trans (tsum_congr ?_) e
      intro n
      rw [ha,ofComplex_apply_of_im_pos (z:=Complex.I*t) (by simpa using ht),real_parameter]
      simp [x]
    rw [←he]; simp
  have hi : IntegrableOn f (Ioi 0) := by
    simpa [MellinConvergent, ModularForm.weakFEPair, f] using
      ((CuspForm.isStrongFEPair (by decide : (0:ℤ)<2) G).hasMellin (1:ℂ)).1
  have hl : (ModularForm.Λ (by decide : (0:ℤ)<2) G 1).im=0 := by
    rw [CuspForm.Λ_eq_mellin,mellin]
    simp only [sub_self,cpow_zero,one_smul]
    change (∫ t in Ioi 0, f t).im=0
    calc
      _ = ∫ t in Ioi 0, (f t).im := (integral_im hi).symm
      _ = ∫ _t:ℝ in Ioi 0, (0:ℝ) := setIntegral_congr_fun measurableSet_Ioi haxis
      _ = 0 := by simp
  rw [ModularForm.L,Gammaℂ_one,div_div_eq_mul_div,div_one,Complex.mul_im]
  simp [hl]

end BSDRealMellin
end

section

/-! For every odd squarefree twist the central value, multiplied by the square
root of the twist, lies in the integer lattice generated by the base central
value. The base value is the actual eta integral. -/

namespace BSDOddPeriodValue
open Complex UpperHalfPlane Filter Set MatrixGroups ModularForm MeasureTheory
open TunnellFricke BSDThreePeriods BSDTwistPointTrace BSDTwistBaseCoefficients
open BSDJacobiFourier BSDOddSymbols
open scoped Topology
noncomputable section

def baseValue : ℂ := (2*Real.pi:ℂ) * ∫ t in Ioi (0:ℝ), h (4*(Complex.I*t))

theorem base_value {Δ:Subgroup (GL (Fin 2) ℝ)} [Δ.IsArithmetic] (F:CuspForm Δ 2)
    (hF:⇑F=TunnellEtaValue.etaValue) :
    ModularForm.L (by decide : (0:ℤ)<2) F 1=baseValue := by
  have he : (∫ t in Ioi (0:ℝ), F (ofComplex (Complex.I*t))) =
      ∫ t in Ioi (0:ℝ), h (4*(Complex.I*t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have e := (congrFun hF (ofComplex (Complex.I*t))).trans (TunnellEtaLevel.physical _)
    simpa only [ofComplex_apply_of_im_pos (z:=Complex.I*t) (by simpa using ht)] using e
  rw [ModularForm.L,Gammaℂ_one,CuspForm.Λ_eq_mellin,mellin]
  simp only [sub_self,cpow_zero,one_smul,baseValue]
  rw [he,div_div_eq_mul_div,div_one,mul_comm]

theorem base_real_nonzero : baseValue.im=0 ∧ baseValue≠0 := by
  obtain ⟨Δ,hΔ,hw,F,hF,hf⟩ := BSDTwistCuspFamily.base_eta_form
  let : Δ.IsArithmetic := hΔ
  rw [←base_value F hF]
  exact ⟨BSDRealMellin.central_real hw F base hf, BSDEtaCentral.eta_central_nonzero F (congrFun hF)⟩

theorem total_integral {M:ℤ→ℤ→ℤ→ℤ→ℂ}
    (hM:∀ a b c d:ℤ, ∃ x y:ℤ,M a b c d=(x:ℂ)+Complex.I*y)
    (q:ℕ) [NeZero q] : ∃ x y:ℤ,total M q=(x:ℂ)+Complex.I*y := by
  classical
  have ht (u:(ZMod q)ˣ) : ∃ x y:ℤ,entry M q (u:ZMod q).val=(x:ℂ)+Complex.I*y :=
    hM _ _ _ _
  choose x y hxy using ht
  let χ (u:(ZMod q)ˣ) := jacobiSym ((u:ZMod q).val:ℤ) q
  refine ⟨∑ u,χ u*x u,∑ u,χ u*y u,?_⟩
  unfold total
  push_cast
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [hxy u]
  dsimp [χ]
  ring

theorem gaussian_value (q:ℕ) (hs:Squarefree q) (ho:Odd q) [NeZero q]
    {Γ:Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw:Γ.strictWidthInfty=1)
    (G:CuspForm Γ 2) (hg:∀ n,(qExpansion 1 G).coeff n=((curve (q:ℚ)).LFunction n:ℂ))
    (hreg:∀ n,(curve (q:ℚ)).LFunction n=jacobiSym q n*base n) :
    ∃ x y:ℤ,tau q*ModularForm.L (by decide : (0:ℤ)<2) G 1=((x:ℂ)+Complex.I*y)*baseValue := by
  obtain ⟨P,C,hd,hInf,hT,hW⟩ := BSDThreePeriods.primitive
  have hC := BSDPrimePeriodMellin.period_ne hd hInf hW
  obtain ⟨M,_,hZ,hm⟩ := integral_period_table hC ⟨hT,hW⟩ hInf
  obtain ⟨Δ,hΔ,hw',F,hF,hf⟩ := BSDTwistCuspFamily.base_eta_form
  letI : Δ.IsArithmetic := hΔ
  let weight (u:(ZMod q)ˣ) : ℂ := (character q (u:ZMod q):ℂ)
  let shift (u:(ZMod q)ˣ) : ℝ := 4*((u:ZMod q).val:ℝ)/q
  have hweight (u:(ZMod q)ˣ) : weight u=(jacobiSym ((u:ZMod q).val:ℤ) q:ℂ) := by
    change (character q (u:ZMod q):ℂ)=_
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun t:ℤ ↦ (t:ℂ)) (char_natCast q (u:ZMod q).val)
  have hlim := tendsto_finsetSum Finset.univ (fun u (_:u∈(Finset.univ:Finset (ZMod q)ˣ)) ↦
    (at_cusp q ho u hm).const_mul (weight u))
  have htop : Tendsto (fun t ↦ ∑ u:(ZMod q)ˣ, weight u*P (axis (shift u) t)) (𝓝[>] 0) (𝓝 (total M q*C)) := by
    simpa only [total,Finset.sum_mul,mul_assoc,shift,hweight] using hlim
  have hg' (t:ℝ) (ht:0<t) : tau q*G (ofComplex (Complex.I*t))=
      ∑ u:(ZMod q)ˣ,weight u*h (axis (shift u) (4*t)) := by
    rw [BSDTwistRootNumber.translates q hs ho hreg hw' hw F G hF hf hg,BSDTwistRootNumber.weighted]
    apply Finset.sum_congr rfl; intro u _
    congr 2
    simp only [shift,axis,ofReal_div,ofReal_mul,ofReal_ofNat,ofReal_natCast,
      ofComplex_apply_of_im_pos (z:=Complex.I*t) (by simpa using ht)]
    ring
  have hc := BSDPrimePeriodMellin.weighted_center weight shift P _ (tau q) hd hInf htop G hg'
  have hx (t:ℝ) (ht:0<t) : (1:ℂ)*F (ofComplex (Complex.I*t)) =
      ∑ _j:Unit, (1:ℂ)*h (axis 0 (4*t)) := by
    simp only [one_mul,Fintype.sum_unique]
    have he := (congrFun hF (ofComplex (Complex.I*t))).trans (TunnellEtaLevel.physical _)
    rw [he,ofComplex_apply_of_im_pos (z:=Complex.I*t) (by simpa using ht)]
    congr 1; simp [axis]; ring
  have hb := BSDPrimePeriodMellin.weighted_center (ι:=Unit) (fun _ ↦ 1) (fun _ ↦ 0) P C 1 hd hInf
    (by simpa using zero_symbol hInf hW) F hx
  have key : tau q*ModularForm.Λ (by decide : (0:ℤ)<2) G 1=
      total M q*ModularForm.Λ (by decide : (0:ℤ)<2) F 1 := by
    apply mul_left_cancel₀ (show (4*Complex.I:ℂ)≠0 by norm_num)
    linear_combination hc - total M q*hb
  obtain ⟨x,y,hxy⟩ := total_integral hZ q
  refine ⟨x,y,?_⟩
  rw [←hxy,←base_value F hF,ModularForm.L,ModularForm.L]
  linear_combination (2/Gammaℂ 1)*key

theorem normalize {L a : ℂ} {r:ℝ} (hL:L.im=0) (hB:baseValue.im=0)
    (hphase : a=(r:ℂ) ∨ a= -(r:ℂ) ∨ a=Complex.I*r ∨ a= -(Complex.I*r))
    {x y:ℤ} (h : a*L=((x:ℂ)+Complex.I*y)*baseValue) :
    ∃ z:ℤ,(r:ℂ)*L=(z:ℂ)*baseValue := by
  have real_part := congrArg Complex.re h
  have imag_part := congrArg Complex.im h
  rcases hphase with rfl | rfl | rfl | rfl
  · refine ⟨x,Complex.ext ?_ ?_⟩ <;>
      simpa [Complex.mul_re,Complex.mul_im,hL,hB] using real_part
  · refine ⟨-x,Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re,Complex.mul_im,hL,hB] at real_part ⊢
      linarith
    · simp [Complex.mul_im,hL,hB]
  · refine ⟨y,Complex.ext ?_ ?_⟩
    · simpa [Complex.mul_re,Complex.mul_im,hL,hB] using imag_part
    · simp [Complex.mul_im,hL,hB]
  · refine ⟨-y,Complex.ext ?_ ?_⟩
    · simp [Complex.mul_re,Complex.mul_im,hL,hB] at imag_part ⊢
      linarith
    · simp [Complex.mul_im,hL,hB]

theorem integer_cusp_value (n:ℕ) (hs:Squarefree n) (ho:Odd n)
    {Γ:Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (hw:Γ.strictWidthInfty=1)
    (G:CuspForm Γ 2) (hg:∀ j,(qExpansion 1 G).coeff j=((curve (n:ℚ)).LFunction j:ℂ))
    (hreg:∀ j,(curve (n:ℚ)).LFunction j=jacobiSym n j*base j) :
    ∃ z:ℤ,(Real.sqrt n:ℂ)*ModularForm.L (by decide : (0:ℤ)<2) G 1=(z:ℂ)*baseValue := by
  let : NeZero n := ⟨hs.ne_zero⟩
  obtain ⟨x,y,hxy⟩ := gaussian_value n hs ho hw G hg hreg
  exact normalize (BSDRealMellin.central_real hw G _ hg) base_real_nonzero.1
    (BSDOddQuadraticPeriod.gaussian_phase n hs ho) hxy

end
end BSDOddPeriodValue
end

section

/-! The identification of the base eta integral with one quarter of the
real elliptic period is due to @ysanatomic, merged even Tunnell #1923.
These are the original real-period, Fermat-quartic and theta identities.
The new application to every odd squarefree twist is at the end. -/

namespace TunnellFricke
noncomputable def baseConstant : ℂ := BSDOddPeriodValue.baseValue
end TunnellFricke

section

/- # The real-period integral for the congruent-number family -/

namespace TunnellPeriodCoates

open MeasureTheory Set Filter
open scoped Topology

noncomputable def realPeriod (n : ℝ) : ℝ :=
  ∫ x in Ioi n, (Real.sqrt (x^3-n^2*x))⁻¹

end TunnellPeriodCoates

end

section

/- Identification of the Fermat-quartic differential with the real period of y²=x³−x. -/

namespace TunnellPeriodCoates

open MeasureTheory Set

theorem realPeriod_fermat :
    realPeriod 1 = ∫ u in Ioo (0:ℝ) 1, (1-u^2)^(-(3/4):ℝ) := by
  let f (u : ℝ) := (1-u^2)^(-(1/2):ℝ)
  let D (u : ℝ) := u*(1-u^2)^(-(3/2):ℝ)
  have pos {u : ℝ} (hu : u∈Ioo 0 1) : 0<1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1] : 0<1+u)]
  have hd {u : ℝ} (hu : u∈Ioo 0 1) : HasDerivAt f (D u) u := by
    have h := (((hasDerivAt_id u).pow 2).const_sub 1).rpow_const (p:=-(1/2:ℝ)) (Or.inl (pos hu).ne')
    change HasDerivAt f (-(2*u^1*1)* -(1/2)*(1-u^2)^(-(1/2:ℝ)-1)) u at h
    rw [show -(1/2:ℝ)-1= -(3/2) by norm_num,show -(2*u^1*1)* -(1/2)=u by ring] at h
    exact h
  have hi : StrictMonoOn f (Ioo 0 1) := by
    intro u hu v hv huv
    exact (Real.rpow_lt_rpow_iff_of_neg (pos hu) (pos hv) (by norm_num : -(1/2:ℝ)<0)).mpr (by nlinarith [mul_pos (sub_pos.mpr huv) (add_pos hu.1 hv.1)])
  have him : f '' (Ioo 0 1) = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg (pos hu) (by nlinarith [sq_pos_of_pos hu.1]) (by norm_num)
    · intro hx
      change 1<x at hx
      let v := x ^ (-2:ℝ)
      have hv : 0<v := Real.rpow_pos_of_pos (by linarith) _
      have hv1 : v<1 := Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)
      have he := Real.sq_sqrt (sub_pos.mpr hv1).le
      refine ⟨Real.sqrt (1-v),⟨Real.sqrt_pos.mpr (sub_pos.mpr hv1),by nlinarith [Real.sqrt_nonneg (1-v)]⟩,?_⟩
      dsimp only [f]
      rw [he,sub_sub_cancel]
      dsimp only [v]
      rw [← Real.rpow_mul (by linarith : 0≤x)]
      norm_num
  let g (x : ℝ) := (Real.sqrt (x^3-x))⁻¹
  have e := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun x hx => (hd hx).hasDerivWithinAt) hi.injOn g
  change (∫ x in Ioi 1, (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹) = _
  simp only [one_pow,one_mul]
  change (∫ x in Ioi 1, g x) = _
  rw [← him,e]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  let v := 1-u^2
  have hv : 0<v := pos hu
  have hpow (k : ℕ) : (f u)^k = v^(-(1/2:ℝ)*k) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hv.le]
  have hmul : f u ^2*v=1 := by
    rw [hpow,show -(1/2:ℝ)*(2:ℕ) = -1 by norm_num,Real.rpow_neg_one,inv_mul_cancel₀ hv.ne']
  have hcube : f u ^3 - f u = (f u)^3*u^2 := by
    dsimp [v] at hmul
    linear_combination (f u)*hmul
  have hc : Real.sqrt ((f u)^3) = v^(-(3/4):ℝ) := by
    rw [hpow,Real.sqrt_eq_rpow,← Real.rpow_mul hv.le]
    norm_num
  have hD : 0≤D u := mul_nonneg hu.1.le (Real.rpow_nonneg hv.le _)
  change |D u| * (Real.sqrt ((f u)^3-f u))⁻¹ = _
  rw [abs_of_nonneg hD,hcube,Real.sqrt_mul (by have : 0<f u := Real.rpow_pos_of_pos hv _; positivity),hc,Real.sqrt_sq hu.1.le]
  change u * v^(-(3/2):ℝ) * (v^(-(3/4):ℝ)*u)⁻¹ = v^(-(3/4):ℝ)
  have hp : 0 < v^(-(3/4):ℝ) := Real.rpow_pos_of_pos hv _
  have he : v^(-(3/2):ℝ) = v^(-(3/4):ℝ)*v^(-(3/4):ℝ) := by
    rw [← Real.rpow_add hv]
    norm_num
  rw [he]
  field_simp [hu.1.ne',hp.ne']

open Filter
open scoped Topology

theorem realPeriod_of_fermat_parameter {f X : ℝ → ℝ}
    (hf : ∀ t, 0<t → 0<f t) (hX : ∀ t, 0<t → X t∈Ioo 0 1)
    (hd : ∀ t, 0<t → HasDerivAt X (-8*Real.pi*f t*(1-X t^2)^(3/4:ℝ)) t)
    (hzero : Tendsto X (𝓝[>] 0) (𝓝 1)) (htop : Tendsto X atTop (𝓝 0)) :
    (2*Real.pi)*(∫ t in Ioi (0:ℝ), f t) = realPeriod 1/4 := by
  let d t := -8*Real.pi*f t*(1-X t^2)^(3/4:ℝ)
  have hpos {t : ℝ} (ht : 0<t) : 0<1-X t^2 := by
    have h := hX t ht
    nlinarith [mul_pos (sub_pos.mpr h.2) (by linarith [h.1] : 0<1+X t)]
  have hneg {t : ℝ} (ht : 0<t) : d t < 0 := by
    dsimp [d]
    have := hf t ht
    have := hpos ht
    have HH : 0<8*Real.pi*f t*(1-X t^2)^(3/4:ℝ) := by positivity
    linarith
  have hc : ContinuousOn X (Ioi 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have ha := strictAntiOn_of_deriv_neg (convex_Ioi (0:ℝ)) hc (fun t ht =>
    (hd t (interior_subset ht)).deriv ▸ hneg (interior_subset ht))
  have him : X '' Ioi 0 = Ioo 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨t,ht,rfl⟩
      exact hX t ht
    apply isPreconnected_Ioi.intermediate_value_Ioo _ _ hc htop hzero
    · exact Filter.le_principal_iff.mpr (Ioi_mem_atTop 0)
    · exact inf_le_right
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (hd t ht).hasDerivWithinAt) ha.injOn (fun u : ℝ => (1-u^2)^(-(3/4):ℝ))
  rw [him,← realPeriod_fermat] at he
  have ei : realPeriod 1 = (8*Real.pi)*(∫ t in Ioi (0:ℝ), f t) := by
    rw [he,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change |d t| * (1-X t^2)^(-(3/4):ℝ) = _
    rw [abs_of_neg (hneg ht),Real.rpow_neg (hpos ht).le]
    have H : (1-X t^2)^(3/4:ℝ) ≠ 0 := (Real.rpow_pos_of_pos (hpos ht) _).ne'
    dsimp [d]
    field_simp
    <;> ring
  rw [ei]
  ring

end TunnellPeriodCoates

end

section

/- Eta quotients for the Fermat-quartic modular parameter. -/

namespace TunnellLambda
open Complex hiding eta
open ModularForm EisensteinSeries Set Function Filter
open UpperHalfPlane hiding I
open scoped Topology Real ComplexOrder

noncomputable def U (z : ℂ) : ℂ := 16*(eta (8*z)/eta (2*z))^8
noncomputable def X (z : ℂ) : ℂ := 4*eta (2*z)^4*eta (8*z)^8/eta (4*z)^12
noncomputable def Y (z : ℂ) : ℂ := eta (2*z)^4*eta (8*z)^2/eta (4*z)^6

lemma scale_mem {z : ℂ} (hz : 0<z.im) (a : ℕ) (ha : 0<a) : (a:ℂ)*z∈upperHalfPlaneSet := by
  change 0 < ((a:ℂ)*z).im
  simpa [mul_im] using mul_pos (Nat.cast_pos.mpr ha : 0<(a:ℝ)) hz

lemma eta_deriv {z : ℂ} (hz : 0<z.im) (a : ℕ) (ha : 0<a) :
    HasDerivAt (fun w : ℂ => eta ((a:ℂ)*w))
      (eta ((a:ℂ)*z) * ((a:ℂ)*Real.pi*I/12*E2 ⟨(a:ℂ)*z,scale_mem hz a ha⟩)) z := by
  have hm := scale_mem hz a ha
  have h := logDeriv_eta_eq_E2 ⟨(a:ℂ)*z,hm⟩
  change deriv eta ((a:ℂ)*z) / eta ((a:ℂ)*z) = _ at h
  have he := (div_eq_iff (eta_ne_zero hm)).mp h
  apply (((differentiableAt_eta_of_mem_upperHalfPlaneSet hm).hasDerivAt).comp z
    ((hasDerivAt_id z).const_mul (a:ℂ))).congr_deriv
  change deriv eta ((a:ℂ)*z) * ((a:ℂ)*1) = _
  rw [he]
  ring

lemma hasDerivAt_U {z : ℂ} (hz : 0<z.im) : HasDerivAt U
    (U z * (4*Real.pi*I/3*(4*E2 ⟨8*z,scale_mem hz 8 (by decide)⟩ -
      E2 ⟨2*z,scale_mem hz 2 (by decide)⟩))) z := by
  have h₂ := eta_deriv hz 2 (by decide)
  have h₈ := eta_deriv hz 8 (by decide)
  norm_num only [Nat.cast_ofNat] at h₂ h₈
  have ha : eta (2*z) ≠ 0 := eta_ne_zero (scale_mem hz 2 (by decide))
  apply (((h₈.div h₂ ha).pow 8).const_mul 16).congr_deriv
  simp only [U,Pi.div_apply]
  field_simp
  ring

lemma square_ratio (z : ℂ) (hz : 0<z.im) : X z^2 = U z*Y z^4 := by
  have ha : eta (2*z) ≠ 0 := eta_ne_zero (scale_mem hz 2 (by decide))
  have hb : eta (4*z) ≠ 0 := eta_ne_zero (scale_mem hz 4 (by decide))
  unfold X U Y
  field_simp
  ring

lemma qParam_imag (h t : ℝ) : Periodic.qParam h (I*t) = (Real.exp (-2*Real.pi*t/h):ℝ) := by
  rw [Periodic.qParam,ofReal_exp]
  congr 1
  push_cast
  linear_combination (2*(Real.pi:ℂ)*t/h)*I_sq

noncomputable def etaR (t : ℝ) : ℝ := Real.exp (-2*Real.pi*t/24)*∏' n : ℕ, (1-Real.exp (-2*Real.pi*t)^(n+1))

lemma eta_imag (t : ℝ) : eta (I*t) = (etaR t:ℂ) := by
  have hh := (RCLike.isUniformEmbedding_ofReal (𝕜:=ℂ)).isClosedEmbedding.map_tprod
    (L:=SummationFilter.unconditional ℕ) (g:=Complex.ofRealHom.toMonoidHom) (fun n : ℕ => 1-Real.exp (-2*Real.pi*t)^(n+1))
  unfold eta etaR eta_q
  rw [qParam_imag,qParam_imag,ofReal_mul]
  simp only [RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,ofRealHom_eq_coe] at hh
  simp only [ofReal_sub,ofReal_one,ofReal_pow] at hh
  simpa only [div_one] using congrArg (fun w : ℂ => (Real.exp (-2*Real.pi*t/24):ℂ)*w) hh.symm

lemma etaR_pos {t : ℝ} (ht : 0<t) : 0<etaR t := by
  have hq : Real.exp (-2*Real.pi*t)<1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos Real.pi_pos ht])
  have h0 : 0 ≤ etaR t := mul_nonneg (Real.exp_pos _).le (tprod_nonneg (fun n =>
    sub_nonneg.mpr (pow_le_one₀ (Real.exp_pos _).le hq.le)))
  apply lt_of_le_of_ne h0
  intro h
  have hn : eta (I*t) ≠ 0 := eta_ne_zero (show I*t∈upperHalfPlaneSet by change 0<(I*t).im; simpa [mul_im])
  exact hn (by rw [eta_imag,←h,ofReal_zero])

end TunnellLambda

end

section

/- Both cusp limits for the Fermat-quartic eta parametrization. -/

namespace TunnellLambda

open Complex hiding eta
open ModularForm Function Filter Set Metric
open scoped Topology

noncomputable def eprod (q : ℂ) := ∏' n : ℕ, (1-q^(n+1))

noncomputable def tailEta (a : ℕ) (t : ℝ) := eprod (Periodic.qParam 1 ((a:ℂ)*(I*t)))

lemma tail_limit {a : ℕ} (ha : 0<a) : Tendsto (tailEta a) atTop (𝓝 1) := by
  have tm : Tendsto (fun t : ℝ => (a:ℂ)*(I*t)) atTop (comap Complex.im atTop) := by
    apply tendsto_comap_iff.mpr
    simpa only [Function.comp_def,mul_im,natCast_re,natCast_im,I_re,I_im,ofReal_im,ofReal_re,
      zero_mul,one_mul,zero_add,add_zero,id_eq] using
      (tendsto_id (α:=ℝ) (x:=atTop)).const_mul_atTop (Nat.cast_pos.mpr ha : 0<(a:ℝ))
  have tc : ContinuousAt eprod 0 := (differentiableOn_tprod_one_sub_pow.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).continuousAt
  have e0 : eprod 0=1 := by simp [eprod]
  exact e0 ▸ tc.tendsto.comp (((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<1)).mono_right nhdsWithin_le_nhds).comp tm)

noncomputable def front (t : ℝ) := Periodic.qParam 24 (I*t)

lemma front_ne (t : ℝ) : front t ≠ 0 := exp_ne_zero _

lemma front_limit : Tendsto front atTop (𝓝 0) := by
  apply ((Periodic.qParam_tendsto (by norm_num : (0:ℝ)<24)).mono_right nhdsWithin_le_nhds).comp
  apply tendsto_comap_iff.mpr
  simpa [Function.comp_def,Complex.mul_im] using (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)

lemma expand_eta (a : ℕ) (t : ℝ) : eta ((a:ℂ)*(I*t)) = front t^a*tailEta a t := by
  simp only [eta,eta_q,front,tailEta,eprod]
  congr 1
  simp only [Periodic.qParam,← exp_nat_mul]
  congr 1
  ring

noncomputable def Xdual (z : ℂ) := eta (4*z)^4*eta z^8/eta (2*z)^12

lemma X_atTop : Tendsto (fun t : ℝ => X (I*t)) atTop (𝓝 0) := by
  have hh := ((tendsto_const_nhds (x:=(4:ℂ))).mul (front_limit.pow 24) |>.mul ((tail_limit (a:=2) (by decide)).pow 4) |>.mul ((tail_limit (a:=8) (by decide)).pow 8)).div ((tail_limit (a:=4) (by decide)).pow 12) (by norm_num)
  simp only [zero_pow (by decide : 24≠0),one_pow,mul_zero,zero_mul,zero_div] at hh
  apply hh.congr
  intro t
  simp only [X,← Nat.cast_ofNat (R:=ℂ) (n:=2),← Nat.cast_ofNat (R:=ℂ) (n:=4),← Nat.cast_ofNat (R:=ℂ) (n:=8),expand_eta]
  dsimp
  field_simp [front_ne]
  <;> ring

lemma Xdual_atTop : Tendsto (fun t : ℝ => Xdual (I*t)) atTop (𝓝 1) := by
  have hh := (((tail_limit (a:=4) (by decide)).pow 4).mul ((tail_limit (a:=1) (by decide)).pow 8)).div ((tail_limit (a:=2) (by decide)).pow 12) (by norm_num)
  simp only [one_pow,one_mul,div_one] at hh
  apply hh.congr
  intro t
  unfold Xdual
  rw [← Nat.cast_ofNat (R:=ℂ) (n:=4),← Nat.cast_ofNat (R:=ℂ) (n:=2),expand_eta,expand_eta,
    show eta (I*t) = front t^1*tailEta 1 t by simpa using expand_eta 1 t]
  dsimp
  field_simp [front_ne]
  <;> ring

lemma eta_opposite_sq {t : ℝ} (ht : 0<t) :
    eta (I*(t⁻¹:ℝ))^2 = (t:ℂ)*eta (I*t)^2 := by
  have hr : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have he : -1/(I*t) = I*(t⁻¹:ℝ) := by
    push_cast
    field_simp
    <;> simp [← mul_assoc]
  have h := TunnellFricke.eta_S_sq (I*t) (by simpa using ht)
  simpa [he,← mul_assoc] using h

lemma X_inversion (t : ℝ) (ht : 0<t) : X (I*t) = Xdual (I*((8*t)⁻¹:ℝ)) := by
  have h1 := eta_opposite_sq (show 0<2*t by positivity)
  have h2 := eta_opposite_sq (show 0<8*t by positivity)
  have h3 := eta_opposite_sq (show 0<4*t by positivity)
  have ha : 4*(I*(((8*t)⁻¹:ℝ):ℂ)) = I*(((2*t)⁻¹:ℝ):ℂ) := by push_cast; field_simp; ring
  have hb : 2*(I*(((8*t)⁻¹:ℝ):ℂ)) = I*(((4*t)⁻¹:ℝ):ℂ) := by push_cast; field_simp; ring
  unfold X Xdual
  rw [ha,hb,show (4:ℕ)=2*2 by decide,show (8:ℕ)=2*4 by decide,show (12:ℕ)=2*6 by decide]
  simp only [pow_mul,h1,h2,h3]
  push_cast
  rw [show I*(2*(t:ℂ)) = 2*(I*t) by ring,show I*(8*(t:ℂ)) = 8*(I*t) by ring,
    show I*(4*(t:ℂ)) = 4*(I*t) by ring]
  field_simp [ht.ne']
  <;> ring

theorem X_atZero : Tendsto (fun t : ℝ => X (I*t)) (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0:ℝ)<8⁻¹)
  have h' : Tendsto (fun t : ℝ => (8*t)⁻¹) (𝓝[>] 0) atTop := by simpa [mul_comm] using h
  apply (Xdual_atTop.comp h').congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (X_inversion t ht).symm

lemma U_atTop : Tendsto (fun t : ℝ => U (I*t)) atTop (𝓝 0) := by
  have hh := (((tendsto_const_nhds (x:=(16:ℂ))).mul (front_limit.pow 48)).mul
    (((tail_limit (a:=8) (by decide)).div (tail_limit (a:=2) (by decide)) (by norm_num)).pow 8))
  simp only [zero_pow (by decide : 48≠0),one_div,inv_one,one_pow,mul_zero,zero_mul] at hh
  apply hh.congr
  intro t
  simp only [U,← Nat.cast_ofNat (R:=ℂ) (n:=2),← Nat.cast_ofNat (R:=ℂ) (n:=8),expand_eta]
  dsimp
  field_simp [front_ne]
  <;> ring

lemma U_inversion (t : ℝ) (ht : 0<t) : (U (I*t))⁻¹ = U (I*((16*t)⁻¹:ℝ)) := by
  have h1 := eta_opposite_sq (show 0<2*t by positivity)
  have h2 := eta_opposite_sq (show 0<8*t by positivity)
  have ha : 8*(I*(((16*t)⁻¹:ℝ):ℂ)) = I*(((2*t)⁻¹:ℝ):ℂ) := by push_cast; field_simp; ring
  have hb : 2*(I*(((16*t)⁻¹:ℝ):ℂ)) = I*(((8*t)⁻¹:ℝ):ℂ) := by push_cast; field_simp; ring
  unfold U
  rw [ha,hb]
  simp only [div_pow,show (8:ℕ)=2*4 by decide,pow_mul,h1,h2]
  push_cast
  rw [show I*(2*(t:ℂ)) = 2*(I*t) by ring,show I*(8*(t:ℂ)) = 8*(I*t) by ring]
  have he1 : eta (2*(I*(t:ℂ))) ≠ 0 := eta_ne_zero (scale_mem (by simpa using ht : 0<(I*(t:ℂ)).im) 2 (by decide))
  have he2 : eta (8*(I*(t:ℂ))) ≠ 0 := eta_ne_zero (scale_mem (by simpa using ht : 0<(I*(t:ℂ)).im) 8 (by decide))
  field_simp [ht.ne',he1,he2]
  <;> ring

theorem inv_U_atZero : Tendsto (fun t : ℝ => (U (I*t))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0:ℝ)<16⁻¹)
  have h' : Tendsto (fun t : ℝ => (16*t)⁻¹) (𝓝[>] 0) atTop := by simpa [mul_comm] using h
  apply (U_atTop.comp h').congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (U_inversion t ht).symm

end TunnellLambda

end

section

/- Reality and positivity of the eta differential on the imaginary axis. -/

namespace TunnellFricke

open Complex hiding eta
open ModularForm Function MeasureTheory Set Filter
open scoped Topology

lemma eta_imag {t : ℝ} (ht : 0<t) : ∃ x : ℝ, 0<x ∧ eta (I*t) = x :=
  ⟨TunnellLambda.etaR t,TunnellLambda.etaR_pos ht,TunnellLambda.eta_imag t⟩

noncomputable def imaginaryValue (t : ℝ) := (h (4*(I*t))).re

lemma imaginary_cast {t : ℝ} (ht : 0<t) :
    0 < imaginaryValue t ∧ h (4*(I*t)) = (imaginaryValue t:ℂ) := by
  obtain ⟨a,ha,he⟩ := eta_imag (show 0<4*t by positivity)
  obtain ⟨b,hb,hf⟩ := eta_imag (show 0<8*t by positivity)
  have v : h (4*(I*t)) = ((a^2*b^2:ℝ):ℂ) := by
    rw [h,show 4*(I*(t:ℂ)) = I*((4*t:ℝ):ℂ) by push_cast; ring,
      show 2*(I*(((4*t:ℝ):ℂ))) = I*((8*t:ℝ):ℂ) by push_cast; ring,he,hf]
    push_cast
    rfl
  simp only [imaginaryValue,v,ofReal_re]
  exact ⟨by positivity,trivial⟩

lemma baseConstant_real : baseConstant = ((2*Real.pi*(∫ t in Ioi (0:ℝ), imaginaryValue t):ℝ):ℂ) := by
  unfold baseConstant BSDOddPeriodValue.baseValue
  push_cast
  rw [← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun t ht => (imaginary_cast ht).2

theorem baseConstant_from_fermat {X : ℝ → ℝ}
    (hX : ∀ t, 0<t → X t∈Ioo 0 1)
    (hd : ∀ t, 0<t → HasDerivAt X (-8*Real.pi*imaginaryValue t*(1-X t^2)^(3/4:ℝ)) t)
    (hzero : Tendsto X (𝓝[>] 0) (𝓝 1)) (htop : Tendsto X atTop (𝓝 0)) :
    baseConstant = (TunnellPeriodCoates.realPeriod 1:ℂ)/4 := by
  rw [baseConstant_real,TunnellPeriodCoates.realPeriod_of_fermat_parameter (fun t ht => (imaginary_cast ht).1) hX hd hzero htop]
  push_cast
  rfl

end TunnellFricke

end

section

/- The Fermat differential gives the precise central-value-to-real-period comparison. -/

namespace TunnellLambda

open Complex hiding eta
open ModularForm Set Filter TunnellFricke
open scoped Topology

noncomputable def xReal (t : ℝ) := (X (I*t)).re
noncomputable def yReal (t : ℝ) := (Y (I*t)).re

lemma XY_real {t : ℝ} (ht : 0<t) : 0<xReal t ∧ X (I*t)=(xReal t:ℂ) ∧
    0<yReal t ∧ Y (I*t)=(yReal t:ℂ) := by
  let A := etaR (2*t)
  let B := etaR (4*t)
  let C := etaR (8*t)
  have hA : 0<A := etaR_pos (by positivity)
  have hB : 0<B := etaR_pos (by positivity)
  have hC : 0<C := etaR_pos (by positivity)
  have ev (a : ℝ) : eta ((a:ℂ)*(I*t)) = (etaR (a*t):ℂ) := by
    rw [show (a:ℂ)*(I*t) = I*((a*t:ℝ):ℂ) by push_cast; ring,eta_imag]
  have ex : X (I*t) = ((4*A^4*C^8/B^12:ℝ):ℂ) := by
    unfold X
    push_cast
    norm_num only [ofReal_ofNat] at ev
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,show (4:ℂ)=((4:ℝ):ℂ) by norm_num,
      show (8:ℂ)=((8:ℝ):ℂ) by norm_num,ev,ev,ev]
  have ey : Y (I*t) = ((A^4*C^2/B^6:ℝ):ℂ) := by
    unfold Y
    push_cast
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,show (4:ℂ)=((4:ℝ):ℂ) by norm_num,
      show (8:ℂ)=((8:ℝ):ℂ) by norm_num,ev,ev,ev]
  simp only [xReal,yReal,ex,ey,ofReal_re]
  exact ⟨by positivity,trivial,by positivity,trivial⟩

theorem critical_from_differential
    (hquart : ∀ t : ℝ, 0<t → X (I*t)^2+Y (I*t)^4=1)
    (hder : ∀ t : ℝ, 0<t → HasDerivAt X
      (8*(Real.pi:ℂ)*I*TunnellFricke.h (4*(I*t))*Y (I*t)^3) (I*t)) :
    TunnellFricke.baseConstant = (TunnellPeriodCoates.realPeriod 1:ℂ)/4 := by
  have quart {t : ℝ} (ht : 0<t) : xReal t^2+yReal t^4=1 := by
    obtain ⟨_,hx,_,hy⟩ := XY_real ht
    have eq := hquart t ht
    rw [hx,hy] at eq
    exact_mod_cast eq
  apply baseConstant_from_fermat (X:=xReal)
  · intro t ht
    obtain ⟨hx,_,hy,_⟩ := XY_real ht
    exact ⟨hx,by nlinarith [quart ht,pow_pos hy 4]⟩
  · intro t ht
    obtain ⟨_,hx,hy,hey⟩ := XY_real ht
    have e := ((hder t ht).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).const_mul I)).real_of_complex
    have hw : ((8*(Real.pi:ℂ)*I*h (4*(I*t))*Y (I*t)^3*(I*1)).re) =
        -8*Real.pi*imaginaryValue t*yReal t^3 := by
      have ec : 8*(Real.pi:ℂ)*I*h (4*(I*t))*Y (I*t)^3*(I*1) =
          ((-8*Real.pi*imaginaryValue t*yReal t^3:ℝ):ℂ) := by
        rw [hey,(imaginary_cast ht).2]
        push_cast
        linear_combination (8*(Real.pi:ℂ)*imaginaryValue t*(yReal t:ℂ)^3)*I_sq
      exact congrArg re ec
    have hp : (1-xReal t^2)^(3/4:ℝ) = yReal t^3 := by
      rw [show 1-xReal t^2 = yReal t^4 by linarith [quart ht],← Real.rpow_natCast_mul hy.le]
      norm_num
    rw [hp]
    exact e.congr_deriv hw
  · unfold xReal
    simpa only [Function.comp_def,one_re] using continuous_re.continuousAt.tendsto.comp X_atZero
  · unfold xReal
    simpa only [Function.comp_def,zero_re] using continuous_re.continuousAt.tendsto.comp X_atTop

end TunnellLambda

end

section

/- The signed four-square theta series in a nilpotent quotient. -/

namespace TunnellQuaternionTheta

open Finset TunnellQBin TunnellTruncated

variable {R : Type*} [CommRing R]

lemma nil_pow {u : R} {d : ℕ} (hu : u^(d+1) = 0) {k : ℕ} (hk : k ≠ 0) :
    (u^k)^(d+1)=0 := by rw [←pow_mul,mul_comm,pow_mul,hu,zero_pow hk]

lemma fac_neg_product {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    fac t d * fac (-t) d * fac (t^4) d = fac (t^2) d ^ 3 := by
  have he (s : R) (hs : s^(d+1)=0) : fac s d =
       fac (s^2) d * ∏ i ∈ range d, (1-s^(2*i+1)) := by
    simpa only [fac_stable s hs (show d ≤ 2*d by omega)] using fac_even_odd s d
  let u := t^2
  let A := ∏ i ∈ range d, (1-t^(2*i+1))
  let B := ∏ i ∈ range d, (1-(-t)^(2*i+1))
  have hAB : A*B = ∏ i ∈ range d, (1-u^(2*i+1)) := by
    rw [show A*B = ∏ i ∈ range d, (1-t^(2*i+1))*(1-(-t)^(2*i+1)) by exact prod_mul_distrib.symm]
    apply prod_congr rfl
    intro i _
    rw [Odd.neg_pow (show Odd (2*i+1) from ⟨i,rfl⟩)]
    rw [show u^(2*i+1) = (t^(2*i+1))^2 by dsimp [u]; rw [←pow_mul,mul_comm,pow_mul]]
    ring
  have hplus : fac t d = fac u d * A := he _ ht
  have hminus : fac (-t) d = fac u d * B := by
    simpa only [neg_sq] using he (-t) (by rw [neg_eq_neg_one_mul t,mul_pow,ht,mul_zero])
  have hdouble : fac u d = fac (t^4) d * (A*B) := by
    rw [hAB,←show u^2 = t^4 by dsimp [u]; rw [←pow_mul]]
    exact he _ (nil_pow ht (by decide))
  rw [hplus,hminus,hdouble]
  ring

lemma unsign (t : R) (j : ℤ) : ((j.negOnePow:ℤ):R)*(-t)^j.natAbs^2 = t^j.natAbs^2 := by
  rw [Int.coe_negOnePow,neg_eq_neg_one_mul t,mul_pow,←mul_assoc,←pow_add]
  have he (k : ℕ) : Even (k+k^2) := by
    obtain ⟨l,rfl|rfl⟩ := Nat.even_or_odd' k
    · exact ⟨l+2*l^2,by ring⟩
    · exact ⟨2*l^2+3*l+1,by ring⟩
  rw [(he _).neg_one_pow,one_mul]

end TunnellQuaternionTheta

end

section

/- Analytic Jacobi products from their finite polynomial congruences. -/

namespace TunnellDiskJacobi
open Finset Filter Polynomial TunnellQBin TunnellTruncated
open scoped Topology

abbrev disk := Metric.ball (0:ℂ) 1
noncomputable def E (q : ℂ) := ∏' n : ℕ, (1-q^(n+1))
noncomputable def S (q : ℂ) := ∑' j : ℤ, ((j.negOnePow:ℤ):ℂ)*q^(j.natAbs^2)
noncomputable def SP (n : ℕ) : ℂ[X] := ∑ j ∈ Icc (-(n:ℤ)) (n:ℤ), (((j.negOnePow:ℤ):ℂ[X]))*X^(j.natAbs^2)

def Approx (P : ℕ → ℂ[X]) (f : ℂ → ℂ) :=
  TendstoLocallyUniformlyOn (fun n z => (P n).eval z) f atTop disk

lemma Approx.cont {P : ℕ → ℂ[X]} {f} (h : Approx P f) : ContinuousOn f disk :=
  h.continuousOn (.of_forall fun k => (P k).continuous.continuousOn)

lemma Approx.mul {P Q : ℕ → ℂ[X]} {f g} (hP : Approx P f) (hQ : Approx Q g) :
    Approx (fun n => P n * Q n) (fun z => f z * g z) := by
  simpa only [Approx,eval_mul,Pi.mul_def] using hP.mul₀ hQ hP.cont hQ.cont

lemma Approx.sub {P Q : ℕ → ℂ[X]} {f g} (hP : Approx P f) (hQ : Approx Q g) :
    Approx (fun n => P n - Q n) (fun z => f z - g z) := by
  simpa only [Approx,eval_sub,Pi.sub_def] using (show TendstoLocallyUniformlyOn _ _ _ _ from hP).sub hQ

lemma Approx.eqOn {P Q : ℕ → ℂ[X]} {f g} (hP : Approx P f) (hQ : Approx Q g)
    (hD : ∀ n : ℕ, (X:ℂ[X])^(n+1) ∣ P n - Q n) : Set.EqOn f g disk := by
  let F (z : ℂ) := f z - g z
  have hc := hP.sub hQ
  have hd : DifferentiableOn ℂ F disk := hc.differentiableOn
    (.of_forall fun n => (P n-Q n).differentiableOn) Metric.isOpen_ball
  have hco (m : ℕ) : (m.factorial:ℂ)⁻¹*iteratedDeriv m F 0=0 :=
    TunnellTaylor.taylor_of_convergent_polynomials _ _ hc m 0 fun n hn =>
      X_pow_dvd_iff.mp (hD n) m (by omega)
  intro z hz
  apply sub_eq_zero.mp
  change F z=0
  rw [←Complex.taylorSeries_eq_on_ball' hz hd]
  simp only [hco,zero_mul,tsum_zero]

lemma approx_fac (p : ℂ[X]) (hp : Set.MapsTo p.eval disk disk) :
    Approx (fun n => fac p n) (fun z => E (p.eval z)) := by
  have h := (ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.comp _ hp p.continuous.continuousOn).hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  simpa only [Approx,E,fac,eval_prod,eval_sub,eval_one,eval_pow,Function.comp_def] using h

lemma approx_S : Approx SP S := by
  unfold Approx SP S
  simp only [eval_finsetSum,eval_mul,eval_intCast,eval_pow,eval_X]
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
  intro K hK hcK
  rcases K.eq_empty_or_nonempty with rfl | hN
  · exact tendstoUniformlyOn_empty
  obtain ⟨q₀,hq₀,_,hb⟩ := hcK.exists_sSup_image_eq_and_ge hN (show ContinuousOn (fun q : ℂ => ‖q‖) K by fun_prop)
  have hlt : ‖q₀‖<1 := by simpa [disk] using hK hq₀
  have hs : Summable (fun j : ℤ => ‖q₀‖^j.natAbs) := by
    apply Summable.of_nat_of_neg <;> simpa using summable_geometric_of_lt_one (norm_nonneg _) hlt
  have ht := tendstoUniformlyOn_tsum (f:=fun (j : ℤ) (q : ℂ) => ((j.negOnePow:ℤ):ℂ)*q^(j.natAbs^2)) (s:=K) hs (by
    intro j q hq
    simp only [Int.coe_negOnePow,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb q hq) _).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hlt.le (by nlinarith [Nat.le_mul_self j.natAbs])))
  intro u hu
  exact (Finset.tendsto_Icc_neg (R:=ℤ)).eventually (ht u hu)

lemma maps_pow (k : ℕ) (hk : k≠0) : Set.MapsTo (X^k:ℂ[X]).eval disk disk := by
  intro q hq
  simpa [disk,norm_pow] using pow_lt_one₀ (norm_nonneg q) (by simpa [disk] using hq) hk

theorem theta_four {q : ℂ} (hq : q∈disk) : E q^2 = S q*E (q^2) := by
  let PF (k n : ℕ) := fac ((X:ℂ[X])^k) n
  have hF (k : ℕ) (hk : k≠0) : Approx (PF k) (fun z => E (z^k)) := by
    simpa [PF] using approx_fac _ (maps_pow k hk)
  have H := ((hF 1 (by decide)).mul (hF 1 (by decide))).eqOn (approx_S.mul (hF 2 (by decide))) (fun n => ?_) hq
  · simpa only [pow_one,←sq] using H
  · let f := AdjoinRoot.mk ((X:ℂ[X])^(n+1))
    have hn : (f X)^(n+1)=0 := by rw [←map_pow]; exact AdjoinRoot.mk_self
    have he := theta_stabilized (f X) n (2*n) (by omega) hn (TunnellBalanced.balanced _ _)
    apply AdjoinRoot.mk_eq_mk.mp
    change f _ = f _
    simpa only [PF,SP,map_mul,map_fac,map_sum,map_pow,map_intCast,pow_one,sq] using he

theorem euler_neg {q : ℂ} (hq : q∈disk) : E q * E (-q) * E (q^4) = E (q^2)^3 := by
  have hF (k : ℕ) (hk : k≠0) := approx_fac _ (maps_pow k hk)
  have hm : Set.MapsTo (-X:ℂ[X]).eval disk disk := by intro z hz; simpa [disk] using hz
  have hN := approx_fac _ hm
  have hP := ((hF 1 (by decide)).mul hN).mul (hF 4 (by decide))
  have hQ := ((hF 2 (by decide)).mul (hF 2 (by decide))).mul (hF 2 (by decide))
  have H := hP.eqOn hQ (fun n => ?_) hq
  · simpa [pow_succ] using H
  · let f := AdjoinRoot.mk ((X:ℂ[X])^(n+1))
    have hn : (f X)^(n+1)=0 := by rw [←map_pow]; exact AdjoinRoot.mk_self
    have he := TunnellQuaternionTheta.fac_neg_product hn
    apply AdjoinRoot.mk_eq_mk.mp
    change f _ = f _
    simpa only [map_mul,map_fac,map_pow,map_neg,pow_one,pow_succ,pow_zero,one_mul] using he

noncomputable def theta (q : ℂ) := ∑' j : ℤ, q^(j.natAbs^2)

lemma S_neg (q : ℂ) : S (-q) = theta q :=
  tsum_congr (TunnellQuaternionTheta.unsign q)

theorem theta_three {q : ℂ} (hq : q∈disk) : theta q * E (q^2) * E q^2 * E (q^4)^2 = E (q^2)^6 := by
  have h := theta_four (q:=-q) (by simpa [disk] using hq)
  rw [S_neg,neg_sq] at h
  rw [←h,show (6:ℕ)=3*2 by decide,pow_mul,←euler_neg hq]
  ring

end TunnellDiskJacobi

end

section

/- The two theta constants in the eta parametrization. -/

namespace TunnellLambda
open Complex hiding eta
open ModularForm hiding E
open Function TunnellDiskJacobi
open scoped Real

lemma theta_disk (z : ℂ) : jacobiTheta z = theta (Periodic.qParam 2 z) := by
  unfold jacobiTheta theta
  apply tsum_congr
  intro j
  rw [Periodic.qParam,←Complex.exp_nat_mul]
  have hj : (j.natAbs:ℂ)^2=(j:ℂ)^2 := by
    have h : ((j.natAbs:ℤ)^2)=j^2 := by simpa only [Int.natAbs_sq]
    simpa only [Int.cast_pow,Int.cast_natCast] using congrArg (fun x : ℤ => (x:ℂ)) h
  push_cast
  rw [hj]
  congr 1
  ring

lemma qparam_shift (z : ℂ) : Periodic.qParam 2 (2*z+1) = -Periodic.qParam 1 z := by
  simp only [Periodic.qParam,ofReal_ofNat,ofReal_one,div_one]
  rw [show 2*(Real.pi:ℂ)*I*(2*z+1)/2=2*(Real.pi:ℂ)*I*z+Real.pi*I by ring,exp_add,exp_pi_mul_I]
  ring

lemma theta_eta (z : ℂ) (hz : 0<z.im) :
    jacobiTheta (2*z) * eta z^2 * eta (4*z)^2 = eta (2*z)^5 ∧
    jacobiTheta (2*z+1) * eta (2*z) = eta z ^2 := by
  let q := Periodic.qParam 1 z
  let w := Periodic.qParam 24 z
  have hq : q∈disk := by simpa [disk,q] using UpperHalfPlane.norm_qParam_lt_one 1 (⟨z,hz⟩ : UpperHalfPlane)
  have hq2 : Periodic.qParam 2 (2*z) = q := by dsimp [Periodic.qParam,q]; congr 1; push_cast; ring
  have hp (h : ℝ) (n : ℕ) : Periodic.qParam h ((n:ℂ)*z) = Periodic.qParam h z ^ n := by
    simp only [Periodic.qParam,←Complex.exp_nat_mul]; congr 1; ring
  have he (n : ℕ) : eta ((n:ℂ)*z) = w^n * E (q^n) := by simp only [eta,eta_q,E,q,w,hp]
  have he₁ : eta z = w*E q := by simpa using he 1
  have he₂ : eta (2*z) = w^2*E (q^2) := he 2
  have he₄ : eta (4*z) = w^4*E (q^4) := he 4
  have hn : E (q^2)≠0 := by
    apply right_ne_zero_of_mul
    rw [←he₂]
    exact eta_ne_zero (scale_mem hz 2 (by decide))
  have h3 := mul_right_cancel₀ hn (show theta q*E q^2*E (q^4)^2*E (q^2)=E (q^2)^5*E (q^2) by
    linear_combination theta_three hq)
  have h4 := theta_four hq
  have hs : theta (-q) = S q := by simpa only [neg_neg] using (S_neg (-q)).symm
  rw [theta_disk,theta_disk,hq2,qparam_shift,←show q = Periodic.qParam 1 z from rfl,hs,he₁,he₂,he₄]
  constructor
  · linear_combination w^10*h3
  · linear_combination -w^2*h4

end TunnellLambda

end

section

/- Integral quaternion norm shells, rotations, and the weight on a coordinate. -/

namespace TunnellQuaternion

open Finset Quaternion


abbrev QInt := Quaternion ℤ

lemma normSq_mk (a b c d : ℤ) : Quaternion.normSq (⟨a,b,c,d⟩:QInt) = a^2+b^2+c^2+d^2 := Quaternion.normSq_def' _

lemma neg_mk (a b c d : ℤ) : -(⟨a,b,c,d⟩:QInt) = ⟨-a,-b,-c,-d⟩ := rfl

abbrev coordsEquiv := Quaternion.equivProd ℤ

def quatShell (N : ℕ) : Finset QInt :=
  let I := Icc (-(N:ℤ)) (N:ℤ)
  ((I ×ˢ (I ×ˢ (I ×ˢ I))).map coordsEquiv.symm.toEmbedding).filter (fun q => Quaternion.normSq q=N)

@[simp] lemma mem_quatShell {q : QInt} {N : ℕ} : q ∈ quatShell N ↔ Quaternion.normSq q=N := by
  simp only [quatShell,mem_filter,mem_map_equiv]
  refine ⟨And.right,fun hn => ⟨?_,hn⟩⟩
  rw [Quaternion.normSq_def'] at hn
  obtain ⟨a,b,c,d⟩ := q
  change a^2+b^2+c^2+d^2 = (N:ℤ) at hn
  simp only [mem_product,mem_Icc]
  change (- (N:ℤ) ≤ a ∧ a ≤ N) ∧ (- (N:ℤ) ≤ b ∧ b ≤ N) ∧
    (- (N:ℤ) ≤ c ∧ c ≤ N) ∧ - (N:ℤ) ≤ d ∧ d ≤ N
  have hb (x : ℤ) (h : x^2 ≤ N) : -(N:ℤ) ≤ x ∧ x ≤ N := by
    constructor <;> by_contra! he
    · have := mul_nonneg_of_nonpos_of_nonpos (by omega : x ≤ 0) (by omega : x+1 ≤ 0)
      nlinarith
    · have := mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ x-1)
      nlinarith
  exact ⟨hb _ (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩

end TunnellQuaternion

end

section

/- Explicit splitting of the Hamilton quaternion algebra at odd primes. -/

namespace TunnellQuaternion

open Matrix Quaternion

variable {K : Type*} [Field K]

def matrixOf (a b : K) (x : Quaternion K) : Matrix (Fin 2) (Fin 2) K :=
  !![x.re + a*x.imJ + b*x.imK, x.imI+b*x.imJ-a*x.imK;
     -x.imI+b*x.imJ-a*x.imK, x.re-a*x.imJ-b*x.imK]

def splitHom (a b : K) (hab : a^2+b^2 = -1) : Quaternion K →+* Matrix (Fin 2) (Fin 2) K where
  toFun := matrixOf a b
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring
  map_mul' x y := by
    have hb : b^2= -1-a^2 := by linear_combination hab
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> rw [hb] <;> ring

lemma split_det (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    (splitHom a b hab x).det = normSq x := by
  change (matrixOf a b x).det = _
  simp [Matrix.det_fin_two,matrixOf,normSq_def']
  linear_combination -(x.imJ^2+x.imK^2)*hab

lemma split_trace (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    (splitHom a b hab x).trace = 2*x.re := by
  change (matrixOf a b x).trace = _
  simp [Matrix.trace_fin_two,matrixOf]
  ring

lemma split_star (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    splitHom a b hab (star x) = (splitHom a b hab x).adjugate := by
  change matrixOf a b (star x) = (matrixOf a b x).adjugate
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring

def quaternionOf (a b : K) (m : Matrix (Fin 2) (Fin 2) K) : Quaternion K :=
  ⟨(m 0 0+m 1 1)/2,(m 0 1-m 1 0)/2,
    -(a*(m 0 0-m 1 1) + b*(m 0 1+m 1 0))/2,
    -(b*(m 0 0-m 1 1) - a*(m 0 1+m 1 0))/2⟩

lemma split_iso (a b : K) (hab : a^2+b^2 = -1) (htwo : (2:K) ≠ 0) :
    Function.Bijective (splitHom a b hab) := by
  have hb : b^2 = -1-a^2 := by linear_combination hab
  have left : Function.LeftInverse (quaternionOf a b) (splitHom a b hab) := by
    intro x
    change quaternionOf a b (matrixOf a b x) = x
    ext <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  have right : Function.RightInverse (quaternionOf a b) (splitHom a b hab) := by
    intro M
    change matrixOf a b (quaternionOf a b M) = M
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  exact ⟨left.injective,right.surjective⟩

lemma exists_splitting (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a b : ZMod p, a^2+b^2 = -1 ∧ (2:ZMod p) ≠ 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := Nat.sq_add_sq_zmodEq p (-1)
  refine ⟨a,b,?_,?_⟩
  · exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  · intro he
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := (Nat.dvd_prime Nat.prime_two).mp hh
    have := (Fact.out : p.Prime).ne_one
    tauto

end TunnellQuaternion

end

section

/- Projective lines and rank-one quaternion reductions modulo an odd prime. -/

namespace TunnellQuaternion

open Matrix

variable {K : Type*} [Field K]
abbrev M2 (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev V2 (K : Type*) := Fin 2 → K

def inLine (l : Option K) (M : M2 K) : Prop :=
  match l with
  | none => ∀ j, M 0 j = 0
  | some r => ∀ j, M 1 j = r*M 0 j

def direction (l : Option K) : V2 K := match l with
  | none => ![0,1]
  | some r => ![1,r]

def rowOf (l : Option K) (M : M2 K) : V2 K := match l with
  | none => M 1
  | some _ => M 0

lemma line_factored {l : Option K} {M : M2 K} (h : inLine l M) :
    vecMulVec (direction l) (rowOf l M) = M := by
  ext i j
  cases l <;> fin_cases i <;> fin_cases j <;> simp_all [inLine,rowOf,direction,vecMulVec]

lemma line_mul {l : Option K} {M : M2 K} (h : inLine l M) (B : M2 K) :
    inLine l (M*B) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [Matrix.mul_apply,h]
  | some r =>
    intro j
    change ∀ j, M 1 j=r*M 0 j at h
    simp [Matrix.mul_apply,h,mul_assoc,mul_add]

lemma line_smul {l : Option K} {M : M2 K} (h : inLine l M) (t : K) :
    inLine l (t • M) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [h]
  | some r => intro j; change ∀ j, M 1 j = r*M 0 j at h; simp [h,mul_left_comm]

lemma det_line {l : Option K} {M : M2 K} (h : inLine l M) : M.det=0 := by
  cases l <;> simp_all [inLine, Matrix.det_fin_two] <;> ring

lemma line_unique (M : M2 K) (h : M≠0) (hd : M.det=0) : ∃! l, inLine l M := by
  by_cases h0 : ∀ j, M 0 j=0
  · refine ⟨none,h0,?_⟩
    rintro (_|r) he
    · rfl
    · change ∀ j, M 1 j=r*M 0 j at he; exfalso; apply h; ext i j; fin_cases i <;> simp [h0,he]
  · obtain ⟨j,hj⟩ := not_forall.mp h0
    refine ⟨some (M 1 j/M 0 j),?_,?_⟩
    · intro k
      rw [div_mul_eq_mul_div,eq_div_iff hj]
      rw [Matrix.det_fin_two] at hd
      fin_cases j <;> fin_cases k
      · rfl
      · change M 1 1 * M 0 0 = M 1 0 * M 0 1; linear_combination hd
      · change M 1 0 * M 0 1 = M 1 1 * M 0 0; linear_combination -hd
      · rfl
    · rintro (_|r) he
      · exact False.elim (hj (he j))
      · congr 1
        exact (eq_div_iff hj).mpr (he j).symm

lemma adj_mul_zero_iff {l : Option K} {A : M2 K} (hA : A≠0)
    (hdl : inLine l A) (B : M2 K) : A.adjugate * B = 0 ↔ inLine l B := by
  by_cases hr : rowOf l A = 0
  · have := line_factored hdl
    rw [hr, Matrix.vecMulVec_zero] at this
    exact False.elim (hA this.symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  rw [Matrix.adjugate_fin_two]
  cases l with
  | none =>
    change ∀ j, A 0 j=0 at hdl
    change A 1 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i <;> grind
    · intro h; change ∀ j, B 0 j=0 at h; ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h]
  | some r =>
    change ∀ j, A 1 j=r*A 0 j at hdl
    change A 0 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i
      · apply mul_left_cancel₀ hi
        change A 0 0 * B 1 j = A 0 0 * (r*B 0 j)
        linear_combination h₁
      · apply mul_left_cancel₀ hi
        change A 0 1 * B 1 j = A 0 1 * (r*B 0 j)
        linear_combination -h₀
    · intro h; change ∀ j, B 1 j=r*B 0 j at h
      ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h] <;> ring

lemma reversed_product_zero {A B : M2 K} (ha : A.det=0) (hb : B.det=0)
    (hab : A*B≠0) (htr : (A*B).trace=0) : B*A=0 := by
  obtain ⟨l,hl,_⟩ := line_unique A (by rintro rfl; simp at hab) ha
  obtain ⟨m,hm,_⟩ := line_unique B (by rintro rfl; simp at hab) hb
  rw [←line_factored hl,←line_factored hm] at hab htr ⊢
  let u := direction l
  let v := rowOf l A
  let x := direction m
  let y := rowOf m B
  have mul (a b c d : V2 K) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    ext i j
    simp [mul_left_comm]
  rw [mul] at hab htr ⊢
  have hd : (v ⬝ᵥ x) ≠ 0 := by intro h; exact hab (by rw [show rowOf l A ⬝ᵥ direction m = 0 from h,zero_smul])
  rw [Matrix.trace_smul,Matrix.trace_vecMulVec] at htr
  have e := (mul_eq_zero.mp htr).resolve_left hd
  rw [dotProduct_comm, e,zero_smul]

end TunnellQuaternion

end

section

/- Descent of integral Hamilton quaternions inside specified right ideals modulo an odd prime. -/

namespace TunnellQuaternion

open Quaternion


def redFun (p : ℕ) (q : Quaternion ℤ) : Quaternion (ZMod p) := ⟨q.re,q.imI,q.imJ,q.imK⟩

def red (p : ℕ) : Quaternion ℤ →+* Quaternion (ZMod p) where
  toFun := redFun p
  map_add' x y := by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;> simp [redFun]
  map_mul' x y := by
    apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> simp [redFun]
  map_zero' := by ext <;> simp [redFun]
  map_one' := by ext <;> simp [redFun]

lemma red_apply (p : ℕ) (x : Quaternion ℤ) : red p x = redFun p x := rfl

lemma red_star (p : ℕ) (x : Quaternion ℤ) : red p (star x) = star (red p x) := by
  change redFun p (star x) = star (redFun p x)
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [redFun]

lemma red_norm (p : ℕ) (x : Quaternion ℤ) : ((normSq x:ℤ) : ZMod p) = normSq (red p x) := by
  rw [normSq_def',normSq_def']
  simp [red_apply,redFun]

lemma red_smul (p : ℕ) (t : ℤ) (x : Quaternion ℤ) :
    red p (t • x) = (t:ZMod p) • red p x := by
  change redFun p (t • x) = (t:ZMod p) • redFun p x
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul] <;> simp [redFun,smul_eq_mul]

lemma norm_smul (t : ℤ) (x : Quaternion ℤ) : normSq (t • x) = t^2*normSq x := by
  rw [← coe_mul_eq_smul, map_mul, normSq_coe]

lemma div_iff (m : ℕ) (q : Quaternion ℤ) : red m q = 0 ↔ ∃ v : Quaternion ℤ, q = (m:ℤ) • v := by
  constructor
  · intro h
    have hd (a : ℤ) (ha : (a:ZMod m)=0) : a=(m:ℤ)*(a/m) :=
      (Int.mul_ediv_cancel' (ZMod.intCast_zmod_eq_zero_iff_dvd a m |>.mp ha)).symm
    refine ⟨⟨q.re/m,q.imI/m,q.imJ/m,q.imK/m⟩,?_⟩
    cases q with | mk a b c d =>
      exact QuaternionAlgebra.ext (hd a (congrArg (fun q : Quaternion (ZMod m) => q.re) h)) (hd b (congrArg (fun q : Quaternion (ZMod m) => q.imI) h))
        (hd c (congrArg (fun q : Quaternion (ZMod m) => q.imJ) h)) (hd d (congrArg (fun q : Quaternion (ZMod m) => q.imK) h))
  · rintro ⟨v,rfl⟩
    rw [red_smul]; simp

def lift (m : ℕ) (x : Quaternion (ZMod m)) : Quaternion ℤ :=
  ⟨x.re.valMinAbs,x.imI.valMinAbs,x.imJ.valMinAbs,x.imK.valMinAbs⟩

@[simp] lemma red_lift (m : ℕ) (x : Quaternion (ZMod m)) : red m (lift m x)=x := by
  change redFun m (lift m x)=x
  apply QuaternionAlgebra.ext <;> dsimp only [redFun,lift] <;> simp

lemma norm_lift_lt {m : ℕ} [NeZero m] (hm : Odd m) (x : Quaternion (ZMod m)) :
    normSq (lift m x) < (m:ℤ)^2 := by
  have hn : 0<(m:ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have h (a : ZMod m) : 4*a.valMinAbs^2 < (m:ℤ)^2 := by
    obtain ⟨hl,hu⟩ := a.valMinAbs_mem_Ioc
    have hm' := hm
    rcases hm' with ⟨k,hk⟩
    have hu2 : a.valMinAbs*2 < (m:ℤ) := by omega
    nlinarith [mul_pos (sub_pos.mpr hu2) (by linarith [hl] : 0<(m:ℤ)+a.valMinAbs*2)]
  rw [normSq_def']
  dsimp only [lift]
  linarith [h x.re,h x.imI,h x.imJ,h x.imK]

lemma even_descent (x : Quaternion ℤ) (h : Even (normSq x)) :
    ∃ r : Quaternion ℤ, normSq r=2 ∧ red 2 (x*r)=0 := by
  let i : Quaternion ℤ := ⟨1,1,0,0⟩
  let j : Quaternion ℤ := ⟨1,0,1,0⟩
  let k : Quaternion ℤ := ⟨1,0,0,1⟩
  have ee : normSq (red 2 x)=0 := by rw [←red_norm]; exact h.intCast_zmod_two
  letI : DecidableEq (Quaternion (ZMod 2)) := (Quaternion.equivProd _).decidableEq
  have claim : ∀ w : Quaternion (ZMod 2), normSq w=0 →
      w*red 2 i=0 ∨ w*red 2 j=0 ∨ w*red 2 k=0 := by
    intro ⟨a,b,c,d⟩
    revert a b c d
    decide
  rcases claim _ ee with h|h|h
  · exact ⟨i,by decide, by simpa using h⟩
  · exact ⟨j,by decide, by simpa using h⟩
  · exact ⟨k,by decide, by simpa using h⟩

theorem find_generator {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (S : Set (Quaternion (ZMod p)))
    (hS : ∀ a ∈ S, ∀ b, a*b ∈ S)
    (hSc : ∀ (r : ZMod p) a, a ∈ S → r • a ∈ S)
    (hzero : ∀ a ∈ S, normSq a=0) (hne : ∃ a ∈ S, a≠0) :
    ∃ q : Quaternion ℤ, normSq q = p ∧ red p q ∈ S := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two ho
  have initial : ∃ m : ℕ, 0 < m ∧ m < p ∧ ∃ x : Quaternion ℤ, normSq x = (m:ℤ)*p ∧ red p x ∈ S := by
    obtain ⟨a,ha,ha0⟩ := hne
    let x := lift p a
    have hr : red p x = a := red_lift p a
    have hd : (p:ℤ) ∣ normSq x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [red_norm,hr,hzero _ ha])
    obtain ⟨v,hv⟩ := hd
    have hx : 0 < normSq x := (normSq_nonneg (a:=x)).lt_of_ne' (normSq_ne_zero.mpr
      (fun he => ha0 (by rw [←hr,he,map_zero])))
    have hpos : 0 < v := pos_of_mul_pos_right (hv ▸ hx) (by positivity : (0:ℤ) ≤ p)
    have hlt := norm_lift_lt hodd a
    change normSq x < (p:ℤ)^2 at hlt
    refine ⟨v.toNat,by omega,?_,x,?_,hr ▸ ha⟩
    · rw [hv,sq] at hlt
      have := lt_of_mul_lt_mul_left hlt (by positivity : (0:ℤ) ≤ p)
      omega
    · rw [Int.toNat_of_nonneg hpos.le,hv,mul_comm]
  obtain ⟨m,⟨hm0,hmp,x,hx,hxs⟩,minimal⟩ := Nat.findX initial
  by_cases hm1 : m=1
  · subst m; exact ⟨x,by simpa using hx,hxs⟩
  have hm : 1 < m := by omega
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hm0' : (0:ℤ) < m := by exact_mod_cast hm0
  have preserve {d : ℕ} (hd : 0 < d) (hdp : d < p) {r y : Quaternion ℤ}
      (hy : x*r = (d:ℤ) • y) : red p y ∈ S := by
    have hd0 : (d:ZMod p)≠0 := fun hh =>
      have hh' := (ZMod.natCast_eq_zero_iff _ _).mp hh
      (Nat.not_dvd_of_pos_of_lt hd hdp) hh'
    have hs := hS _ hxs (red p r)
    rw [←map_mul,hy,red_smul] at hs
    have := hSc ((d:ZMod p)⁻¹) _ hs
    simpa [smul_smul,hd0] using this
  exfalso
  by_cases he : Even m
  · obtain ⟨u,hu⟩ := he
    have hx2 : Even (normSq x) := by rw [hx]; exact (by exact_mod_cast (show Even m from ⟨u,hu⟩) : Even (m:ℤ)).mul_right _
    obtain ⟨r,hr,hr0⟩ := even_descent x hx2
    obtain ⟨y,hy⟩ := (div_iff 2 _).mp hr0
    have hnorm := congrArg normSq hy
    rw [map_mul,hx,hr,norm_smul] at hnorm
    have hu' : (m:ℤ)=u+u := by exact_mod_cast hu
    refine minimal u (by omega) ⟨by omega,by omega,y,?_,preserve (d:=2) (by decide) (by omega) hy⟩
    norm_num at hnorm
    nlinarith [congrArg (fun k:ℤ => k*p) hu']
  · have hmOdd := Nat.not_even_iff_odd.mp he
    letI : NeZero m := ⟨hm0.ne'⟩
    let r := lift m (red m x)
    have hr : red m r = red m x := red_lift m _
    have hm_norm : ((normSq x:ℤ):ZMod m)=0 := by simp [hx]
    have hd : (m:ℤ) ∣ normSq r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [red_norm,hr,←red_norm]; exact hm_norm)
    obtain ⟨u,hu⟩ := hd
    have hr0 : r≠0 := by
      intro hz
      have hz' : red m x=0 := by rw [←hr,hz,map_zero]
      obtain ⟨w,hw⟩ := (div_iff m x).mp hz'
      rw [hw,norm_smul] at hx
      have hdiv : (m:ℤ) ∣ p := ⟨normSq w,by
        apply mul_left_cancel₀ hm0'.ne' (b := (p:ℤ))
        nlinarith [hx]⟩
      have hdvd : m ∣ p := by exact_mod_cast hdiv
      rcases (Nat.dvd_prime hp).mp hdvd with ee|ee <;> omega
    have hupos : 0 < u := pos_of_mul_pos_right (hu ▸ (normSq_nonneg (a:=r)).lt_of_ne' (normSq_ne_zero.mpr hr0)) hm0'.le
    have hless := norm_lift_lt hmOdd (red m x)
    change normSq r < (m:ℤ)^2 at hless
    rw [hu,sq] at hless
    have huLt := lt_of_mul_lt_mul_left hless hm0'.le
    have hz : red m (x*star r)=0 := by
      rw [map_mul,red_star,hr,self_mul_star,←red_norm,hm_norm,coe_zero]
    obtain ⟨y,hy⟩ := (div_iff m _).mp hz
    have hnorm := congrArg normSq hy
    rw [map_mul,normSq_star,norm_smul,hx,hu] at hnorm
    refine minimal u.toNat (by omega) ⟨by omega,by omega,y,?_,preserve hm0 hmp hy⟩
    rw [Int.toNat_of_nonneg hupos.le]
    apply mul_left_cancel₀ (pow_ne_zero 2 hm0'.ne') (b := normSq y)
    linear_combination -hnorm


end TunnellQuaternion

end

section

namespace TunnellEigenlines

open Matrix

abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

def vec {p : ℕ} : Option (ZMod p) → Fin 2 → ZMod p
  | none => ![0, 1]
  | some r => ![1, r]

def invariant {p : ℕ} (W : Mat p) : Option (ZMod p) → Prop
  | none => W 0 1 = 0
  | some r => W 1 0 + W 1 1 * r = r * (W 0 0 + W 0 1 * r)

instance {p : ℕ} [NeZero p] (W : Mat p) (l : Option (ZMod p)) : Decidable (invariant W l) := by
  cases l <;> unfold invariant <;> infer_instance

theorem invariant_iff {p : ℕ} (W : Mat p) (l : Option (ZMod p)) : invariant W l ↔
    ∃ k : ZMod p, W.mulVec (vec l) = k • vec l := by
  cases l with
  | none =>
    constructor
    · intro h
      refine ⟨W 1 1, ?_⟩
      ext i
      fin_cases i <;> simp_all [vec, invariant, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    · rintro ⟨k, h⟩
      simpa [vec, invariant, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] using congrFun h 0
  | some r =>
    constructor
    · intro h
      refine ⟨W 0 0 + W 0 1 * r, ?_⟩
      ext i
      fin_cases i <;> simp_all [vec, invariant, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail, mul_comm]
    · rintro ⟨k, h⟩
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [vec, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] at h0 h1
      rw [← h0] at h1
      simpa [invariant, mul_comm] using h1

theorem card_invariant {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (W : Mat p)
    (ht : W.trace = 0) :
    ((Finset.univ.filter (invariant W)).card : ℤ) =
      if W = 0 then (p : ℤ) + 1 else 1 + quadraticChar (ZMod p) (-W.det) := by
  classical
  have hc : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h)
  by_cases hW : W = 0
  · subst W
    have hall : (Finset.univ.filter (invariant (0 : Mat p))) = Finset.univ := by
      ext l
      cases l <;> simp [invariant]
    simp [hall, ZMod.card]
  rw [if_neg hW]
  have hd : W 1 1 = -W 0 0 := by
    rw [Matrix.trace_fin_two] at ht
    linear_combination ht
  have hdet : -W.det = (W 0 0)^2 + W 0 1 * W 1 0 := by
    rw [Matrix.det_fin_two, hd]
    ring
  by_cases hb : W 0 1 = 0
  · rw [hdet, hb, zero_mul, add_zero]
    by_cases ha : W 0 0 = 0
    · have hc' : W 1 0 ≠ 0 := by
        intro h
        apply hW
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all
      have heq : Finset.univ.filter (invariant W) = {none} := by
        ext l
        cases l <;> simp [invariant, hb, hd, ha, hc']
      simp [heq, ha]
    · have hden := mul_ne_zero h2 ha
      set r : ZMod p := W 1 0 / (2 * W 0 0) with hr
      have hi (s : ZMod p) : invariant W (some s) ↔ s = r := by
        change W 1 0 + W 1 1*s = s*(W 0 0 + W 0 1*s) ↔ _
        rw [hd, hb, zero_mul, add_zero, hr, eq_div_iff hden]
        constructor <;> intro h <;> linear_combination -h
      have heq : Finset.univ.filter (invariant W) = {none, some r} := by
        ext l
        cases l with
        | none => simp [invariant,hb]
        | some s => simpa using hi s
      simp [heq, quadraticChar_sq_one' ha]
  · have hi (r : ZMod p) : invariant W (some r) ↔ (W 0 1*r+W 0 0)^2 = -W.det := by
      change W 1 0 + W 1 1*r = r*(W 0 0 + W 0 1*r) ↔ _
      rw [hd,hdet]
      constructor
      · intro h
        linear_combination -W 0 1*h
      · intro h
        have e : W 0 1*(W 1 0 + -W 0 0*r-r*(W 0 0 + W 0 1*r))=0 := by
          linear_combination -h
        exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hb)
    have hcard : (Finset.univ.filter (invariant W)).card =
        {x : ZMod p | x^2 = -W.det}.toFinset.card := by
      apply Finset.card_nbij' (fun l => W 0 1*l.getD 0 + W 0 0)
        (fun s => some ((s-W 0 0)/W 0 1))
      · intro l hl
        cases l with
        | none => simp [invariant,hb] at hl
        | some r => simpa using (hi r).mp (Finset.mem_filter.mp hl).2
      · intro s hs
        have hs' : s^2 = -W.det := by simpa using hs
        apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hi _).mpr ?_⟩
        have h : W 0 1*((s-W 0 0)/W 0 1)+W 0 0=s := by field_simp; ring
        rw [h, hs']
      · intro l hl
        cases l with
        | none => simp [invariant,hb] at hl
        | some r => simp [hb]
      · intro s _
        change W 0 1*((s-W 0 0)/W 0 1)+W 0 0=s
        field_simp
        ring
    rw [hcard, quadraticChar_card_sqrts hc, add_comm]

end TunnellEigenlines

end

section

/- Norm-prime right divisors parameterized by the projective line at an odd prime. -/

namespace TunnellQuaternion

open Matrix Quaternion

variable {p : ℕ} [Fact p.Prime]

structure Model (p : ℕ) where
  f : Quaternion (ZMod p) ≃+* M2 (ZMod p)
  det (x) : (f x).det=normSq x
  trace (x) : (f x).trace=2*x.re
  bar (x) : f (star x) = (f x).adjugate
  smul (t : ZMod p) (x) : f (t • x)=t • f x

noncomputable def localModel (hp : p≠2) : Model p := Classical.choice <| by
  classical
  obtain ⟨a,b,hab,h2⟩ := exists_splitting p hp
  refine ⟨?_⟩
  exact ⟨RingEquiv.ofBijective (splitHom a b hab) (split_iso a b hab h2),split_det a b hab,
    split_trace a b hab,split_star a b hab,fun t x => by
      change matrixOf a b (t • x) = t • matrixOf a b x
      ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring⟩

variable (M : Model p)

def residue : Quaternion ℤ →+* M2 (ZMod p) := M.f.toRingHom.comp (red p)

lemma residue_zero (x : Quaternion ℤ) : residue M x = 0 ↔ red p x = 0 :=
  M.f.map_eq_zero_iff

lemma residue_star (x : Quaternion ℤ) : residue M (star x) = (residue M x).adjugate := by
  change M.f (red p (star x)) = _
  rw [red_star,M.bar]
  rfl

lemma residue_det (x : Quaternion ℤ) : (residue M x).det = (normSq x : ℤ) :=
  (M.det _).trans (red_norm p x).symm

lemma norm_prime_nonzero {x : Quaternion ℤ} (hx : normSq x = p) : residue M x ≠ 0 := by
  intro h
  obtain ⟨v,hv⟩ := (div_iff p x).mp ((residue_zero M x).mp h)
  have pp := Fact.out (p:=p.Prime)
  have hh := congrArg normSq hv
  rw [hx,norm_smul,pow_two,mul_assoc] at hh
  have eq := mul_left_cancel₀ (by exact_mod_cast pp.ne_zero : (p:ℤ)≠0)
    (show (p:ℤ)*1=p*((p:ℤ)*normSq v) by simpa using hh)
  have hd : (p:ℤ) ∣ 1 := ⟨_,eq⟩
  have hdn : p ∣ 1 := by exact_mod_cast hd
  exact pp.not_dvd_one hdn

lemma exists_at_line (hp : p≠2) (l : Option (ZMod p)) :
    ∃ x : Quaternion ℤ, normSq x = p ∧ inLine l (residue M x) := by
  let S := {a : Quaternion (ZMod p) | inLine l (M.f a)}
  apply find_generator Fact.out hp S
  · intro a ha b; change inLine l (M.f (a*b)); rw [map_mul]; exact line_mul ha _
  · intro r a ha; change inLine l (M.f (r • a)); rw [M.smul]; exact line_smul ha _
  · intro a ha; rw [←M.det]; exact det_line ha
  · let B : M2 (ZMod p) := vecMulVec (direction l) ![1,0]
    refine ⟨M.f.symm B,?_,?_⟩
    · change inLine l (M.f (M.f.symm B))
      rw [M.f.apply_symm_apply]
      cases l <;> intro j <;> fin_cases j <;> simp [B,vecMulVec,direction]
    · intro h
      have := congrArg M.f h
      rw [M.f.apply_symm_apply,map_zero] at this
      cases l with
      | none => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 1 0) this
      | some r => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 0 0) this

lemma scalar_cancel (d : ℤ) (hd : d≠0) {x y : Quaternion ℤ} (h : d • x = d • y) : x=y := by
  apply QuaternionAlgebra.ext
  all_goals
    first
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.re) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imI) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imJ) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imK) h)

lemma divide_left {q w : Quaternion ℤ} (hq : normSq q=p) {l : Option (ZMod p)}
    (hl : inLine l (residue M q)) (hw : inLine l (residue M w)) :
    ∃ x, w=q*x := by
  have hz := (adj_mul_zero_iff (norm_prime_nonzero M hq) hl (residue M w)).mpr hw
  rw [←residue_star,←map_mul,residue_zero] at hz
  obtain ⟨x,hx⟩ := (div_iff p _).mp hz
  refine ⟨x,?_⟩
  apply scalar_cancel (p:ℤ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have he := congrArg (q*·) hx
  simpa only [←mul_assoc,self_mul_star,hq,coe_mul_eq_smul,Algebra.mul_smul_comm] using he

lemma same_line_iff {q w : Quaternion ℤ} (hq : normSq q=p) (hw : normSq w=p)
    {l : Option (ZMod p)} (hl : inLine l (residue M q)) :
    inLine l (residue M w) ↔ ∃ u : Quaternion ℤ, normSq u=1 ∧ w=q*u := by
  constructor
  · intro hh
    obtain ⟨u,hu⟩ := divide_left M hq hl hh
    have h := hw
    rw [hu,map_mul,hq] at h
    refine ⟨u,?_,hu⟩
    apply mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero : (p:ℤ)≠0)
    simpa using h
  · rintro ⟨u,_,rfl⟩; rw [map_mul]; exact line_mul hl _

lemma invariant_criterion {l : Option (ZMod p)} {A : M2 (ZMod p)} (hn : A ≠ 0) (hl : inLine l A)
    (W : M2 (ZMod p)) : A.adjugate*W*A=0 ↔ TunnellEigenlines.invariant W l := by
  rw [mul_assoc,adj_mul_zero_iff hn hl]
  obtain ⟨i,hi⟩ : ∃ i, rowOf l A i ≠ 0 := by
    by_contra! hh
    have hr : rowOf l A=0 := funext hh
    have h := line_factored hl
    rw [hr,vecMulVec_zero] at h
    exact hn h.symm
  cases l with
  | none =>
    change ∀ j, A 0 j=0 at hl
    change A 1 i≠0 at hi
    change (∀ j, (W*A) 0 j=0) ↔ W 0 1=0
    simp only [Matrix.mul_apply,Fin.sum_univ_two,hl,mul_zero,zero_add]
    exact ⟨fun h => (mul_eq_zero.mp (h i)).resolve_right hi,by rintro h j; simp [h]⟩
  | some a =>
    change ∀ j, A 1 j=a*A 0 j at hl
    change A 0 i≠0 at hi
    change (∀ j, (W*A) 1 j = a*(W*A) 0 j) ↔ W 1 0+W 1 1*a=a*(W 0 0+W 0 1*a)
    simp only [Matrix.mul_apply,Fin.sum_univ_two,hl,←mul_assoc,←add_mul]
    exact ⟨fun h => mul_right_cancel₀ hi (by simpa [mul_assoc] using h i),
      fun h j => by rw [h,mul_assoc]⟩

end TunnellQuaternion

end

section

/- Eight integral quaternions represent each projective line at an odd prime. -/

namespace TunnellQuaternion

open Finset Quaternion

variable {p : ℕ} [Fact p.Prime] (M : Model p)

lemma unique_class {q : QInt} (hq : normSq q=p) : ∃! l, inLine l (residue M q) := by
  apply line_unique _ (norm_prime_nonzero M hq)
  rw [residue_det,hq]
  simp

noncomputable def classOf (q : QInt) : Option (ZMod p) :=
  if h : normSq q = p then (unique_class M h).exists.choose else none

lemma class_eq_iff {q : QInt} (hq : normSq q=p) (l : Option (ZMod p)) :
    classOf M q=l ↔ inLine l (residue M q) := by
  rw [classOf,dif_pos hq]
  have h := (unique_class M hq).exists.choose_spec
  constructor
  · rintro rfl
    exact h
  · exact fun h' => (unique_class M hq).unique h h'

lemma quatShell_one_card : (quatShell 1).card = 8 := by decide

lemma fiber_class_card (hp : p≠2) (l : Option (ZMod p)) :
    ((quatShell p).filter (fun q => classOf M q = l)).card = 8 := by
  classical
  obtain ⟨q,hq,hl⟩ := exists_at_line M hp l
  rw [←quatShell_one_card]
  symm
  apply card_nbij (fun u => q*u)
  · intro u hu
    have hu' := mem_quatShell.mp hu
    have hqu : normSq (q*u)=p := by rw [map_mul,hq,hu']; simp
    refine mem_filter.mpr ⟨mem_quatShell.mpr hqu,(class_eq_iff M hqu l).mpr ?_⟩
    rw [map_mul]
    exact line_mul hl _
  · intro u hu v hv h
    apply scalar_cancel (p:ℤ) (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
    have he := congrArg (star q * ·) h
    simpa only [←mul_assoc,star_mul_self,hq,coe_mul_eq_smul] using he
  · intro w hw
    obtain ⟨hn,he⟩ := mem_filter.mp hw
    have hn' := mem_quatShell.mp hn
    obtain ⟨u,hu,hw⟩ := (same_line_iff M hq hn' hl).mp ((class_eq_iff M hn' l).mp he)
    exact ⟨u,mem_quatShell.mpr hu,hw.symm⟩

lemma card_class_mem (hp : p≠2) (L : Finset (Option (ZMod p))) :
    ((quatShell p).filter (fun q => classOf M q ∈ L)).card = 8*L.card := by
  classical
  have h := Finset.sum_fiberwise_eq_sum_filter (quatShell p) L (classOf M) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simpa [fiber_class_card M hp,mul_comm] using h.symm

end TunnellQuaternion

end

section

/- The odd-prime recurrence for the number of representations by four squares. -/

namespace TunnellQuaternion

open Finset Quaternion
open scoped Classical

noncomputable section

lemma quat_left_cancel {q u v : QInt} (hq : normSq q≠0) (h : q*u=q*v) : u=v := by
  apply scalar_cancel (normSq q) hq
  have he := congrArg (star q * ·) h
  simpa only [←mul_assoc, star_mul_self,coe_mul_eq_smul] using he

lemma count_left_factors {α : Type*} [DecidableEq α] (D : Finset α) (q : α→QInt) {d : ℕ}
    (hd : d≠0) (hq : ∀ a ∈ D, normSq (q a)=d) (n : ℕ) :
    D.card*(quatShell n).card = ∑ w ∈ quatShell (d*n),
      (D.filter (fun a => ∃ u : QInt, w=q a*u)).card := by
  classical
  let S := D ×ˢ quatShell n
  let f (a : α × QInt) := q a.1 * a.2
  have h : (S:Set _).MapsTo f (quatShell (d*n)) := by
    rintro ⟨a,u⟩ h
    obtain ⟨ha,hu⟩ := mem_product.mp h
    exact mem_quatShell.mpr (by simp [f,hq a ha,mem_quatShell.mp hu])
  rw [←card_product,card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro w hw
  apply card_nbij Prod.fst
  · rintro ⟨a,u⟩ h
    obtain ⟨hu,hf⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_product.mp hu).1,u,hf.symm⟩
  · rintro ⟨a,u⟩ hu ⟨b,v⟩ hv he
    change a=b at he
    subst b
    obtain ⟨hau,hw'⟩ := mem_filter.mp hu
    have ha := (mem_product.mp hau).1
    exact Prod.ext rfl (quat_left_cancel (by rw [hq a ha]; exact_mod_cast hd) (hw'.trans (mem_filter.mp hv).2.symm))
  · intro a ha
    obtain ⟨ha',u,rfl⟩ := mem_filter.mp ha
    have hw' := mem_quatShell.mp hw
    rw [map_mul,hq a ha',Nat.cast_mul] at hw'
    have hu := mul_left_cancel₀ (by exact_mod_cast hd : (d:ℤ)≠0) hw'
    exact ⟨(a,u),mem_filter.mpr ⟨mem_product.mpr ⟨ha',mem_quatShell.mpr hu⟩,rfl⟩,rfl⟩

lemma quatShell_prime_card {p : ℕ} [Fact p.Prime] (hp : p≠2) : (quatShell p).card=8*(p+1) := by
  simpa using card_class_mem (localModel hp) hp univ

lemma odd_factors_card {p : ℕ} [Fact p.Prime] (hp : p≠2) (n : ℕ) (w : QInt)
    (hw : w∈quatShell (p*n)) :
    ((quatShell p).filter (fun q => ∃ u : QInt, w=q*u)).card =
      if red p w=0 then 8*(p+1) else 8 := by
  classical
  let M := localModel hp
  have hdet : (residue M w).det=0 := by
    rw [residue_det,mem_quatShell.mp hw]
    simp
  split_ifs with h
  · have hw0 := (residue_zero M w).mpr h
    have hall : ∀ q ∈ quatShell p, ∃ u : QInt, w=q*u := by
      intro q hq
      have hqn := mem_quatShell.mp hq
      apply divide_left M hqn ((class_eq_iff M hqn _).mp rfl)
      rw [hw0]
      cases classOf M q <;> simp [inLine]
    simpa [filter_eq_self.mpr hall] using quatShell_prime_card hp
  · obtain ⟨l,hl,hu⟩ := line_unique _ (fun he => h ((residue_zero M w).mp he)) hdet
    rw [←fiber_class_card M hp l]
    congr 1
    apply filter_congr
    intro q hq
    have hqn := mem_quatShell.mp hq
    constructor
    · rintro ⟨u,rfl⟩
      apply hu
      rw [map_mul]
      exact line_mul ((class_eq_iff M hqn _).mp rfl) _
    · intro hq'
      exact divide_left M hqn ((class_eq_iff M hqn l).mp hq') hl

lemma imprimitive_quat_card {p : ℕ} (hp : p≠0) (n : ℕ) :
    ((quatShell (p*n)).filter (fun w => red p w=0)).card =
      if p∣n then (quatShell (n/p)).card else 0 := by
  classical
  split_ifs with h
  · symm
    apply card_nbij (fun u => (p:ℤ) • u)
    · intro u hu
      apply mem_filter.mpr ⟨mem_quatShell.mpr ?_,by rw [red_smul]; simp⟩
      rw [norm_smul,mem_quatShell.mp hu,pow_two,mul_assoc,←Nat.cast_mul, Nat.mul_div_cancel' h]
      simp
    · intro u _ v _ huv
      exact scalar_cancel p (by exact_mod_cast hp) huv
    · intro w hw
      obtain ⟨hn,hred⟩ := mem_filter.mp hw
      obtain ⟨u,rfl⟩ := (div_iff p w).mp hred
      refine ⟨u, mem_quatShell.mpr ?_,rfl⟩
      have hh := mem_quatShell.mp hn
      rw [norm_smul,Nat.cast_mul,←Nat.mul_div_cancel' h] at hh
      simp only [Nat.cast_mul] at hh
      apply mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hp : (p:ℤ)≠0))
      simpa [pow_two,mul_assoc] using hh
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hn,hred⟩ := mem_filter.mp hw
    obtain ⟨u,rfl⟩ := (div_iff p w).mp hred
    have hh := mem_quatShell.mp hn
    rw [norm_smul,pow_two,mul_assoc,Nat.cast_mul] at hh
    have e := mul_left_cancel₀ (by exact_mod_cast hp : (p:ℤ)≠0) hh
    exact h (by exact_mod_cast (show (p:ℤ)∣(n:ℤ) from ⟨_, e.symm⟩))

theorem quatShell_odd_recurrence {p : ℕ} [Fact p.Prime] (hp : p≠2) (n : ℕ) :
    (p+1)*(quatShell n).card = (quatShell (p*n)).card +
      (if p∣n then p*(quatShell (n/p)).card else 0) := by
  classical
  have h := count_left_factors (quatShell p) id (Fact.out:p.Prime).ne_zero (fun q hq => mem_quatShell.mp hq) n
  change _ = ∑ w ∈ quatShell (p*n), ((quatShell p).filter (fun q => ∃ u : QInt, w=q*u)).card at h
  rw [sum_congr rfl (odd_factors_card hp n),quatShell_prime_card hp] at h
  have split (w : QInt) : (if red p w=0 then 8*(p+1) else 8) = 8 + (if red p w=0 then 8*p else 0) := by
    split_ifs <;> omega
  simp_rw [split] at h
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,imprimitive_quat_card (Fact.out:p.Prime).ne_zero] at h
  simp only [nsmul_eq_mul] at h
  split_ifs at h ⊢ <;> nlinarith

end
end TunnellQuaternion

end

section

/- The dyadic recurrence for four squares, by counting the three norm-two left factors. -/

namespace TunnellQuaternion

open Finset Quaternion

def dyadic (i : Fin 3) : QInt := ![⟨1,1,0,0⟩,⟨1,0,1,0⟩,⟨1,0,0,1⟩] i

lemma norm_dyadic (i : Fin 3) : normSq (dyadic i)=2 := by fin_cases i <;> decide

lemma dyadic_dvd_iff (i : Fin 3) (w : QInt) :
    (∃ u : QInt, w=dyadic i*u) ↔ red 2 (star (dyadic i)*w)=0 := by
  rw [div_iff]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,by rw [←mul_assoc,star_mul_self,norm_dyadic,coe_mul_eq_smul]; rfl⟩
  · rintro ⟨u,hu⟩
    refine ⟨u,scalar_cancel 2 (by decide) ?_⟩
    have hh := congrArg (dyadic i * ·) hu
    simpa only [←mul_assoc,self_mul_star,norm_dyadic,coe_mul_eq_smul,Algebra.mul_smul_comm, Nat.cast_ofNat] using hh

def reduceFour (w : Quaternion (ZMod 4)) : Quaternion (ZMod 2) :=
  let f := ZMod.castHom (by decide : 2∣4) (ZMod 2)
  ⟨f w.re,f w.imI,f w.imJ,f w.imK⟩

lemma reduceFour_red (w : QInt) : reduceFour (red 4 w)=red 2 w := by
  change reduceFour (redFun 4 w)=redFun 2 w
  apply QuaternionAlgebra.ext <;> simp [reduceFour,redFun]

instance finiteQuatDecEq {n : ℕ} : DecidableEq (Quaternion (ZMod n)) :=
  (Quaternion.equivProd _).decidableEq

def dyadicCount (w : Quaternion (ZMod 4)) : ℕ :=
  (univ.filter (fun i : Fin 3 => red 2 (star (dyadic i))*reduceFour w=0)).card

lemma dyadic_table (w : Quaternion (ZMod 4)) :
    (normSq w=0 → dyadicCount w=3) ∧ (normSq w=2 → dyadicCount w=1) := by
  obtain ⟨a,b,c,d⟩ := w
  revert a b c d
  decide

open scoped Classical in
theorem quatShell_two_recurrence (n : ℕ) :
    (quatShell (2*n)).card = if Even n then (quatShell n).card else 3*(quatShell n).card := by
  classical
  have h := count_left_factors (univ : Finset (Fin 3)) dyadic (d:=2) (by decide)
    (fun i _ => norm_dyadic i) n
  simp only [card_univ,Fintype.card_fin] at h
  have hf (w : QInt) (hw : w∈quatShell (2*n)) :
      (univ.filter (fun i : Fin 3 => ∃ u : QInt, w=dyadic i*u)).card = if Even n then 3 else 1 := by
    have hq := dyadic_table (red 4 w)
    rw [←red_norm,mem_quatShell.mp hw] at hq
    have heq : (univ.filter (fun i : Fin 3 => ∃ u : QInt, w=dyadic i*u)).card = dyadicCount (red 4 w) := by
      unfold dyadicCount
      congr 1
      apply filter_congr
      intro i _
      rw [dyadic_dvd_iff,map_mul,reduceFour_red]
    rw [heq]
    split_ifs with he
    · apply hq.1
      rcases he with ⟨t,ht⟩
      rw [ht]
      push_cast
      have hz : (4:ZMod 4)=0 := by decide
      linear_combination (t:ZMod 4)*hz
    · apply hq.2
      obtain ⟨t,ht⟩ := Nat.not_even_iff_odd.mp he
      rw [ht]
      push_cast
      have hz : (4:ZMod 4)=0 := by decide
      linear_combination (t:ZMod 4)*hz
  rw [sum_congr rfl hf,sum_const] at h
  split_ifs at h ⊢ <;> simp_all <;> omega

end TunnellQuaternion

end

section

/- Jacobi's four-square theorem, obtained from the quaternion counts at every prime. -/

namespace TunnellQuaternion

open Finset Quaternion
open scoped Pointwise

def divisorWeight (d : ℕ) : ℕ := if 4∣d then 0 else d

def fourDivSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, divisorWeight d

lemma divisorWeight_mul {a b : ℕ} (h : a.Coprime b) :
    divisorWeight (a*b) = divisorWeight a*divisorWeight b := by
  have hodd : ¬(2∣a ∧ 2∣b) := by
    rintro ⟨ha,hb⟩
    have hc := Nat.dvd_gcd ha hb
    rw [h.gcd_eq_one] at hc
    omega
  have hd : 4∣a*b ↔ 4∣a ∨ 4∣b := by
    simp only [Nat.dvd_iff_mod_eq_zero] at hodd ⊢
    rw [Nat.mul_mod]
    have ha := Nat.mod_lt a (by decide : 0<4)
    have hb := Nat.mod_lt b (by decide : 0<4)
    interval_cases ha' : a%4 <;> interval_cases hb' : b%4 <;> omega
  unfold divisorWeight
  simp only [hd]
  split_ifs <;> simp_all

lemma fourDivSum_mul {a b : ℕ} (h : a.Coprime b) :
    fourDivSum (a*b) = fourDivSum a * fourDivSum b := by
  unfold fourDivSum
  rw [Nat.divisors_mul,Finset.mul_def,Finset.sum_image h.mul_injOn_divisors]
  calc
    _ = ∑ v ∈ a.divisors ×ˢ b.divisors, divisorWeight v.1 * divisorWeight v.2 := by
      apply sum_congr rfl
      intro v hv
      obtain ⟨hm,hn⟩ := mem_product.mp hv
      exact divisorWeight_mul ((h.coprime_dvd_left (Nat.mem_divisors.mp hm).1).coprime_dvd_right (Nat.mem_divisors.mp hn).1)
    _ = _ := by rw [sum_product]; simp only [←mul_sum,←sum_mul]

lemma oddDivSum_pow {p : ℕ} (h : p.Prime) (hp : p≠2) (r : ℕ) :
    fourDivSum (p^r) = ∑ i ∈ range (r+1), p^i := by
  rw [fourDivSum,Nat.sum_divisors_prime_pow h]
  apply sum_congr rfl
  intro i _
  apply if_neg
  intro hd
  have he := dvd_trans (by decide : 2∣4) hd
  exact (Nat.not_even_iff_odd.mpr ((h.odd_of_ne_two hp).pow (n:=i))) (even_iff_two_dvd.mpr he)

lemma evenDivSum_pow {r : ℕ} (hr : 0<r) : fourDivSum (2^r)=3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [fourDivSum,Nat.sum_divisors_prime_pow Nat.prime_two]
  clear hr
  induction r with
  | zero => decide
  | succ r ih =>
    rw [sum_range_succ,ih]
    have hd : 4∣2^(r+2) := by rw [pow_add]; exact dvd_mul_left _ _
    simp [divisorWeight,hd]

lemma quatShell_odd_pow_mul {p : ℕ} (h : p.Prime) (hp : p≠2) (m : ℕ) (hm : ¬p∣m) (r : ℕ) :
    (quatShell (p^r*m)).card = (∑ i ∈ range (r+1),p^i) * (quatShell m).card := by
  let : Fact p.Prime := ⟨h⟩
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hh := quatShell_odd_recurrence hp m
    simpa [sum_range_succ,hm,Nat.add_comm] using hh.symm
  | more r hr hr' =>
    have hd : p∣p^(r+1)*m := by rw [pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hdiv : p^(r+1)*m/p=p^r*m := by
      rw [pow_succ',mul_assoc,Nat.mul_div_cancel_left _ h.pos]
    have hh := quatShell_odd_recurrence hp (p^(r+1)*m)
    rw [if_pos hd,hdiv,hr,hr'] at hh
    have he : p*(p^(r+1)*m)=p^(r+2)*m := by rw [pow_succ' p (r+1),mul_assoc]
    rw [he] at hh
    simp only [sum_range_succ, pow_succ] at hh ⊢
    nlinarith

lemma quatShell_two_pow_mul (m : ℕ) (hm : ¬2∣m) {r : ℕ} (hr : 0<r) :
    (quatShell (2^r*m)).card = 3*(quatShell m).card := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  clear hr
  induction r with
  | zero => simpa [even_iff_two_dvd,hm] using quatShell_two_recurrence m
  | succ r ih =>
    have he : Even (2^(r+1)*m) := even_two.pow_of_ne_zero (by omega) |>.mul_right _
    rw [pow_succ' 2 (r+1),mul_assoc,quatShell_two_recurrence,if_pos he,ih]

theorem quatShell_card_divisors {n : ℕ} (hn : n≠0) :
    (quatShell n).card = 8 * ∑ d ∈ n.divisors with ¬4∣d, d := by
  suffices h : ∀ m : ℕ, m≠0 → (quatShell m).card = 8*fourDivSum m by
    rw [h n hn,fourDivSum,sum_filter]
    simp [divisorWeight]
  apply Nat.recOnPrimePow
  · simp
  · intro _
    simpa [fourDivSum,divisorWeight] using quatShell_one_card
  · intro m p r h hm hr ih hne
    have hm0 : m≠0 := by rintro rfl; simp at hm
    rw [fourDivSum_mul ((h.coprime_iff_not_dvd.mpr hm).pow_left r)]
    by_cases hp : p=2
    · subst p
      rw [quatShell_two_pow_mul m hm hr,evenDivSum_pow hr,ih hm0]
      ring
    · rw [quatShell_odd_pow_mul h hp m hm r,oddDivSum_pow h hp r,ih hm0]
      ring

end TunnellQuaternion

end

section

/- The fourth power of the Jacobi theta series as a difference of two weight-two Eisenstein series. -/

namespace TunnellQuaternion

open Finset Quaternion Complex Real
open scoped ArithmeticFunction.sigma

noncomputable section

def qHalf (τ : ℂ) : ℂ := Complex.exp (π*I*τ)

def quatShellEquiv : (Σ n : ℕ, ↥(quatShell n)) ≃ QInt where
  toFun v := v.2.val
  invFun w := ⟨(normSq w).toNat,w,mem_quatShell.mpr (Int.toNat_of_nonneg (normSq_nonneg (a:=w))).symm⟩
  left_inv := by
    rintro ⟨n,w,hw⟩
    obtain rfl : n=(normSq w).toNat := by rw [mem_quatShell.mp hw]; simp
    rfl
  right_inv _ := rfl

private lemma hasSum_mul_prod {α β : Type*} {f : α→ℂ} {g : β→ℂ} {x y : ℂ}
    (hf : HasSum f x) (hg : HasSum g y) : HasSum (fun v : α×β => f v.1*g v.2) (x*y) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.norm hg.summable.norm)

lemma theta_four_shell (τ : UpperHalfPlane) : HasSum (fun n : ℕ => ((quatShell n).card:ℂ)*(qHalf τ)^n)
    (jacobiTheta (τ:ℂ)^4) := by
  classical
  let g (k : ℤ) := Complex.exp (π*I*(k:ℂ)^2*(τ:ℂ))
  have hθ : HasSum g (jacobiTheta (τ:ℂ)) := by
    have h := hasSum_jacobiTheta₂_term 0 τ.im_pos
    simpa [g,jacobiTheta₂_term,←jacobiTheta_eq_jacobiTheta₂] using h
  have h2 := hasSum_mul_prod hθ hθ
  have h3 := hasSum_mul_prod hθ h2
  have h4 := hasSum_mul_prod hθ h3
  let F (q : QInt) := g q.re*(g q.imI*(g q.imJ*g q.imK))
  have hq : HasSum F (jacobiTheta τ*(jacobiTheta τ*(jacobiTheta τ*jacobiTheta τ))) :=
    coordsEquiv.hasSum_iff.mpr h4
  have hs : HasSum (F ∘ quatShellEquiv) (jacobiTheta τ*(jacobiTheta τ*(jacobiTheta τ*jacobiTheta τ))) := quatShellEquiv.hasSum_iff.mpr hq
  rw [show jacobiTheta (τ:ℂ)^4=jacobiTheta τ*(jacobiTheta τ*(jacobiTheta τ*jacobiTheta τ)) by ring]
  apply hs.sigma
  intro n
  have hc (v : ↥(quatShell n)) :
      (g v.val.re * (g v.val.imI * (g v.val.imJ*g v.val.imK))) = qHalf τ^n := by
    have hv := mem_quatShell.mp v.property
    rw [normSq_def'] at hv
    have hv' : (v.val.re:ℂ)^2+(v.val.imI:ℂ)^2+(v.val.imJ:ℂ)^2+(v.val.imK:ℂ)^2=(n:ℂ) := by exact_mod_cast hv
    simp only [g,qHalf,←Complex.exp_add,←Complex.exp_nat_mul]
    congr 1
    linear_combination (π:ℂ)*I*(τ:ℂ)*hv'
  change HasSum (fun v : ↥(quatShell n) => g v.val.re*(g v.val.imI*(g v.val.imJ*g v.val.imK))) _
  simp_rw [hc]
  simpa using hasSum_fintype (fun _ : ↥(quatShell n) => qHalf τ^n)

lemma fourDivSum_split {n : ℕ} (hn : n≠0) :
    fourDivSum n + (if 4∣n then 4*σ 1 (n/4) else 0) = σ 1 n := by
  classical
  simp only [ArithmeticFunction.sigma_one_apply]
  have first : fourDivSum n = ∑ d ∈ n.divisors with ¬4∣d, d := by
    simp [fourDivSum,sum_filter,divisorWeight]
  have second : (∑ d ∈ n.divisors with 4∣d, d) = if 4∣n then 4*∑ d ∈ (n/4).divisors, d else 0 := by
    split_ifs with h
    · rw [mul_sum]
      symm
      apply sum_nbij' (fun d => 4*d) (fun t => t/4)
      · intro d hd
        apply mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn⟩,dvd_mul_right _ _⟩
        rw [←Nat.mul_div_cancel' h]
        exact Nat.mul_dvd_mul_left 4 (Nat.mem_divisors.mp hd).1
      · intro t ht
        obtain ⟨htn,hd⟩ := mem_filter.mp ht
        obtain ⟨s,rfl⟩ := hd
        obtain ⟨u,rfl⟩ := (Nat.mem_divisors.mp htn).1
        simp only [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<4), Nat.mem_divisors]
        exact ⟨dvd_mul_right _ _,by intro hz; simp_all⟩
      · intro _ _; simp
      · intro t ht; exact Nat.mul_div_cancel' (mem_filter.mp ht).2
      · intro _ _; rfl
    · apply sum_eq_zero
      intro d hd
      exact (h (dvd_trans (mem_filter.mp hd).2 (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)).elim
  rw [first,←second,add_comm,sum_filter_add_sum_filter_not]

def eCoeff (n : ℕ) : ℂ := if n=0 then 1 else -24*(σ 1 n:ℂ)

def sieve (d : ℕ) (f : ℕ→ℂ) (n : ℕ) : ℂ := if d∣n then f (n/d) else 0

lemma dilated_hasSum {q z : ℂ} {c : ℕ → ℂ} {d : ℕ} (hd : 0<d)
    (h : HasSum (fun n => c n*(q^d)^n) z) :
    HasSum (fun n => sieve d c n*q^n) z := by
  let g (n : ℕ) := d*n
  have hi : Function.Injective g := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  apply (hi.hasSum_iff (fun n hn => ?_)).mp
  · simpa [Function.comp_def,g,sieve,Nat.mul_div_cancel_left _ hd,pow_mul] using h
  · have hne : ¬d∣n := fun ⟨a,ha⟩ => hn ⟨a,ha.symm⟩
    simp [sieve,hne]

lemma theta_four_coeff (n : ℕ) : 3*((quatShell n).card:ℂ) = 4*sieve 4 eCoeff n - eCoeff n := by
  by_cases hn : n=0
  · subst n
    have h : (quatShell 0).card=1 := by decide
    norm_num [h,sieve,eCoeff]
  have hs := fourDivSum_split hn
  have hc : (quatShell n).card=8*fourDivSum n := by
    rw [quatShell_card_divisors hn,fourDivSum,sum_filter]
    simp [divisorWeight]
  rw [hc]
  by_cases hd : 4∣n
  · have hn' : n/4≠0 := by obtain ⟨k,rfl⟩:=hd; simp_all
    rw [if_pos hd] at hs
    simp only [sieve,hd,if_true,eCoeff,if_neg hn',if_neg hn,Nat.cast_mul,Nat.cast_ofNat]
    have h : (fourDivSum n:ℂ)+4*(σ 1 (n/4):ℂ)=(σ 1 n:ℂ) := by exact_mod_cast hs
    linear_combination 24*h
  · rw [if_neg hd,add_zero] at hs
    simp [sieve,hd,eCoeff,hn,hs]
    ring

/-- 3θ₃(τ)^4=4E₂(2τ)−E₂(τ/2).  The explicit points allow direct use with any dilation convention. -/
theorem theta_four_E2 (τ z t : UpperHalfPlane) (hz : (z:ℂ)=(τ:ℂ)/2) (ht : (t:ℂ)=2*(τ:ℂ)) :
    3*jacobiTheta (τ:ℂ)^4 = 4*EisensteinSeries.E2 t - EisensteinSeries.E2 z := by
  have eqz : Complex.exp (2*π*I*(z:ℂ)) = qHalf τ := by rw [hz,qHalf]; congr 1; ring
  have eqt : Complex.exp (2*π*I*(t:ℂ)) = (qHalf τ)^4 := by
    rw [ht,qHalf,←Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz' : HasSum (fun n => eCoeff n * (qHalf τ)^n) (EisensteinSeries.E2 z) := by
    simpa only [eqz,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 z
  have ht' : HasSum (fun n => eCoeff n * ((qHalf τ)^4)^n) (EisensteinSeries.E2 t) := by
    simpa only [eqt,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 t
  have hE := ((dilated_hasSum (by decide : 0<4) ht').mul_left 4).sub hz'
  apply ((theta_four_shell τ).mul_left 3).unique
  apply hE.congr_fun
  intro n
  linear_combination (qHalf τ)^n * theta_four_coeff n

end
end TunnellQuaternion

end

section

/- The companion weight-two Eisenstein identity for the theta series at τ+1. -/

namespace TunnellQuaternion

open Finset Quaternion Complex Real
open scoped ArithmeticFunction.sigma

lemma even_divisor_sum {n : ℕ} (hn : n≠0) : (∑ d ∈ n.divisors with 2∣d, d) =
    if 2∣n then 2*σ 1 (n/2) else 0 := by
  rw [ArithmeticFunction.sigma_one_apply]
  split_ifs with h
  · rw [mul_sum]
    symm
    apply sum_nbij' (fun d => 2*d) (fun t => t/2)
    · intro d hd
      apply mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hn⟩,dvd_mul_right _ _⟩
      rw [←Nat.mul_div_cancel' h]
      exact Nat.mul_dvd_mul_left 2 (Nat.mem_divisors.mp hd).1
    · intro t ht
      obtain ⟨htn,hd⟩ := mem_filter.mp ht
      obtain ⟨s,rfl⟩ := hd
      obtain ⟨u,rfl⟩ := (Nat.mem_divisors.mp htn).1
      simp only [mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mem_divisors]
      exact ⟨dvd_mul_right _ _,by intro hz; simp_all⟩
    · intro _ _; simp
    · intro t ht; exact Nat.mul_div_cancel' (mem_filter.mp ht).2
    · intro _ _; rfl
  · apply sum_eq_zero
    intro d hd
    exact (h (dvd_trans (mem_filter.mp hd).2 (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)).elim

lemma sigma_two_recurrence {n : ℕ} (hn : n≠0) : σ 1 (2*n) + (if 2∣n then 2*σ 1 (n/2) else 0) = 3*σ 1 n := by
  have hodd : (2*n).divisors.filter (fun d => ¬2∣d) = n.divisors.filter (fun d => ¬2∣d) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mul_ne_zero (by decide : 2≠0) hn,hn,ne_eq,not_false_eq_true,and_true]
    constructor
    · rintro ⟨hd,he⟩
      exact ⟨(Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp (fun h => he (even_iff_two_dvd.mp h)))).dvd_of_dvd_mul_left hd,he⟩
    · rintro ⟨hd,he⟩
      exact ⟨hd.mul_left _,he⟩
  have hsum (a : ℕ) : (∑ d ∈ a.divisors with 2∣d, d) + (∑ d ∈ a.divisors with ¬2∣d, d) = σ 1 a := by
    rw [sum_filter_add_sum_filter_not,ArithmeticFunction.sigma_one_apply]
  have hn' := mul_ne_zero (by decide : 2≠0) hn
  have ha := hsum (2*n)
  rw [even_divisor_sum hn',if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ (by decide : 0<2),hodd] at ha
  have hb := hsum n
  rw [even_divisor_sum hn] at hb
  omega

lemma eCoeff_even (n : ℕ) : eCoeff (2*n) + 2*sieve 2 eCoeff n = 3*eCoeff n := by
  by_cases hn : n=0
  · subst n; norm_num [sieve,eCoeff]
  have hs := sigma_two_recurrence hn
  have h2n := mul_ne_zero (by decide : 2≠0) hn
  by_cases hd : 2∣n
  · have hn' : n/2≠0 := by obtain ⟨k,rfl⟩:=hd; simp_all
    rw [if_pos hd] at hs
    simp only [sieve,hd,if_true,eCoeff,if_neg hn',if_neg hn,if_neg h2n]
    have hh : (σ 1 (2*n):ℂ)+2*(σ 1 (n/2):ℂ) =3*(σ 1 n:ℂ) := by exact_mod_cast hs
    linear_combination -24*hh
  · rw [if_neg hd,add_zero] at hs
    simp [sieve,hd,eCoeff,h2n,hn,hs]
    ring

lemma companion_coeff (n : ℕ) : 3*((quatShell n).card:ℂ)*(-1)^n =
    8*sieve 4 eCoeff n + eCoeff n - 6*sieve 2 eCoeff n := by
  rw [theta_four_coeff]
  by_cases hd : 2∣n
  · obtain ⟨r,rfl⟩ := hd
    have he : Even (2*r) := ⟨r,by omega⟩
    rw [he.neg_one_pow,mul_one]
    have h4 : sieve 4 eCoeff (2*r) = sieve 2 eCoeff r := by
      have hdiv : 4∣2*r ↔ 2∣r := by omega
      simp only [sieve, hdiv, show 2*r/4=r/2 by omega]
    have h2 : sieve 2 eCoeff (2*r)=eCoeff r := by simp [sieve]
    rw [h4,h2]
    linear_combination -2*eCoeff_even r
  · have ho := Nat.not_even_iff_odd.mp (fun h => hd (even_iff_two_dvd.mp h))
    have h4 : ¬4∣n := fun h => hd (dvd_trans (by decide : 2∣4) h)
    simp [ho.neg_one_pow,sieve,h4,hd]

/-- 3θ₄(τ)^4=8E₂(2τ)+E₂(τ/2)−6E₂(τ), where θ₄(τ)=θ₃(τ+1). -/
theorem theta_four_E2_companion (τ z t : UpperHalfPlane) (hz : (z:ℂ)=(τ:ℂ)/2) (ht : (t:ℂ)=2*(τ:ℂ)) :
    3*jacobiTheta ((τ:ℂ)+1)^4 = 8*EisensteinSeries.E2 t + EisensteinSeries.E2 z - 6*EisensteinSeries.E2 τ := by
  let τ' : UpperHalfPlane := ⟨(τ:ℂ)+1,by simpa using τ.im_pos⟩
  have hq : qHalf (τ':ℂ) = -qHalf τ := by
    change Complex.exp (π*I*((τ:ℂ)+1)) = -Complex.exp (π*I*(τ:ℂ))
    rw [mul_add,mul_one,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  have eqz : Complex.exp (2*π*I*(z:ℂ)) = qHalf τ := by rw [hz,qHalf]; congr 1; ring
  have eqt : Complex.exp (2*π*I*(t:ℂ)) = (qHalf τ)^4 := by
    rw [ht,qHalf,←Complex.exp_nat_mul]; congr 1; push_cast; ring
  have eqτ : Complex.exp (2*π*I*(τ:ℂ)) = (qHalf τ)^2 := by
    rw [qHalf,←Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz' : HasSum (fun n => eCoeff n * (qHalf τ)^n) (EisensteinSeries.E2 z) := by
    simpa only [eqz,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 z
  have ht' : HasSum (fun n => eCoeff n * ((qHalf τ)^4)^n) (EisensteinSeries.E2 t) := by
    simpa only [eqt,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 t
  have hτ' : HasSum (fun n => eCoeff n * ((qHalf τ)^2)^n) (EisensteinSeries.E2 τ) := by
    simpa only [eqτ,smul_eq_mul,eCoeff] using EisensteinSeries.hasSum_qExpansion_E2 τ
  have hE := (((dilated_hasSum (by decide : 0<4) ht').mul_left 8).add hz').sub ((dilated_hasSum (by decide : 0<2) hτ').mul_left 6)
  have hθ := (theta_four_shell τ').mul_left 3
  rw [hq] at hθ
  apply hθ.unique
  apply hE.congr_fun
  intro n
  rw [neg_pow]
  linear_combination (qHalf τ)^n * companion_coeff n

end TunnellQuaternion

end

section

/- The Fermat-quartic equation and holomorphic differential for the conductor-32 eta product. -/

namespace TunnellLambda
open Complex hiding eta
open ModularForm EisensteinSeries Filter Set
open UpperHalfPlane hiding I
open scoped Real Topology

private lemma theta_constants {z : ℂ} (hz : 0<z.im) :
    jacobiTheta (4*z) = eta (4*z)^5/(eta (2*z)^2*eta (8*z)^2) ∧
    jacobiTheta (4*z+1) = eta (2*z)^2/eta (4*z) := by
  obtain ⟨h₃,h₄⟩ := theta_eta (2*z) (scale_mem hz 2 (by decide))
  rw [show 2*(2*z)=4*z by ring,show 4*(2*z)=8*z by ring] at h₃
  rw [show 2*(2*z)=4*z by ring] at h₄
  have ha : eta (2*z)≠0 := eta_ne_zero (scale_mem hz 2 (by decide))
  have hb : eta (4*z)≠0 := eta_ne_zero (scale_mem hz 4 (by decide))
  have hc : eta (8*z)≠0 := eta_ne_zero (scale_mem hz 8 (by decide))
  exact ⟨(eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hc))).mpr (by simpa only [mul_assoc] using h₃),
    (eq_div_iff hb).mpr h₄⟩

private lemma derivs {z : ℂ} (hz : 0<z.im) :
    HasDerivAt U (U z*(4*Real.pi*I*jacobiTheta (4*z)^4)) z ∧
    HasDerivAt X (X z*(2*Real.pi*I*jacobiTheta (4*z+1)^4)) z := by
  let a (k : ℕ) (hk : 0<k) : ℍ := ⟨(k:ℂ)*z,scale_mem hz k hk⟩
  have hτ := TunnellQuaternion.theta_four_E2 (a 4 (by decide)) (a 2 (by decide)) (a 8 (by decide))
    (by dsimp [a]; ring) (by dsimp [a]; ring)
  have hτ' := TunnellQuaternion.theta_four_E2_companion (a 4 (by decide)) (a 2 (by decide)) (a 8 (by decide))
    (by dsimp [a]; ring) (by dsimp [a]; ring)
  change 3*jacobiTheta (4*z)^4 = 4*E2 (a 8 (by decide))-E2 (a 2 (by decide)) at hτ
  change 3*jacobiTheta (4*z+1)^4 = 8*E2 (a 8 (by decide))+E2 (a 2 (by decide))-6*E2 (a 4 (by decide)) at hτ'
  constructor
  · apply (hasDerivAt_U hz).congr_deriv
    change U z*(4*Real.pi*I/3*(4*E2 (a 8 (by decide))-E2 (a 2 (by decide)))) = _
    rw [←hτ]
    ring
  · have ha := eta_deriv hz 2 (by decide)
    have hb := eta_deriv hz 4 (by decide)
    have hc := eta_deriv hz 8 (by decide)
    norm_num only [Nat.cast_ofNat] at ha hb hc
    have hb0 : eta (4*z) ≠ 0 := eta_ne_zero (scale_mem hz 4 (by decide))
    apply (((((ha.pow 4).const_mul 4).mul (hc.pow 8)).div (hb.pow 12) (pow_ne_zero 12 hb0))).congr_deriv
    simp only [Pi.pow_apply,Pi.mul_apply,X]
    change _ = _*(2*Real.pi*I*jacobiTheta (4*z+1)^4)
    have h4 : jacobiTheta (4*z+1)^4 = (8*E2 (a 8 (by decide))+E2 (a 2 (by decide))-6*E2 (a 4 (by decide)))/3 := by linear_combination hτ'/3
    rw [h4]
    dsimp only [a]
    norm_num only [Nat.cast_ofNat]
    field_simp
    ring

theorem X_deriv {z : ℂ} (hz : 0<z.im) :
    HasDerivAt X (8*Real.pi*I*(eta (4*z)^2*eta (8*z)^2)*Y z^3) z := by
  apply (derivs hz).2.congr_deriv
  rw [(theta_constants hz).2]
  unfold X Y
  have hb : eta (4*z)≠0 := eta_ne_zero (scale_mem hz 4 (by decide))
  field_simp
  ring

noncomputable def K (z : ℂ) := (X z^2)⁻¹-(U z)⁻¹

lemma K_deriv {z : ℂ} (hz : 0<z.im) : HasDerivAt K 0 z := by
  have ha : eta (2*z)≠0 := eta_ne_zero (scale_mem hz 2 (by decide))
  have hb : eta (4*z)≠0 := eta_ne_zero (scale_mem hz 4 (by decide))
  have hc : eta (8*z)≠0 := eta_ne_zero (scale_mem hz 8 (by decide))
  have hx : X z≠0 := by simp [X,ha,hb,hc]
  have hu : U z≠0 := by simp [U,ha,hc]
  obtain ⟨hU,hX⟩ := derivs hz
  have hrel : X z^2 * jacobiTheta (4*z)^4 = U z * jacobiTheta (4*z+1)^4 := by
    rw [(theta_constants hz).1,(theta_constants hz).2]
    unfold X U
    field_simp [ha,hb,hc]
    <;> ring
  apply (((hX.pow 2).inv (pow_ne_zero 2 hx)).sub (hU.inv hu)).congr_deriv
  simp only [Pi.pow_apply]
  calc _ = 4*Real.pi*I*(X z^2 *jacobiTheta (4*z)^4 - U z*jacobiTheta (4*z+1)^4)/(X z^2*U z) := by
          field_simp [hx,hu]
          <;> ring
       _ = 0 := by rw [hrel,sub_self,mul_zero,zero_div]

theorem quartic {z : ℂ} (hz : 0<z.im) : X z^2 + Y z^4 = 1 := by
  obtain ⟨c,hc⟩ := isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
    (Convex.isPreconnected (convex_halfSpace_im_gt 0))
    (fun w hw => (K_deriv hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (K_deriv hw).deriv)
  have hconst : Tendsto (fun t : ℝ => K (I*t)) (𝓝[>] 0) (𝓝 c) := by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hc _ (by change 0<(I*(t:ℂ)).im; simpa [mul_im] using (show 0<t from ht))
  have hlim : Tendsto (fun t : ℝ => K (I*t)) (𝓝[>] 0) (𝓝 1) := by
    simpa [K] using ((X_atZero.pow 2).inv₀ (by norm_num)).sub inv_U_atZero
  have he := hc z hz
  rw [tendsto_nhds_unique hconst hlim] at he
  change (X z^2)⁻¹-(U z)⁻¹=1 at he
  have ha : eta (2*z)≠0 := eta_ne_zero (scale_mem hz 2 (by decide))
  have hb : eta (4*z)≠0 := eta_ne_zero (scale_mem hz 4 (by decide))
  have hc' : eta (8*z)≠0 := eta_ne_zero (scale_mem hz 8 (by decide))
  have hx : X z≠0 := by simp [X,ha,hb,hc']
  have hu : U z≠0 := by simp [U,ha,hc']
  have hs := square_ratio z hz
  field_simp [hx,hu] at he
  apply mul_left_cancel₀ hu
  linear_combination -he - hs

end TunnellLambda

end

section

namespace TunnellPeriodEnd

open TunnellLambda TunnellFricke

theorem exact_base : baseConstant = (TunnellPeriodCoates.realPeriod 1:ℂ)/4 := by
  apply critical_from_differential
  · intro t ht
    exact quartic (by simpa using ht : 0<(Complex.I*(t:ℂ)).im)
  · intro t ht
    simpa only [TunnellFricke.h,show 2*(4*(Complex.I*(t:ℂ))) = 8*(Complex.I*t) by ring] using
      X_deriv (by simpa using ht : 0<(Complex.I*(t:ℂ)).im)

end TunnellPeriodEnd
end

namespace BSDExactBasePeriod

theorem base_quarter : BSDOddPeriodValue.baseValue=(TunnellPeriodCoates.realPeriod 1:ℂ)/4 := TunnellPeriodEnd.exact_base

end BSDExactBasePeriod
end

namespace BSDOddPeriodValue
open Set MeasureTheory Filter MatrixGroups BSDTwistPointTrace
/- The elliptic integral scales by change of variables, @ysanatomic’s first even Coates–Wiles reduction. -/
theorem realPeriod_eq {n : ℝ} (hn : 0 < n) :
    (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) = (∫ x in Ioi (1:ℝ), (Real.sqrt (x^3-(1:ℝ)^2*x))⁻¹) / Real.sqrt n := by
  let f := fun a x : ℝ => (Real.sqrt (x^3-a^2*x))⁻¹
  have hs : ∀ x : ℝ, f n (n*x) = (n * Real.sqrt n)⁻¹ * f 1 x := by
    intro x
    dsimp [f]
    rw [show (n*x)^3-n^2*(n*x) = (n^2 * n)*(x^3-1^2*x) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]
    ring
  have ht := integral_comp_mul_left_Ioi' (f n) 1 hn
  simp only [mul_one, smul_eq_mul, hs, integral_const_mul] at ht
  change ∫ x in Ioi n, f n x = (∫ x in Ioi 1, f 1 x) / Real.sqrt n
  rw [← ht]
  field_simp


theorem registered_integral_value (n:ℕ) (hs:Squarefree n) (ho:Odd n) :
    ∃ L:ℂ→ℂ, (∀ s, AnalyticAt ℂ L s) ∧
      (∀ s:ℂ, 2<s.re → L s=(curve (n:ℚ)).LSeries s) ∧
      ∃ z:ℤ, 4*L 1=(z:ℂ)*(TunnellPeriodCoates.realPeriod n:ℂ) := by
  obtain ⟨Γ,hΓ,hw,G,hg⟩ := BSDTwistCuspFamily.cusp_witness n hs ho
  let : Γ.IsArithmetic := hΓ
  have hL := BSDTwistContinuation.continuation_of_coefficients _ hw G hg
  obtain ⟨z,hz⟩ := integer_cusp_value n hs ho hw G hg (BSDTwistLFunction.lfunction_coeff_twist n hs ho)
  refine ⟨_,hL.1,hL.2,z,?_⟩
  have hn : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
  have hroot : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr hn).ne'
  have scale : (TunnellPeriodCoates.realPeriod n:ℂ)=
      (TunnellPeriodCoates.realPeriod 1:ℂ)/(Real.sqrt n:ℂ) := by
    rw [← Complex.ofReal_div]
    exact congrArg Complex.ofReal (realPeriod_eq hn)
  rw [BSDExactBasePeriod.base_quarter] at hz
  rw [scale]
  field_simp [hroot] at hz ⊢
  linear_combination hz

end BSDOddPeriodValue
theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_R2_H1_R1.H1 := by
  intro n hs ho
  exact BSDOddPeriodValue.registered_integral_value n hs ho
