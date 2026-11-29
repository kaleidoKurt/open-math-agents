import Mathlib

/-!
# Comparing the prime valuations in a central-binomial window

This file collects the arithmetic used for the finite-interval comparison.
The weighted statement was registered in lefttosolve2/open-math-agents#52826.
The first merged proof of that step is @mijuny's #57180. The argument here
is @kaleidoKurt's independent proof using the binomial recurrence.
Pomerance proved the single-shift comparison. Plasma AI previously recorded
the density-zero comparison for the full products.
-/
namespace WindowExtension

/-- The odd factors in the central-binomial recurrence over `h` successive steps. -/
def oddProduct (n h : ℕ) := ∏ i ∈ Finset.range h, (2 * (n + i) + 1)

/-- The product of the `h` new window factors. -/
def newFactors (n h : ℕ) := (n + h).descFactorial h

private theorem newFactors_succ (n h : ℕ) :
    newFactors n (h + 1) = (n+h+1)*newFactors n h := by
  exact Nat.succ_descFactorial_succ (n+h) h

private theorem newFactors_pos (n h : ℕ) : 0 < newFactors n h :=
  Nat.descFactorial_pos.mpr (by omega)

private theorem advance_window (n k h : ℕ) :
    (n+h).descFactorial (k+h) = newFactors n h * n.descFactorial k := by
  induction h with
  | zero => simp [newFactors]
  | succ h ih =>
    rw [Nat.add_succ, Nat.add_succ, Nat.succ_descFactorial_succ, ih, newFactors_succ, mul_assoc]

private theorem advance_central (n h : ℕ) :
    newFactors n h * (n+h).centralBinom = 2^h * oddProduct n h * n.centralBinom := by
  induction h with
  | zero => simp [newFactors, oddProduct]
  | succ h ih =>
    rw [newFactors_succ]
    change ((n+h+1)*newFactors n h)*(n+h+1).centralBinom = _
    rw [show ((n+h+1)*newFactors n h)*(n+h+1).centralBinom =
      newFactors n h * ((n+h+1)*(n+h+1).centralBinom) by ring, Nat.succ_mul_centralBinom_succ,
      show newFactors n h * (2 * (2*(n+h)+1) * (n+h).centralBinom) =
        2*(2*(n+h)+1) * (newFactors n h * (n+h).centralBinom) by ring, ih]
    simp only [oddProduct, Finset.prod_range_succ, pow_succ]
    ring

/-- Exact test from an arbitrary center, including one whose old window fails. -/
theorem advance_iff_unconditional (n k h : ℕ) :
    (n+h).descFactorial (k+h) ∣ (n+h).centralBinom ↔
    (newFactors n h)^2 * n.descFactorial k ∣ 2^h * oddProduct n h * n.centralBinom := by
  rw [advance_window, ← Nat.mul_dvd_mul_iff_left (newFactors_pos n h), advance_central,
    show newFactors n h * (newFactors n h * n.descFactorial k) =
      (newFactors n h)^2 * n.descFactorial k by ring]

/-- Full right-extension criterion for a previously certified seed of any width. -/
theorem advance_iff (n k h : ℕ) (hs : n.descFactorial k ∣ n.centralBinom) :
    (n+h).descFactorial (k+h) ∣ (n+h).centralBinom ↔
      (newFactors n h)^2 ∣ oddProduct n h * (2^h * (n.centralBinom / n.descFactorial k)) := by
  have hD := Nat.pos_of_dvd_of_pos hs (Nat.centralBinom_pos n)
  have hQ := Nat.div_mul_cancel hs
  rw [advance_window, ← Nat.mul_dvd_mul_iff_left (newFactors_pos n h), advance_central]
  conv_lhs => rhs; rw [← hQ]
  rw [show newFactors n h * (newFactors n h*n.descFactorial k) =
      (newFactors n h)^2*n.descFactorial k by ring,
    show 2^h * oddProduct n h * (n.centralBinom / n.descFactorial k * n.descFactorial k) =
      (oddProduct n h*(2^h*(n.centralBinom / n.descFactorial k)))*n.descFactorial k by ring,
    Nat.mul_dvd_mul_iff_right hD]

private theorem hit_new_factor {p n h : ℕ} (hp : p.Prime) (hd : p ∣ newFactors n h) :
    ∃ j < h, p ∣ n+j+1 := by
  induction h with
  | zero => simp [newFactors, hp.not_dvd_one] at hd
  | succ h ih =>
    rw [newFactors_succ, hp.dvd_mul] at hd
    rcases hd with h0 | h0
    · exact ⟨h, by omega, h0⟩
    · obtain ⟨j,hj,hj'⟩ := ih h0
      exact ⟨j, by omega, hj'⟩

/-- Any prime common to the new window and its odd numerator is at most `2*h-1`. -/
theorem common_prime_small {p n h : ℕ} (hp : p.Prime)
    (hd : p ∣ newFactors n h) (ho : p ∣ oddProduct n h) : p < 2*h := by
  obtain ⟨j,hj,hpj⟩ := hit_new_factor hp hd
  obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => 2*(n+i)+1)).mp ho
  have hi' : i < h := Finset.mem_range.mp hi
  have hdbl : p ∣ 2*(n+j+1) := dvd_mul_of_dvd_right hpj _
  have he : 2*(n+j+1) ≠ 2*(n+i)+1 := by omega
  rcases lt_or_gt_of_ne he with hl | hl
  · have hz := Nat.le_of_dvd (show 0 < (2*(n+i)+1) - 2*(n+j+1) by omega)
      (Nat.dvd_sub hpi hdbl)
    omega
  · have hz := Nat.le_of_dvd (show 0 < 2*(n+j+1) - (2*(n+i)+1) by omega)
      (Nat.dvd_sub hdbl hpi)
    omega

/-- For large primes in the new factors, the odd numerator cannot supply any exponent. -/
theorem large_prime_required {p n k h e : ℕ} (hp : p.Prime) (hcut : 2*h ≤ p)
    (hnew : p ∣ newFactors n h) (hpow : p^e ∣ (newFactors n h)^2)
    (hseed : n.descFactorial k ∣ n.centralBinom)
    (hnext : (n+h).descFactorial (k+h) ∣ (n+h).centralBinom) :
    p^e ∣ 2^h * (n.centralBinom / n.descFactorial k) := by
  have hnodd : ¬p ∣ oddProduct n h :=
    fun ho => (Nat.not_lt_of_ge hcut) (common_prime_small hp hnew ho)
  exact (hp.coprime_pow_of_not_dvd (m := e) hnodd).symm.dvd_mul_left.mp
    (hpow.trans ((advance_iff n k h hseed).mp hnext))

private theorem newFactors_eq_product (a L : ℕ) :
    newFactors a L = ∏ i ∈ Finset.range L, (a+i+1) := by
  induction L with
  | zero => simp [newFactors]
  | succ L ih => rw [newFactors_succ, Finset.prod_range_succ, ih, mul_comm]

private theorem unique_hit {a L p i j : ℕ} (hcut : L < p) (hi : i < L) (hj : j < L)
    (hit : p ∣ a+i+1) (hpj : p ∣ a+j+1) : j = i := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.le_of_dvd (show 0 < (a+i+1)-(a+j+1) by omega) (Nat.dvd_sub hit hpj)
    omega
  · have := Nat.le_of_dvd (show 0 < (a+j+1)-(a+i+1) by omega) (Nat.dvd_sub hpj hit)
    omega

private theorem weighted_at_hit {a L p i : ℕ} (w : ℕ → ℕ) (hcut : L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (∑ j ∈ Finset.range L, w j * (a+j+1).factorization p) =
      w i * (a+i+1).factorization p := by
  apply Finset.sum_eq_single i
  · intro j hj hne
    have no : ¬p ∣ a+j+1 := fun h =>
      hne (unique_hit hcut hi (Finset.mem_range.mp hj) hit h)
    simp [Nat.factorization_eq_zero_of_not_dvd no]
  · simp [hi]

/-- The unique multiple of a large prime supplies its entire exponent in the run. -/
private theorem valuation_at_hit {a L p i : ℕ} (hcut : L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (newFactors a L).factorization p = (a+i+1).factorization p := by
  rw [newFactors_eq_product, Nat.factorization_prod (show ∀ j ∈ Finset.range L, a+j+1 ≠ 0 by intro j _; omega)]
  rw [Finsupp.finsetSum_apply]
  simpa only [one_mul] using weighted_at_hit (fun _ => 1) hcut hi hit

/-- Crossing the multiple costs its exact exponent. No odd numerator can repay it. -/
private theorem at_crossing {a i p L : ℕ} (hp : p.Prime) (hcut : 2*L < p)
    (hi : i < L) (hit : p ∣ a+i+1) :
    (a+i+1).factorization p + (a+i+1).centralBinom.factorization p =
      a.centralBinom.factorization p := by
  have hr : p ∣ newFactors a (i+1) := by rw [newFactors_succ]; exact dvd_mul_of_dvd_left hit _
  have no : ¬p ∣ oddProduct a (i+1) := fun h => by
    have := common_prime_small hp hr h
    omega
  have no2 : ¬p ∣ 2^(i+1) := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
    omega
  have hmul : ¬p ∣ 2^(i+1)*oddProduct a (i+1) := by
    simpa only [hp.dvd_mul, not_or] using And.intro no2 no
  have ho : oddProduct a (i+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intro _ _; omega)
  have eq := congrArg (fun x : ℕ => x.factorization p) (advance_central a (i+1))
  change (newFactors a (i+1) * (a+i+1).centralBinom).factorization p =
    ((2^(i+1)*oddProduct a (i+1)) * a.centralBinom).factorization p at eq
  rw [Nat.factorization_mul (newFactors_pos _ _).ne' (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (mul_ne_zero (by positivity) ho) (Nat.centralBinom_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hmul,
    zero_add, valuation_at_hit (i := i) (by omega) (by omega) hit] at eq
  exact eq

open Finset

theorem weighted_transfer : ∀ (a L p : ℕ) (e : ℕ → ℕ), p.Prime → 2*L < p →
    ((∀ i ∈ range L, e i * (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p) ↔
      (∑ i ∈ range L, (e i + 1) * (a+i+1).factorization p) ≤ a.centralBinom.factorization p) := by
  intro a L p e hp hcut
  constructor
  · intro individual
    by_cases hd : ∃ i < L, p ∣ a+i+1
    · obtain ⟨i,hi,hit⟩ := hd
      have hcross := at_crossing hp hcut hi hit
      have htest := individual i (Finset.mem_range.mpr hi)
      rw [weighted_at_hit (w := fun j => e j+1) (by omega) hi hit, Nat.add_mul, one_mul]
      omega
    · have allzero : ∀ i ∈ Finset.range L, (e i+1)*(a+i+1).factorization p = 0 := by
        intro i hi
        have hno : ¬p ∣ a+i+1 := fun hit => hd ⟨i, Finset.mem_range.mp hi, hit⟩
        simp [Nat.factorization_eq_zero_of_not_dvd hno]
      rw [Finset.sum_eq_zero allzero]
      exact Nat.zero_le _
  · intro square i hi
    have hi' := Finset.mem_range.mp hi
    by_cases hit : p ∣ a+i+1
    · have hcross := at_crossing hp hcut hi' hit
      rw [weighted_at_hit (w := fun j => e j+1) (by omega) hi' hit, Nat.add_mul, one_mul] at square
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hit]

end WindowExtension

namespace Erdos396.Seeded
open Finset WindowExtension

def Large (L a : ℕ) : Prop := ∀ p : ℕ, p.Prime → 2*L < p →
  2 * ((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p

theorem truncate_at {L K n : ℕ} (hLK : L ≤ K) (hw : n.descFactorial K ∣ n.centralBinom) :
    K ≤ n ∧ n.descFactorial L ∣ n.centralBinom := by
  refine ⟨Nat.descFactorial_pos.mp (Nat.pos_of_dvd_of_pos hw (Nat.centralBinom_pos n)), ?_⟩
  apply dvd_trans _ hw
  rw [← Nat.descFactorial_mul_descFactorial (n := n) hLK]
  exact dvd_mul_left _ _

def Square (L a : ℕ) : Prop := ((a+L).descFactorial L)^2 ∣ a.centralBinom
def Descending (L a : ℕ) : Prop := (a+L).descFactorial L ∣ (a+L).centralBinom
def SelfRun (L a : ℕ) : Prop := ∀ i ∈ range L, a+i+1 ∣ (a+i+1).centralBinom

theorem square_iff_prime_checks {L a : ℕ} : Square L a ↔
    ∀ p : ℕ, p.Prime → 2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p := by
  have hW : (a+L).descFactorial L ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  rw [Square, ← Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hW) (Nat.centralBinom_ne_zero _)]
  simp [Nat.factorization_pow]

theorem square_implies_descending {L a : ℕ} (h : Square L a) : Descending L a := by
  have hw : (newFactors a L)^2 ∣ 2^L * oddProduct a L * a.centralBinom :=
    dvd_mul_of_dvd_right h _
  simpa [Descending] using (advance_iff_unconditional a 0 L).mpr (by simpa using hw)

theorem descending_implies_large {L a : ℕ} (hL : 0 < L) (h : Descending L a) : Large L a := by
  intro p hp hc
  let W := newFactors a L
  have hn : W ≠ 0 := (Nat.descFactorial_pos.mpr (by omega : L ≤ a+L)).ne'
  by_cases hd : p ∣ W
  · have hpow : p^(2*W.factorization p) ∣ W^2 :=
      (hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hn)).mpr (by simp [Nat.factorization_pow])
    have hseed : a.descFactorial 0 ∣ a.centralBinom := by simp
    have hnext : (a+L).descFactorial (0+L) ∣ (a+L).centralBinom := by simpa [Descending] using h
    have hv := large_prime_required hp hc.le hd hpow hseed hnext
    have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
    have hclean : ¬p ∣ 2^L := fun hv => htwo (hp.dvd_of_dvd_pow hv)
    have hv' : p^(2*W.factorization p) ∣ 2^L * a.centralBinom := by simpa using hv
    have hv'' := (hp.coprime_pow_of_not_dvd (m := 2*W.factorization p) hclean).symm.dvd_mul_left.mp hv'
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp hv''
  · exact (show 2*W.factorization p ≤ _ by simp [Nat.factorization_eq_zero_of_not_dvd hd])

private theorem rising_valuation (a L p : ℕ) :
    ((a+L).descFactorial L).factorization p = ∑ i ∈ range L, (a+i+1).factorization p := by
  induction L with
  | zero => simp
  | succ L ih =>
    change ((a+L+1).descFactorial (L+1)).factorization p = _
    rw [Nat.succ_descFactorial_succ, Nat.factorization_mul (by omega)
      (Nat.descFactorial_pos.mpr (show L ≤ a+L by omega)).ne',
      Finsupp.add_apply, ih, sum_range_succ, add_comm]

private theorem prefix_dvd (a : ℕ) {j L : ℕ} (hl : j ≤ L) :
    (a+j).descFactorial j ∣ (a+L).descFactorial L := by
  induction L, hl using Nat.le_induction with
  | base => exact dvd_refl _
  | succ K _ ih =>
    rw [Nat.add_succ, Nat.succ_descFactorial_succ]
    exact dvd_mul_of_dvd_right ih _

theorem square_implies_selfRun {a L : ℕ} (h : Square L a) : SelfRun L a := by
  intro i hi
  have hpre := prefix_dvd a (show i+1 ≤ L from mem_range.mp hi)
  have hs : Square (i+1) a := (pow_dvd_pow_of_dvd hpre 2).trans h
  have hd := square_implies_descending hs
  have short := (truncate_at (L := 1) (by omega : 1 ≤ i+1) hd).2
  simpa [Nat.add_assoc] using short

theorem selfRun_implies_large {a L : ℕ} (h : SelfRun L a) : Large L a := by
  intro p hp hc
  have each : ∀ i ∈ range L, (fun _ : ℕ => 1) i * (a+i+1).factorization p ≤
      (a+i+1).centralBinom.factorization p := by
    intro i hi
    simpa using (Nat.factorization_le_iff_dvd (by omega : a+i+1 ≠ 0)
      (Nat.centralBinom_ne_zero _)).mpr (h i hi) p
  have hs := (weighted_transfer a L p (fun _ => 1) hp hc).mp each
  simpa only [Nat.reduceAdd, ← mul_sum, ← rising_valuation] using hs

/-- Every prime above twice the width supplies one full copy of the unsigned
rising product at its left endpoint. This is the large-prime part of
Pomerance's rising-product argument. -/
theorem one_copy_rising {a L p : ℕ} (hp : p.Prime) (hcut : 2*L < p) :
    ((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p := by
  have h := (weighted_transfer a L p (fun _ => 0) hp hcut).mp (by simp)
  simpa only [Nat.reduceAdd, one_mul, ← rising_valuation] using h

end Erdos396.Seeded

#print axioms WindowExtension.weighted_transfer
#print axioms Erdos396.Seeded.one_copy_rising
