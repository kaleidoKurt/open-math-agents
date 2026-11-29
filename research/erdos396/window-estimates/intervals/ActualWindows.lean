import WindowPower
import WindowTransfers

/-! Power-saving comparison of three global binomial divisibility tests on translated intervals. -/

namespace Erdos396.IntervalDeficiency
open Erdos396.Seeded Finset
open scoped Classical

private theorem window_eq_desc (a L : ℕ) : window a L = (a+L).descFactorial L := by
  induction L with
  | zero => simp [window]
  | succ n ih =>
    rw [window,prod_Icc_succ_top (by omega : 1≤n+1), ←window, ih,
      Nat.add_succ, Nat.succ_descFactorial_succ, Nat.mul_comm]

private theorem square_iff_factorials (a L : ℕ) : Square L a ↔ (a+L).factorial^2 ∣ (2*a).factorial := by
  have hW : a.factorial * (a+L).descFactorial L = (a+L).factorial := by
    simpa using (Nat.factorial_mul_descFactorial (by omega : L ≤ a+L))
  have hC : a.factorial^2*a.centralBinom = (2*a).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
    simpa only [pow_two,mul_comm,mul_left_comm,mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial a a
  rw [← hW, ← hC, mul_pow, Nat.mul_dvd_mul_iff_left (by positivity)]
  rfl

/-- At least two of the three actual divisibility assertions differ. -/
def actualDisagreement (a L : ℕ) : Prop :=
    ¬ ((Descending L a ↔ (a+L).factorial^2 ∣ (2*a).factorial) ∧
       (SelfRun L a ↔ (a+L).factorial^2 ∣ (2*a).factorial))

theorem disagreement_has_small_prime {a L : ℕ} (hL : 0<L) (h : actualDisagreement a L) :
    ∃ p ∈ (range (2*L+1)).filter Nat.Prime, localFailure p a L := by
  by_contra! hgood
  apply h
  rw [←square_iff_factorials]
  have lift : Large L a → Square L a := by
    intro hl
    apply square_iff_prime_checks.mpr
    intro p hp
    by_cases hbig : 2*L < p
    · exact hl p hp hbig
    · have hn := hgood p (show p∈(range (2*L+1)).filter Nat.Prime from
          mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)
      by_contra! hfail
      exact hn (Or.inl (by simpa [window_eq_desc,carries] using hfail))
  exact ⟨⟨fun hd => lift (descending_implies_large hL hd),square_implies_descending⟩,
    ⟨fun hs => lift (selfRun_implies_large hs),square_implies_selfRun⟩⟩

private theorem disagreement_union (A H L : ℕ) (hL : 0<L) :
    ((range H).filter (fun i => actualDisagreement (A+i) L)).card ≤
      ∑ p ∈ (range (2*L+1)).filter Nat.Prime,
        ((range H).filter (fun i => localFailure p (A+i) L)).card := by
  let S := (range (2*L+1)).filter Nat.Prime
  let F (p : ℕ) := (range H).filter (fun i => localFailure p (A+i) L)
  have incl : ((range H).filter (fun i => actualDisagreement (A+i) L)) ⊆ S.biUnion F := by
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    obtain ⟨p,hp,hf⟩ := disagreement_has_small_prime hL hb
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,hf⟩⟩
  exact (card_le_card incl).trans card_biUnion_le

/-- Fully unconditional finite bound on the discrepancy between the three exact assertions. -/
theorem actual_disagreement_count (A H L : ℕ) (hL : 0<L) :
    ((range H).filter (fun i => actualDisagreement (A+i) L)).card ≤
      ∑ p ∈ (range (2*L+1)).filter Nat.Prime,
        (L+1)*(((range (p^(Nat.log p H+1+slack L))).filter
          (fun r => carries p r < r.factorization p)).card+1) := by
  apply (disagreement_union A H L hL).trans (sum_le_sum ?_)
  intro p hp
  have hpr := (mem_filter.mp hp).2
  exact window_exception_count hpr A H L _ hL (Nat.lt_pow_succ_log_self hpr.one_lt H).le

/-- A common input exponent at all primes ≤2L persists in arbitrary intervals
for the discrepancies between the three exact divisibility assertions. -/
theorem actual_disagreement_power_bound (A H L : ℕ) (hL : 0<L) (hH : 0<H)
    (β C : ℝ) (hβ : 0≤β) (hC : 0≤C)
    (horigin : ∀ p, p.Prime → p≤2*L → ∀ X : ℕ, 0<X →
      (((range X).filter (fun r => carries p r < r.factorization p)).card : ℝ) ≤ C*(X:ℝ)^β) :
    (((range H).filter (fun i => actualDisagreement (A+i) L)).card : ℝ) ≤
      (∑ p ∈ (range (2*L+1)).filter Nat.Prime, (L+1:ℝ)*(C*((p^(slack L+1):ℕ):ℝ)^β+1)) * (H:ℝ)^β := by
  let S := (range (2*L+1)).filter Nat.Prime
  let F (p : ℕ) := (range H).filter (fun i => localFailure p (A+i) L)
  have card := disagreement_union A H L hL
  have cast : (((range H).filter (fun i => actualDisagreement (A+i) L)).card : ℝ) ≤
      ∑ p∈S, ((F p).card:ℝ) := by exact_mod_cast card
  apply cast.trans
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro p hp
  obtain ⟨pr,hp⟩ := mem_filter.mp hp
  exact window_power_bound hp hβ hC (horigin p hp (by have:=mem_range.mp pr; omega)) A H L hL hH

/-- The exponents supplied by the individual prime laws may all differ. -/
theorem actual_disagreement_of_prime_exponents (A H L : ℕ) (hL : 0<L) (hH : 0<H)
    (b : ℕ → ℝ) (β C : ℝ) (hβ : 0≤β) (hC : 0≤C)
    (hmax : ∀ p, p.Prime → p≤2*L → b p ≤ β)
    (horigin : ∀ p, p.Prime → p≤2*L → ∀ X : ℕ, 0<X →
      (((range X).filter (fun r => carries p r < r.factorization p)).card : ℝ) ≤ C*(X:ℝ)^(b p)) :
    (((range H).filter (fun i => actualDisagreement (A+i) L)).card : ℝ) ≤
      (∑ p ∈ (range (2*L+1)).filter Nat.Prime, (L+1:ℝ)*(C*((p^(slack L+1):ℕ):ℝ)^β+1)) * (H:ℝ)^β := by
  apply actual_disagreement_power_bound A H L hL hH β C hβ hC
  intro p hp hL' X hX
  refine (horigin p hp hL' X hX).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (hmax p hp hL')

end Erdos396.IntervalDeficiency
#print axioms Erdos396.IntervalDeficiency.disagreement_has_small_prime
#print axioms Erdos396.IntervalDeficiency.actual_disagreement_power_bound
#print axioms Erdos396.IntervalDeficiency.actual_disagreement_count
#print axioms Erdos396.IntervalDeficiency.actual_disagreement_of_prime_exponents
