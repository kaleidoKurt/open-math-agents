import ResidueCarry
import WindowTransfers

/-! A prime of multiplicity m needs m distinct Kummer levels at its own site.
The transfer from individual sites to the left endpoint is the weighted
window theorem in WindowTransfers. Its recurrence and arithmetic credits
are given there. -/
open Finset
namespace Erdos396.Hypothesis

theorem carry_levels {s p : ℕ} (hp : p.Prime) (levels : Finset ℕ)
    (hc : ∀ e ∈ levels, 0<e ∧ p^e ≤ 2*(s%p^e)) :
    levels.card ≤ s.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply Finset.card_le_card
  intro e he
  obtain ⟨he',hcarry⟩ := hc e he
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he',?_⟩,?_⟩
  · apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le hp.one_lt
    have := Nat.mod_le s (p^e)
    omega
  · omega

private theorem window_valuation (a L p : ℕ) :
    ((a+L).descFactorial L).factorization p = ∑ i ∈ range L, (a+i+1).factorization p := by
  induction L with
  | zero => simp
  | succ L ih =>
    change ((a+L+1).descFactorial (L+1)).factorization p = _
    rw [Nat.succ_descFactorial_succ, Nat.factorization_mul (by omega)
      (Nat.descFactorial_pos.mpr (show L ≤ a+L by omega)).ne',
      Finsupp.add_apply, ih, sum_range_succ, add_comm]

/-- Exact large-prime equivalence, including repeated powers at an individual site. -/
theorem site_valuations_iff_square {a L p : ℕ} (hp : p.Prime) (hcut : 2*L < p) :
    (∀ i ∈ range L, (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p) ↔
    2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p := by
  simpa only [one_mul,Nat.reduceAdd,← mul_sum,← window_valuation] using
    WindowExtension.weighted_transfer a L p (fun _ => 1) hp hcut

theorem windows_of_levels {a L : ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2*L →
      2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p)
    (hlarge : ∀ p : ℕ, p.Prime → 2*L < p → ∀ i ∈ range L, p ∣ a+i+1 →
      ∃ levels : Finset ℕ, (a+i+1).factorization p ≤ levels.card ∧
        ∀ e ∈ levels, 0<e ∧ p^e ≤ 2*((a+i+1)%p^e)) :
    ((a+L).descFactorial L)^2 ∣ a.centralBinom ∧
    (a+L).descFactorial L ∣ (a+L).centralBinom := by
  have hsq : Erdos396.Seeded.Square L a := by
    apply Erdos396.Seeded.square_iff_prime_checks.mpr
    intro p hp
    by_cases hcut : p ≤ 2*L
    · exact hsmall p hp hcut
    · apply (site_valuations_iff_square hp (by omega)).mp
      intro i hi
      by_cases hit : p ∣ a+i+1
      · obtain ⟨ls,hcard,hl⟩ := hlarge p hp (by omega) i hi hit
        exact hcard.trans (carry_levels hp ls hl)
      · simp [Nat.factorization_eq_zero_of_not_dvd hit]
  exact ⟨hsq,Erdos396.Seeded.square_implies_descending hsq⟩

/-- If every moving prime occurs to the first power, a single carrying
level at each such site supplies both entire window divisibilities. -/
theorem windows_of_squarefree_hits {a L : ℕ}
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2*L →
      2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p)
    (hhit : ∀ p : ℕ, p.Prime → 2*L < p → ∀ i ∈ range L, p ∣ a+i+1 →
      ¬p^2 ∣ a+i+1 ∧ ∃ e : ℕ, 0<e ∧ p^e ≤ 2*((a+i+1)%p^e)) :
    ((a+L).descFactorial L)^2 ∣ a.centralBinom ∧
    (a+L).descFactorial L ∣ (a+L).centralBinom := by
  apply windows_of_levels hsmall
  intro p hp hcut i hi hit
  obtain ⟨hsq,e,he,hcarry⟩ := hhit p hp hcut i hi hit
  have hval : ¬2 ≤ (a+i+1).factorization p := by
    intro h
    exact hsq ((hp.pow_dvd_iff_le_factorization (by omega : a+i+1≠0)).mpr h)
  refine ⟨{e},by simpa using (show (a+i+1).factorization p ≤ 1 by omega),?_⟩
  simpa using And.intro he hcarry

#print axioms carry_levels
#print axioms site_valuations_iff_square
#print axioms windows_of_levels
#print axioms windows_of_squarefree_hits
end Erdos396.Hypothesis
