import RegisteredLogic
import CheckDirect
import LongExtension
import triple18.FixedPrimes

/-! Removing the finitely many small primes from the squared window does
not affect positivity of upper density. Combine this with the exact
central-binomial recurrence to close the logical dichotomy in RegisteredLogic.
The previously checked local imports appear in the accompanying source note. -/

namespace Erdos396.Seeded
open Finset WindowExtension
open scoped Classical

def Square (L a : ℕ) : Prop := ((a+L).descFactorial L)^2 ∣ a.centralBinom
def Descending (L a : ℕ) : Prop := (a+L).descFactorial L ∣ (a+L).centralBinom
def SelfRun (L a : ℕ) : Prop := ∀ i ∈ range L, a+i+1 ∣ (a+i+1).centralBinom

private theorem upper_mono {P Q : ℕ → Prop} (hp : Upper P) (h : ∀ a, P a → Q a) :
    Upper Q := by
  obtain ⟨d, hd, hm⟩ := hp
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨N,hN,hn⟩ := hm M
  refine ⟨N,hN,hn.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  obtain ⟨hN, hp⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hN, h a hp⟩

private theorem upper_with_prime {P : ℕ → Prop} {L p : ℕ} (hL : 0 < L) (hp : p.Prime)
    (hr : Upper P) : Upper (fun a => P a ∧
      2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p) := by
  obtain ⟨d,hd,hm⟩ := hr
  obtain ⟨M₀, h₀⟩ := ErdosTriple18.single_prime_rising_square_scarce hp hL (2*d) (by omega)
  refine ⟨2*d, by omega, fun M => ?_⟩
  obtain ⟨N,hN,hn⟩ := hm (max M M₀)
  let B := (range N).filter (fun a => a.centralBinom.factorization p <
    2*((a+L).descFactorial L).factorization p)
  let G := (range N).filter (fun a => P a ∧
    2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p)
  have cover : (range N).filter P ⊆ G ∪ B := by
    intro a ha
    obtain ⟨haN,hP⟩ := mem_filter.mp ha
    by_cases hv : 2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p
    · exact mem_union_left _ (mem_filter.mpr ⟨haN,hP,hv⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨haN,lt_of_not_ge hv⟩)
  have hbound := hn.trans (Nat.mul_le_mul_left d ((card_le_card cover).trans (card_union_le _ _)))
  have hbad : 2*d*B.card ≤ N := h₀ N ((le_max_right M M₀).trans hN)
  rw [Nat.mul_add] at hbound
  rw [Nat.mul_assoc] at hbad
  refine ⟨N,(le_max_left M M₀).trans hN,?_⟩
  have hg : N ≤ 2*d*G.card := by rw [Nat.mul_assoc]; omega
  convert hg using 1
  dsimp only [G]
  congr 2
  exact filter_congr_decidable _ _ _

private theorem upper_with_primes {P : ℕ → Prop} {L : ℕ} (hL : 0 < L) (hr : Upper P)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) : Upper (fun a => P a ∧ ∀ p ∈ s,
      2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p) := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert p s hp ih =>
    have h := upper_with_prime hL (hs p (mem_insert_self ..))
      (ih (fun q hq => hs q (mem_insert_of_mem hq)))
    refine upper_mono h ?_
    rintro a ⟨⟨ha,hs'⟩, hval⟩
    exact ⟨ha, fun q hq => (mem_insert.mp hq).elim (fun h => h ▸ hval) (hs' q)⟩

theorem square_iff_prime_checks {L a : ℕ} : Square L a ↔
    ∀ p : ℕ, p.Prime → 2*((a+L).descFactorial L).factorization p ≤ a.centralBinom.factorization p := by
  have hW : (a+L).descFactorial L ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  rw [Square, ← Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hW) (Nat.centralBinom_ne_zero _)]
  simp [Nat.factorization_pow]

theorem upper_large_iff_square {L : ℕ} (hL : 0 < L) :
    Upper (Large L) ↔ Upper (Square L) := by
  constructor
  · intro h
    let s := (range (2*L+1)).filter Nat.Prime
    have hall := upper_with_primes hL h s (fun _ hp => (mem_filter.mp hp).2)
    refine upper_mono hall fun a ⟨hl, hs⟩ => square_iff_prime_checks.mpr fun p hp => ?_
    by_cases hc : 2*L < p
    · exact hl p hp hc
    · exact hs p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
  · exact fun h => upper_mono h fun _ hs p hp _ => square_iff_prime_checks.mp hs p hp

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

theorem upper_large_iff_descending {L : ℕ} (hL : 0 < L) :
    Upper (Large L) ↔ Upper (Descending L) :=
  ⟨fun h => upper_mono ((upper_large_iff_square hL).mp h) (fun _ => square_implies_descending),
   fun h => upper_mono h (fun _ => descending_implies_large hL)⟩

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
  have hs := (OMA.solution a L p (fun _ => 1) hp hc).mp each
  simpa only [Nat.reduceAdd, ← mul_sum, ← rising_valuation] using hs

theorem upper_large_iff_selfRun {L : ℕ} (hL : 0 < L) :
    Upper (Large L) ↔ Upper (SelfRun L) :=
  ⟨fun h => upper_mono ((upper_large_iff_square hL).mp h) (fun _ => square_implies_selfRun),
   fun h => upper_mono h (fun _ => selfRun_implies_large)⟩

theorem large_density_implies_witness {L : ℕ} (hL : 0 < L) (h : Upper (Large L)) :
    Witness L := by
  obtain ⟨d, _, hm⟩ := (upper_large_iff_descending hL).mp h
  obtain ⟨N, hN, hc⟩ := hm 1
  have hpos : 0 < ((range N).filter (Descending L)).card := by
    by_contra! hz
    rw [show ((range N).filter (Descending L)).card = 0 by omega, Nat.mul_zero] at hc
    omega
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  exact ⟨a+L,(mem_filter.mp ha).2⟩

theorem H2_iff_no_seed_or_all_large :
    SeededH2 ↔ ¬ Width18 ∨ ∀ L ≥ 19, Upper (Large L) :=
  dichotomy_of_density_to_witness (fun _ hL => large_density_implies_witness (by omega))

theorem H2_iff_no_seed_or_all_squares :
    SeededH2 ↔ ¬ Width18 ∨ ∀ L ≥ 19, Upper (Square L) := by
  rw [H2_iff_no_seed_or_all_large]
  exact or_congr_right <| forall_congr' fun L => forall_congr' fun hL =>
    upper_large_iff_square (by omega)

theorem H2_iff_no_seed_or_all_descending :
    SeededH2 ↔ ¬ Width18 ∨ ∀ L ≥ 19, Upper (Descending L) := by
  rw [H2_iff_no_seed_or_all_large]
  exact or_congr_right <| forall_congr' fun L => forall_congr' fun hL =>
    upper_large_iff_descending (by omega)

theorem H2_iff_no_seed_or_all_selfRuns :
    SeededH2 ↔ ¬ Width18 ∨ ∀ L ≥ 19, Upper (SelfRun L) := by
  rw [H2_iff_no_seed_or_all_large]
  exact or_congr_right <| forall_congr' fun L => forall_congr' fun hL =>
    upper_large_iff_selfRun (by omega)

/-- A true seed together with the sibling yields the original unbounded
existence statement, including widths below the seed by truncation. -/
theorem seed_and_H2_imply_original (hw : Width18) (h : SeededH2) :
    ∀ k : ℕ, ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom := by
  obtain hno | hall := H2_iff_no_seed_or_all_large.mp h
  · exact (hno hw).elim
  · intro k
    let L := max (k+1) 19
    exact witness_truncate (le_max_left _ _)
      (large_density_implies_witness (L := L) (by dsimp [L]; omega) (hall L (le_max_right _ _)))

theorem not_H2_iff_seed_and_some_descending_density_fails :
    ¬ SeededH2 ↔ Width18 ∧ ∃ L ≥ 19, ¬ Upper (Descending L) := by
  classical
  rw [H2_iff_no_seed_or_all_descending]
  push Not
  rfl

end Erdos396.Seeded

#print axioms Erdos396.Seeded.upper_large_iff_square
#print axioms Erdos396.Seeded.upper_large_iff_descending
#print axioms Erdos396.Seeded.large_density_implies_witness
#print axioms Erdos396.Seeded.H2_iff_no_seed_or_all_large
#print axioms Erdos396.Seeded.H2_iff_no_seed_or_all_squares
#print axioms Erdos396.Seeded.H2_iff_no_seed_or_all_descending
#print axioms Erdos396.Seeded.H2_iff_no_seed_or_all_selfRuns
#print axioms Erdos396.Seeded.seed_and_H2_imply_original
#print axioms Erdos396.Seeded.not_H2_iff_seed_and_some_descending_density_fails
