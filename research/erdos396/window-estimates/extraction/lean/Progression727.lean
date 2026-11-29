import ProgressionCover
import Aligned727

/-! Transfer of ordinary descending progressions to the exact pinned Erdős 727 proposition.
The one arithmetic covering input is separately identified. For the converse we use the
previously verified complete descending blocks inside nested factorial-square witnesses. -/
namespace Erdos396.Progression
open Finset

/-- Ordinary descending divisibility with the positive-factor endpoint constraint. -/
def Descending (M n : ℕ) : Prop := M ≤ n ∧ n.descFactorial M ∣ n.centralBinom

/-- An interval of L consecutive self-dividing sites inside the final M sites at n. -/
def HasRunIn (n M L : ℕ) : Prop := ∃ a : ℕ, n-M ≤ a ∧ a+L ≤ n ∧
  ∀ i : ℕ, i < L → a+i+1 ∣ (a+i+1).centralBinom

/-- The bounded-prime arithmetic input. The constants are independent of n. -/
def BoundedCoverInput : Prop := ∀ L : ℕ, 0 < L → ∃ M T : ℕ, L ≤ M ∧
  ∀ n : ℕ, Descending M n → ¬ HasRunIn n M L →
    ∃ j < M, ∃ p ≤ T, p.Prime ∧ (n-j).centralBinom.factorization p < M

/-- Arbitrarily long positive-step progressions at cofinally many fixed widths.
The step and initial endpoint may depend on the width and progression length. -/
def ProgressionsAtCofinalWidths : Prop := ∀ K : ℕ, ∃ W ≥ K, ∀ H : ℕ,
  ∃ a d : ℕ, 0 < d ∧ ∀ i < H, Descending W (a+d*i)

theorem descending_mono {M W n : ℕ} (h : M ≤ W) (hn : Descending W n) : Descending M n := by
  refine ⟨h.trans hn.1,Dvd.dvd.trans ?_ hn.2⟩
  rw [← Nat.descFactorial_mul_descFactorial (n:=n) h]
  exact dvd_mul_left ..

/-- Along any positive-step progression one whole class of indices recovers a shorter
self-dividing run at every ordinary descending endpoint in that class. -/
theorem uniform_run_subprogression_of_cover (hcover : BoundedCoverInput)
    (L : ℕ) (hL : 0 < L) :
    ∃ M ≥ L, ∃ Q > 0, ∀ a d : ℕ, 0 < d → ∃ u < Q, ∀ s : ℕ,
      Descending M (a+d*(u+Q*s)) → HasRunIn (a+d*(u+Q*s)) M L := by
  classical
  obtain ⟨M,T,hLM,hcover⟩ := hcover L hL
  let P := (range (T+1)).filter Nat.Prime
  let S := P.product (range M)
  have hS : ∀ c ∈ S, c.1.Prime := fun c hc => (mem_filter.mp (mem_product.mp hc).1).2
  refine ⟨M,hLM,∏ c ∈ S, c.1^M,Finset.prod_pos (fun c hc => pow_pos (hS c hc).pos M),?_⟩
  intro a d hd
  obtain ⟨u,hu,he⟩ := escape_finite S M hS a d hd
  refine ⟨u,hu,?_⟩
  intro s hn
  by_contra hh
  obtain ⟨j,hj,p,hpT,hp,hbad⟩ := hcover _ hn hh
  have hmem : (p,j) ∈ S := mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩,mem_range.mpr hj⟩
  exact he s (p,j) hmem ⟨(Nat.le_of_lt hj).trans hn.1,hbad⟩

theorem erdos727_of_progressions (hcover : BoundedCoverInput)
    (hrich : ProgressionsAtCofinalWidths) : type_of% @Erdos727.erdos_727 := by
  apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
  intro L
  by_cases hL : L = 0
  · exact ⟨0,by omega⟩
  obtain ⟨M,_,Q,_,uniform⟩ := uniform_run_subprogression_of_cover hcover L (by omega)
  obtain ⟨W,hW,hap⟩ := hrich M
  obtain ⟨a,d,hd,ha⟩ := hap Q
  obtain ⟨u,hu,hs⟩ := uniform a d hd
  have hn := descending_mono hW (ha u hu)
  obtain ⟨v,_,_,hv⟩ := hs 0 (by simpa using hn)
  exact ⟨v,hv⟩

/-- Iterated central-binomial recurrence with the odd factors suppressed. -/
private theorem central_dvd_advanced (a L : ℕ) :
    a.centralBinom ∣ (a+L).descFactorial L * (a+L).centralBinom := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.add_succ,Nat.succ_descFactorial_succ]
    rw [show (a+L+1)*(a+L).descFactorial L*(a+L+1).centralBinom =
      (a+L).descFactorial L*((a+L+1)*(a+L+1).centralBinom) by ring,
      Nat.succ_mul_centralBinom_succ]
    rw [show (a+L).descFactorial L*(2*(2*(a+L)+1)*(a+L).centralBinom) =
      (2*(2*(a+L)+1))*((a+L).descFactorial L*(a+L).centralBinom) by ring]
    exact ih.trans (dvd_mul_left ..)

/-- The reverse implication is unconditional and already provides step one. -/
theorem progressions_of_erdos727 (h : type_of% @Erdos727.erdos_727) :
    ProgressionsAtCofinalWidths := by
  intro K
  refine ⟨K,le_rfl,?_⟩
  intro H
  obtain ⟨A,_,hA⟩ := Erdos727.Aligned.arbitrarily_long_square_blocks h K H 0
  refine ⟨A+K,1,by decide,?_⟩
  intro i hi
  let a := A+i
  have hh := (Erdos727.Aligned.factorial_iff_square_window a K).mp (hA i hi.le)
  have hpos : 0 < (a+K).descFactorial K := Nat.descFactorial_pos.mpr (by omega)
  rw [pow_two] at hh
  have hd := (Nat.mul_dvd_mul_iff_left hpos).mp (hh.trans (central_dvd_advanced a K))
  have heq : A+K+1*i = a+K := by dsimp [a]; omega
  exact ⟨by omega,heq ▸ hd⟩

theorem erdos727_iff_progressions (hcover : BoundedCoverInput) :
    (type_of% @Erdos727.erdos_727) ↔ ProgressionsAtCofinalWidths :=
  ⟨progressions_of_erdos727,erdos727_of_progressions hcover⟩

end Erdos396.Progression
#print axioms Erdos396.Progression.erdos727_of_progressions
#print axioms Erdos396.Progression.progressions_of_erdos727
#print axioms Erdos396.Progression.erdos727_iff_progressions
