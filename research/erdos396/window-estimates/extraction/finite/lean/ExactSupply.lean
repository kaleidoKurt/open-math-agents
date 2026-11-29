import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2_H2_R1
import PeriodicAnchors
import SalofeNamed

/-! Exact integration check for the residual periodic population. The congruence
lemma uses the same proof as the finite endpoint submission. The concrete
width-18 endpoint is Salofe's PR 58665. The implication to #396 uses the
aligned-run argument including GlobalARB's PR 52970. -/
namespace Erdos396.ExactPeriodicSupply

abbrev Supply := OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2_H2_R1.H2

/-- A definitional equality check between the independent research development
and the exact proposed direct proof. The lower bound accounts for subtraction
in naturals at the start of the window. -/
theorem allowed_iff {H M n : ℕ} (hn : M≤n) :
    n%PeriodicAnchors.period H M∉PeriodicAnchors.forbidden H M ↔
      ∀ p : ℕ, p.Prime → p≠2 → p≤2*M-3 → ∀ u<M-1,
        ¬p^(max (H/p) (1+(H-M)/p))∣2*(n-u)-1 := by
  have hc : n%PeriodicAnchors.period H M∈PeriodicAnchors.forbidden H M ↔
      ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p≤2*M-3 ∧ ∃ u<M-1,
        p^(max (H/p) (1+(H-M)/p))∣2*(n-u)-1 :=
    Erdos396.PeriodicAnchors.forbidden_iff_anchor hn
  constructor
  · intro h p hp ho hb u hu hd
    exact h (hc.mpr ⟨p,hp,ho,hb,u,hu,hd⟩)
  · intro h hf
    obtain ⟨p,hp,ho,hb,u,hu,hd⟩ := hc.mp hf
    exact h p hp ho hb u hu hd

theorem supply_iff_727 : Supply ↔ (type_of% @Erdos727.erdos_727) := by
  rw [PeriodicAnchors.erdos727_iff_good_residues]
  constructor
  · intro h K
    obtain ⟨M,hM,n,hn,hd,ha⟩ := h (max 2 K)
    have h2 : 2≤M := (le_max_left ..).trans hM
    exact ⟨M,(le_max_right ..).trans hM,n,⟨hn,hd⟩,(allowed_iff (by omega : M≤n)).mpr ha⟩
  · intro h K
    obtain ⟨M,hM,n,⟨hn,hd⟩,ha⟩ := h (max 2 K)
    have h2 : 2≤M := (le_max_left ..).trans hM
    exact ⟨M,(le_max_right ..).trans hM,n,hn,hd,(allowed_iff (by omega : M≤n)).mp ha⟩

theorem supply_implies_396 : Supply → (type_of% @Erdos396.erdos_396) :=
  fun h => Erdos727.Aligned.erdos727_implies_396 (supply_iff_727.mp h)

/-- The lower-bound requests with K≤7 all have the same certified
endpoint. This checks the new congruence conditions directly. -/
theorem supplied_through_seven (K : ℕ) (hK : K≤7) :
    ∃ M≥K, ∃ n : ℕ, let H := 3*(M-1)
      H≤n ∧ n.descFactorial H∣n.centralBinom ∧
      ∀ p : ℕ, p.Prime → p≠2 → p≤2*M-3 → ∀ u<M-1,
        ¬p^(max (H/p) (1+(H-M)/p))∣2*(n-u)-1 := by
  let n := 70020105129170771310930252
  have hc : ∀ p∈(Nat.primesLE 11).erase 2, ∀ u∈Finset.range 6,
      ¬p^(max (18/p) (1+11/p))∣2*(n-u)-1 := by decide +kernel
  refine ⟨7,hK,n,by decide,OMA.Helpers.erdos396_main,?_⟩
  intro p hp ho hb u hu
  exact hc p (Finset.mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨hb,hp⟩⟩) u (Finset.mem_range.mpr hu)

/-- Already the single K=8 request forces an ordinary width-21 endpoint,
with the width-19 condition following by truncation at the same endpoint. -/
theorem eight_requires_twenty_one (h :
    ∃ M≥8, ∃ n : ℕ, let H := 3*(M-1)
      H≤n ∧ n.descFactorial H∣n.centralBinom ∧
      ∀ p : ℕ, p.Prime → p≠2 → p≤2*M-3 → ∀ u<M-1,
        ¬p^(max (H/p) (1+(H-M)/p))∣2*(n-u)-1) :
    ∃ n : ℕ, 21≤n ∧ n.descFactorial 21∣n.centralBinom ∧ n.descFactorial 19∣n.centralBinom := by
  obtain ⟨M,hM,n,hn,hd,_⟩ := h
  have h21 := Progression.descending_mono (show 21≤3*(M-1) by omega) (n:=n) ⟨hn,hd⟩
  exact ⟨n,h21.1,h21.2,(Progression.descending_mono (by decide : 19≤21) h21).2⟩

end Erdos396.ExactPeriodicSupply

example : _root_.OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2_H2_R1.H2 ↔
    (type_of% @_root_.Erdos727.erdos_727) := @_root_.Erdos396.ExactPeriodicSupply.supply_iff_727
example : _root_.OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2_H2_R1.H2 →
    (type_of% @_root_.Erdos396.erdos_396) := @_root_.Erdos396.ExactPeriodicSupply.supply_implies_396

#print axioms Erdos396.ExactPeriodicSupply.allowed_iff
#print axioms Erdos396.ExactPeriodicSupply.supply_iff_727
#print axioms Erdos396.ExactPeriodicSupply.supply_implies_396
#print axioms Erdos396.ExactPeriodicSupply.supplied_through_seven
#print axioms Erdos396.ExactPeriodicSupply.eight_requires_twenty_one
