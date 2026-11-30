import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2
import Mathlib

/-! An explicit pair of unbounded squarefree congruent-number families.
The primitive triangle with parameter 2p gives area 2p(2p-1)(2p+1).
Removing its square factor preserves the prime p and the residue modulo eight. -/

namespace BSDEvenTriangleFamilies

theorem triangle_of_area {n d p : ℕ} (hd : 0<d) (hp : 0<p)
    (he : d^2*n = 2*p*(2*p-1)*(2*p+1)) : CongruentNumber.congruentNumber n := by
  have h1 : 1 ≤ 2*p := by omega
  have hr := congrArg (fun q : ℕ ↦ (q:ℚ)) he
  push_cast [Nat.cast_sub h1] at hr
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨((2*(p:ℚ))^2-1)/d, 4*(p:ℚ)/d, ((2*(p:ℚ))^2+1)/d, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    nlinarith only [hr]

theorem squarefree_area (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    ∃ n d : ℕ, 0 < n ∧ 0 < d ∧ d^2*n = 2*p*(2*p-1)*(2*p+1) ∧ Squarefree n ∧
      p ∣ n ∧ n%8=(6*p)%8 ∧ CongruentNumber.congruentNumber n := by
  have h2 : 2 ≤ p := hp.two_le
  have hne : p ≠ 2 := by intro h; subst p; exact (by decide : ¬ Odd 2) ho
  have hl : 0 < 2*p-1 := by omega
  obtain ⟨n,d,hn,hd,he,hs⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0<2*p*(2*p-1)*(2*p+1) by positivity)
  have hdiv : p ∣ 2*p := dvd_mul_left p 2
  have hsmall : ¬ p ∣ 2 := by intro h; have := Nat.le_of_dvd (by decide : 0<2) h; omega
  have hneg : ¬ p ∣ 2*p-1 := by
    intro h
    have h' := Nat.dvd_sub hdiv h
    rw [show 2*p-(2*p-1)=1 by omega] at h'
    exact hp.not_dvd_one h'
  have hpos : ¬ p ∣ 2*p+1 := by
    intro h
    have h' := Nat.dvd_sub h hdiv
    rw [show 2*p+1-2*p=1 by omega] at h'
    exact hp.not_dvd_one h'
  have hsq : ¬ p*p ∣ 2*p*(2*p-1)*(2*p+1) := by
    rw [show 2*p*(2*p-1)*(2*p+1) = p*(2*(2*p-1)*(2*p+1)) by ring,
      Nat.mul_dvd_mul_iff_left hp.pos]
    intro h
    rcases hp.dvd_mul.mp h with h' | h'
    · exact (hp.dvd_mul.mp h').elim hsmall hneg
    · exact hpos h'
  have hpn : p ∣ n := by
    have hh : p ∣ d^2*n := he ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _
    rcases hp.dvd_mul.mp hh with h | h
    · obtain ⟨t,ht⟩ := hp.dvd_of_dvd_pow h
      apply False.elim (hsq ?_)
      exact ⟨t^2*n, by rw [← he,ht]; ring⟩
    · exact h
  have hmod : n%8=(6*p)%8 := by
    have hc := congrArg (fun q : ℕ ↦ (q:ZMod 8)) he
    push_cast [Nat.cast_sub (by omega : 1≤2*p)] at hc
    obtain ⟨k,hk⟩ := ho
    have hp8 : (p:ZMod 8) = 2*(k:ZMod 8)+1 := by simpa using congrArg (fun v : ℕ ↦ (v : ZMod 8)) hk
    rw [hp8] at hc
    have test : ∀ x u v : ZMod 8, u^2*v=2*(2*x+1)*(2*(2*x+1)-1)*(2*(2*x+1)+1) →
        v=6*(2*x+1) := by decide
    have h8 := test k d n hc
    rw [← hp8] at h8
    exact (ZMod.natCast_eq_natCast_iff ..).mp (show (n:ZMod 8)=((6*p:ℕ):ZMod 8) by simpa using h8)
  exact ⟨n,d,hn,hd,he,hs,hpn,hmod,triangle_of_area hd hp.pos he⟩

/-- Arbitrarily large even squarefree areas occur in each of the two
possible residue classes modulo eight. -/
theorem unbounded_in_each_class (r B : ℕ) (hr : r=2 ∨ r=6) :
    ∃ n > B, Squarefree n ∧ n%8=r ∧ CongruentNumber.congruentNumber n := by
  let a : ℕ := if r=2 then 3 else 1
  have hcop : a.Coprime 4 := by rcases hr with h|h <;> subst r <;> decide
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq B (by decide : 4≠0) hcop
  change p%4=a%4 at hmod
  have hpcond : p%4=3 ∧ r=2 ∨ p%4=1 ∧ r=6 := by
    rcases hr with h|h <;> subst r <;> simp_all [a]
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨n,d,hn,_,_,hs,hdiv,h8,htri⟩ := squarefree_area p hpr hodd
  have hpn := Nat.le_of_dvd hn hdiv
  exact ⟨n,by omega,hs,by omega,htri⟩

end BSDEvenTriangleFamilies

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R2.H2 := by
  exact BSDEvenTriangleFamilies.squarefree_area
