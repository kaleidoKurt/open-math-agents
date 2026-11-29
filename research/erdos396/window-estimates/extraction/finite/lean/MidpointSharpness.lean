import MidpointEndpoint
import MidpointNecessity

/-! An exact criterion for the existence of even one residue that protects
the whole window at a given prime. This is a local logical implication. -/
namespace Erdos396.Midpoint
open Finset Erdos396.AnchorCrossing

def Protected (p L q r : ℕ) : Prop :=
  ∀ n≥L, n ≡ r [MOD q] → (n.descFactorial L).factorization p ≤ carries p n →
  ∀ j<L, (n-j).factorization p ≤ carries p (n-j)

theorem exists_protected_iff {p L e : ℕ} (hp : p.Prime) (ho : p≠2) :
    (∃ r<p^e, Protected p L (p^e) r) ↔ L≤p^e+(p-1)/2 := by
  constructor
  · rintro ⟨r,_,hr⟩
    by_contra! hs
    obtain ⟨n,_,hn,hm,hd,j,hj,hdiv,hzero,_⟩ :=
      Erdos396.MidpointNecessity.local_counterexamples hp ho hs r L
    have hval := hp.factorization_pos_of_dvd (by omega : n-j≠0) hdiv
    have hh := hr n hn hm hd j hj
    omega
  · intro hl
    obtain ⟨r,hr⟩ := (hp.odd_of_ne_two ho).pow (n:=e)
    refine ⟨r,by omega,?_⟩
    intro n hn hm hd j hj
    have hc := (hm.mul_left 2).add_right 1
    rw [←hr] at hc
    have hmod : p^e∣2*n+1 := Nat.modEq_zero_iff_dvd.mp
      (hc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have hxd : n-j∣n.descFactorial L := by
      rw [Nat.descFactorial_eq_prod_range]
      exact dvd_prod_of_mem (fun i => n-i) (mem_range.mpr hj)
    have hfull := (Nat.factorization_le_iff_dvd (by omega : n-j≠0)
      (Nat.descFactorial_pos.mpr hn).ne').mpr hxd p
    by_contra! hbad
    have hpos : 0<(n-j).factorization p := by omega
    have hpdiv := Nat.dvd_of_factorization_pos hpos.ne'
    have hf := first_possible_loss hp ho hmod hpdiv (Nat.sub_le ..) (hbad.trans_le (hfull.trans hd))
    omega

end Erdos396.Midpoint
#print axioms Erdos396.Midpoint.exists_protected_iff
