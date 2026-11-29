import ConsecutiveSupply
import AnchorCrossing

/-! A single polynomial congruence, combined with widening ordinary witnesses,
can certify the original factorial-square conjecture. The argument only uses
the behavior of the zero residues of the chosen function. -/
namespace Erdos396.CongruenceSupply
open Erdos396.Progression Erdos396.AnchorCrossing Finset

/-- This property includes integer polynomials, taking absolute values if needed. -/
def RespectsRoots (f : ℕ → ℕ) : Prop := ∀ q x y : ℕ,
    x ≡ y [MOD q] → q ∣ f x → q ∣ f y

def RootSupply (f : ℕ → ℕ) : Prop := ∀ M q : ℕ, 0 < q →
  ∃ n, Descending M n ∧ q ∣ f (2*n)

theorem original_of_root_supply {f : ℕ → ℕ} (hf : RespectsRoots f)
    (hodd : ∀ h : ℕ, 0 < f (2*h+1)) (supply : RootSupply f) :
    type_of% @Erdos727.erdos_727 := by
  apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
  intro L
  let v := 1+∑ h ∈ range L, f (2*h+1)
  let w := 2*L+3
  let M := w*v+L+6
  obtain ⟨n,⟨hn,hw⟩,hroot⟩ := supply M (w.factorial^v) (pow_pos (Nat.factorial_pos _) _)
  have hML : L ≤ M := by dsimp [M]; omega
  have hM : 6 ≤ M := by dsimp [M]; omega
  refine ⟨n-L,?_⟩
  intro i hi
  let x := n-L+i+1
  change x ∣ x.centralBinom
  by_contra hfail
  have hleft : n-M < x := by dsimp [x]; omega
  have hxn : x ≤ n := by dsimp [x]; omega
  obtain ⟨p,y,hp,_,_,_,hxy,hyn,ha,_,hpl⟩ := failed_site_anchor hM hn hleft hxn hw hfail
  have hpw : p ≤ w := by dsimp [w,x] at *; omega
  have hpow : v ≤ M/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by
    have ht := Nat.mul_le_mul_right v hpw
    dsimp [M]; rw [Nat.mul_comm v p]; omega)
  have hd : p^v ∣ 2*y-1 := (Nat.pow_dvd_pow p (hpow.trans (le_max_right ..))).trans ha
  let t := n-y
  have hm : 2*n ≡ 2*t+1 [MOD p^v] := by
    have he : (2*y-1)+(2*t+1)=2*n := by dsimp [t,x] at *; omega
    simpa only [he,zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right (2*t+1)
  have hfx : p^v ∣ f (2*n) :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpw) v).trans hroot
  have lower := Nat.le_of_dvd (hodd t) (hf _ _ _ hm hfx)
  have ht : t ∈ range L := mem_range.mpr (by dsimp [t,x] at *; omega)
  have upper := single_le_sum (f:=fun h => f (2*h+1))
    (fun h (_ : h ∈ range L) => Nat.zero_le _) ht
  have hexp : v < p^v := (Nat.lt_pow_self hp.one_lt)
  dsimp only [v] at lower hexp
  omega

/-- An admissible congruence has an even representative in every modulus.
Every root supply for such a function is equivalent to the exact #727. -/
theorem original_iff_root_supply {f : ℕ → ℕ} (hf : RespectsRoots f)
    (hodd : ∀ h : ℕ, 0 < f (2*h+1))
    (adm : ∀ q : ℕ, 0 < q → ∃ r : ℕ, q ∣ f (2*r)) :
    (type_of% @Erdos727.erdos_727) ↔ RootSupply f := by
  refine ⟨?_,original_of_root_supply hf hodd⟩
  intro h M q hq
  obtain ⟨r,hr⟩ := adm q hq
  obtain ⟨n,hw,hn⟩ := all_residues h M q r hq
  exact ⟨n,hw,hf q _ _ (hn.symm.mul_left 2) hr⟩

end Erdos396.CongruenceSupply
#print axioms Erdos396.CongruenceSupply.original_of_root_supply
#print axioms Erdos396.CongruenceSupply.original_iff_root_supply
