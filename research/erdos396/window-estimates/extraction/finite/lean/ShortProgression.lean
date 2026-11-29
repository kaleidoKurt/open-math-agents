import DigitWords
import TopWindow

/-! Finite carry counts on arithmetic progressions. All inequalities are integer-valued. -/
namespace Erdos396.ShortWindow
open Finset Erdos396.TopWindow Erdos396.IntervalDeficiency

def sparse (p b H a d : ℕ) := (range H).filter (fun i => carries p (a+d*i)<b)

/-- Every bad progression index maps to its block number and its weak digit word.
The prime-power part of the common difference only changes the digit block's height. -/
theorem progression_fibers {p : ℕ} (hp : p.Prime) (m b H a d : ℕ) (hd : 0<d) :
    (sparse p b H a d).card ≤ (H/p^m+1)*(weakWords p m b).card := by
  obtain ⟨e,u,hu,hdu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.ne_one
  let q := p^m
  let v := a/p^e
  have hc : q.Coprime u := (hp.coprime_iff_not_dvd.mpr hu).pow_left _
  have hq : 0<q := pow_pos hp.pos _
  have he : 0<p^e := pow_pos hp.pos _
  have hword (i : ℕ) : (a+d*i)/p^e = v+u*i := by
    rw [hdu,mul_assoc,Nat.add_mul_div_left _ _ he]
  change (sparse p b H a d).card ≤ (H/q+1)*(weakWords p m b).card
  rw [←card_range (H/q+1),←card_product]
  apply card_le_card_of_injOn (fun i => (i/q,(v+u*i)%q))
  · intro i hi
    obtain ⟨hi,hbad⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    have hstrong := strong_block_le hp (a+d*i) e m
    rw [hword] at hstrong
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi'.le)),
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),hstrong.trans_lt hbad⟩⟩
  · intro i _ j _ hij
    have heq : i/q=j/q := congrArg Prod.fst hij
    have hres : v+u*i ≡ v+u*j [MOD q] := congrArg Prod.snd hij
    have hmod : i%q=j%q := (Nat.ModEq.add_left_cancel' v hres).cancel_left_of_coprime hc
    have hh := Nat.mod_add_div i q
    rw [heq,hmod,Nat.mod_add_div] at hh
    exact hh.symm

/-- Uniform in the offset and in every positive common difference. -/
theorem short_site_bound {p : ℕ} (hp : p.Prime) (ho : p≠2)
    (m b H a d : ℕ) (hd : 0<d) (hm : p^m≤H) :
    6^m*(sparse p b H a d).card ≤ 2*H*2^b*5^m := by
  let c := H/p^m+1
  have h3 : 3≤p := by have := hp.two_le; omega
  have hq : 0<p^m := pow_pos hp.pos _
  have hc : c*p^m ≤ 2*H := by
    have hh := Nat.div_mul_le_self H (p^m)
    dsimp [c]; rw [Nat.add_mul,one_mul]; omega
  calc
    _ ≤ 6^m*(c*(weakWords p m b).card) :=
      Nat.mul_le_mul_left _ (progression_fibers hp m b H a d hd)
    _ = c*(6^m*(weakWords p m b).card) := by ac_rfl
    _ ≤ c*(2^b*(5*p)^m) := Nat.mul_le_mul_left _ (weak_words_bound h3 m b)
    _ = c*p^m*2^b*5^m := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.progression_fibers
#print axioms Erdos396.ShortWindow.short_site_bound
