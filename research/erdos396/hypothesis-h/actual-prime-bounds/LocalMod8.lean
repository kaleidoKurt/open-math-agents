import InteriorPrime

namespace Erdos396.InteriorPrime

theorem unit_square {b : ℤ} (ho : Odd b) : b^2 ≡ 1 [ZMOD 8] := by
  let r := b % 8
  have hb : b ≡ r [ZMOD 8] := by simp [r,Int.ModEq]
  have hr : 0≤r ∧ r<8 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have h2 := hb.of_dvd (by decide : (2:ℤ)∣8)
  obtain ⟨c,hc⟩ := ho
  change b%2=r%2 at h2
  have cases : r=1 ∨ r=3 ∨ r=5 ∨ r=7 := by omega
  apply (hb.pow 2).trans
  rcases cases with h|h|h|h <;> rw [h] <;> decide

theorem odd_factor_of_phase {b p : ℤ} (h : b*p ≡ 1 [ZMOD 8]) : Odd b := by
  have h2 := h.of_dvd (by decide : (2:ℤ)∣8)
  change (b*p)%2=1%2 at h2
  rw [Int.mul_emod] at h2
  by_contra hn
  obtain ⟨q,hq⟩ := Int.not_odd_iff_even.mp hn
  have he : b%2=0 := by omega
  rw [he] at h2
  norm_num at h2

end Erdos396.InteriorPrime
