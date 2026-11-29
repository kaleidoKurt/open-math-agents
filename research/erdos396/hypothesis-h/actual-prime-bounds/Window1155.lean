import TopCarry1155

open Polynomial Finset
namespace Erdos396.Top1155

/-- Tested at the ordinary integer quotient, with the actual complementary
factor obtained by integer division and both signs of the shifted window. -/
theorem actual_window {z : ℕ} (hz : 8≤z) (hz8 : (z:ℤ) ≡ -1 [ZMOD 8]) :
    let v := ((cyclotomic 2310 ℤ).eval (z:ℤ)).natAbs
    let y := (z^1155+1)/8
    ∀ p ∈ v.primeFactors, 400*(v/p)^2≤z →
      ∀ n ∈ Icc (y-z) (y+z), p ∣ n.centralBinom := by
  let v := ((cyclotomic 2310 ℤ).eval (z:ℤ)).natAbs
  let y := (z^1155+1)/8
  have hz' := (show (1:ℤ)<z by exact_mod_cast (by omega : 1 < z))
  have hpos := (cyclotomic_pos' 2310 hz').le
  have hv : (v:ℤ)=(cyclotomic 2310 ℤ).eval (z:ℤ) := by
    dsimp [v]
    rw [Int.natCast_natAbs,abs_of_nonneg hpos]
  have hn := (hz8.pow 1155).add (Int.ModEq.refl (1:ℤ))
  have hf : (8:ℤ) ∣ (z:ℤ)^1155+1 := Int.modEq_zero_iff_dvd.mp (by norm_num at hn;exact hn)
  have h8 : (8:ℕ)∣z^1155+1 := by exact_mod_cast hf
  have hY : y*8=z^1155+1 := Nat.div_mul_cancel h8
  have hzy : z≤y := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    have hh := pow_le_pow_right₀ (show 1≤z by omega) (by decide : 2≤1155)
    nlinarith only [hh,Nat.mul_le_mul_left z hz]
  change ∀ p ∈ v.primeFactors, 400*(v/p)^2≤z → ∀ n ∈ Icc (y-z) (y+z), p ∣ n.centralBinom
  intro p hp hsize n hwin
  change n ∈ Icc (y-z) (y+z) at hwin
  obtain ⟨hn0,hn1⟩ := mem_Icc.mp hwin
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hrow : (cyclotomic 2310 ℤ).eval (z:ℤ)= ((v/p:ℕ):ℤ)*(p:ℤ) := by
    rw [←hv,←Nat.cast_mul,Nat.div_mul_cancel hpd]
  have hsite : (8:ℤ)*(n:ℤ) = 1*((z:ℤ)^1155+1)+8*((n:ℤ)-(y:ℤ)) := by
    have hy : (y:ℤ)*8=(z:ℤ)^1155+1 := by exact_mod_cast hY
    linarith
  exact (prime_carry (A:=1) hz (by decide) (Int.ModEq.refl _) hz8 hpr hrow
    (by simpa using hsize) (abs_le.mpr ⟨by omega,by omega⟩) hsite).2

end Erdos396.Top1155
#print axioms Erdos396.Top1155.actual_window
