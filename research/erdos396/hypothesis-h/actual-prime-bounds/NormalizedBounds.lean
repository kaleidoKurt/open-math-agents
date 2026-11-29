import LocalMod8

namespace Erdos396.InteriorPrime

theorem cofactor_threshold {z A b p n : ℕ} {j H Q R f : ℤ}
    (hz : 8 ≤ z) (hA : 0<A) (hp : p.Prime)
    (hnH : H=(b:ℤ)*p) (hsize : 400*A*b^2≤z) (hshift : |j|≤(z:ℤ))
    (hsite : 8*(n:ℤ)=A*f+8*j) (hf : f=Q*H^2+R)
    (hlo : 8*(z:ℤ) < R) (hup : (z:ℤ)*R<394*H^2) (hguard : (z:ℤ)^3<H^2)
    (phase : (8:ℤ) ≤ 2*(((A:ℤ)*(b:ℤ)^2*Q)%8)) :
    p^2 ≤ 2*(n%p^2) ∧ p ∣ n.centralBinom := by
  let zz := (z:ℤ)
  let P := (p:ℤ)^2
  have hz' : (8:ℤ) ≤ zz := by dsimp [zz]; exact_mod_cast hz
  have hA' : (0:ℤ)<A := by exact_mod_cast hA
  have hp' : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hZ : 0<zz := by omega
  have hs : (400:ℤ)*A*(b:ℤ)^2 ≤ zz := by dsimp [zz]; exact_mod_cast hsize
  have hP : 0<P := sq_pos_of_pos hp'
  have h0 : 0 ≤ (A:ℤ)*R+8*j := by
    have ha := mul_nonneg (show 0≤(A:ℤ)-1 by omega) (show 0≤R by omega)
    have := neg_abs_le j
    change |j|≤zz at hshift
    nlinarith
  have hPlarge : 3200*zz < P := by
    apply (mul_lt_mul_iff_left₀ hZ).mp
    have h8z : 8*zz^2 ≤ zz^3 := by
      nlinarith only [mul_le_mul_of_nonneg_right hz' (sq_nonneg zz)]
    have h400 := mul_lt_mul_of_pos_left hguard (by decide : (0:ℤ)<400)
    rw [hnH,mul_pow] at h400
    have hsz : 400*(b:ℤ)^2 ≤ zz := by
      have hh := mul_nonneg (show 0 ≤ (A:ℤ)-1 by omega) (sq_nonneg (b:ℤ))
      nlinarith only [hh,hs]
    have hb := mul_le_mul_of_nonneg_right hsz (sq_nonneg (p:ℤ))
    dsimp [P]
    nlinarith only [h8z,h400,hb]
  have hE : (A:ℤ)*R+8*j < P := by
    have ha := mul_lt_mul_of_pos_left hup hA'
    rw [hnH,mul_pow] at ha
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (p:ℤ))
    have hh' : 400*((A:ℤ)*R) < 394*P := by
      apply (mul_lt_mul_iff_left₀ hZ).mp
      dsimp [P]
      nlinarith only [ha,hh]
    have hj : j ≤ zz := (le_abs_self j).trans hshift
    linarith
  have hc := positive_error (M:=8) (by decide) hp (by decide : 0<2) hsite hf hnH phase h0 hE
  exact ⟨hc.1,(hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mpr hc.2⟩

end Erdos396.InteriorPrime
#print axioms Erdos396.InteriorPrime.cofactor_threshold
