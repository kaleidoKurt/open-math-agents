import Signs165

/-! Deterministic carries for individual prime divisors, with a cofactor and multiplicity test. -/
open Polynomial Erdos396.PrimeRemainder
namespace Erdos396.Rows165

private theorem parameters {h : ℕ} (hd : h∣165) : 0 < level h ∧ 0 < coef h := by
  have hh : h ∈ (165:ℕ).divisors := Nat.mem_divisors.mpr ⟨hd,by decide⟩
  rw [show (165:ℕ).divisors = {1,3,5,11,15,33,55,165} by decide] at hh
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- Scale J independently of the multiplicity of p in H. -/
theorem actual_prime_carries {h z A b p e J w s : ℕ} {shift : ℤ}
    (hd : h∣165) (hz : 8≤z) (ha : 0<A) (hp : p.Prime)
    (hrow : (cyclotomic (2*h) ℤ).eval (z:ℤ) = b*(p:ℤ)^e)
    (hsite : (s:ℤ) = A*((z:ℤ)^165+1)+shift) (hshift : |shift|≤(z:ℤ))
    (hJ : 0 < J) (hlevels : J+w ≤ e * level h+1)
    (hc : 8 * (A:ℤ) * coef h * (b:ℤ)^(level h) * (p:ℤ)^(e*level h-J) ≤ (z:ℤ)^(drop h))
    (hw : 0<w) : w ≤ s.centralBinom.factorization p := by
  let H := (cyclotomic (2*h) ℤ).eval (z:ℤ)
  let R := Erdos396.Horner.ev (z:ℤ) (remn h)
  let k := level h
  let D := drop h
  have hK : J ≤ e*k := by dsimp [k]; omega
  have hdiv : (p:ℤ)^e ∣ H := ⟨(b:ℤ),by simpa [H,mul_comm] using hrow⟩
  obtain ⟨hf,hR,hu,_⟩ := remainder_bounds hd (by exact_mod_cast hz : (8:ℤ) ≤ z)
  change (z:ℤ)^165+1 = _*H^k+R at hf
  change (z:ℤ) < -R at hR
  change (-R)*(z:ℤ)^D < 2*coef h*H^k at hu
  have hzpos : (0:ℤ) < z := by exact_mod_cast (by omega : 0 < z)
  have hA : (0:ℤ) < A := by exact_mod_cast ha
  have heq : (s:ℤ) = ((A:ℤ)*Erdos396.Horner.ev (z:ℤ) (quot h))*H^k+((A:ℤ)*R+shift) := by
    rw [hsite,hf]; ring
  have hshift_neg : (A:ℤ)*R+shift < 0 := by
    have := le_abs_self shift
    have h := mul_nonneg (show 0 ≤ (A:ℤ)-1 by omega) (show 0 ≤ -R by omega)
    nlinarith
  have hsmall : 2*|(A:ℤ)*R+shift| ≤ 4*(A:ℤ)*(-R) := by
    rw [abs_of_neg hshift_neg]
    have := neg_abs_le shift
    have := mul_nonneg (show 0 ≤ (A:ℤ)-1 by omega) (show 0 ≤ -R by omega)
    nlinarith
  have hpz : (0:ℤ)<p := by exact_mod_cast hp.pos
  have hbig : 4*(A:ℤ)*(-R) ≤ (p:ℤ)^J := by
    apply le_of_lt
    apply (mul_lt_mul_iff_left₀ (pow_pos hzpos D)).mp
    calc
      4*(A:ℤ)*(-R)*(z:ℤ)^D = (4*(A:ℤ))*((-R)*(z:ℤ)^D) := by ring
      _ < 4*A*(2*coef h*H^k) := mul_lt_mul_of_pos_left hu (by positivity)
      _ = (8*A*coef h*(b:ℤ)^k*(p:ℤ)^(e*k-J)) * (p:ℤ)^J := by
        change H = _ at hrow
        rw [hrow,mul_pow,← pow_mul]
        have eq := pow_add (p:ℤ) (e*k-J) J
        rw [Nat.sub_add_cancel hK] at eq
        rw [eq]; ring
      _ ≤ (z:ℤ)^D*(p:ℤ)^J := mul_le_mul_of_nonneg_right hc (pow_nonneg hpz.le J)
      _ = (p:ℤ)^J*(z:ℤ)^D := mul_comm _ _
  exact carry_block hp hdiv heq hJ hlevels hshift_neg (hsmall.trans hbig)

/-- A single large prime factor of any one of the eight composite rows. -/
theorem single_large_prime {h z A b p s : ℕ} {shift : ℤ}
    (hd : h∣165) (hz : 8≤z) (ha : 0<A) (hp : p.Prime)
    (hrow : (cyclotomic (2*h) ℤ).eval (z:ℤ) = b*(p:ℤ))
    (hsite : (s:ℤ) = A*((z:ℤ)^165+1)+shift) (hshift : |shift|≤(z:ℤ))
    (hc : 8 * (A:ℤ) * coef h * (b:ℤ)^(level h) ≤ (z:ℤ)^(drop h)) :
    1 ≤ s.centralBinom.factorization p := by
  apply actual_prime_carries (e:=1) (J:=level h) hd hz ha hp (by simpa using hrow) hsite hshift
    (parameters hd).1 (by simp) (by simpa using hc) (by decide)

end Erdos396.Rows165
#print axioms Erdos396.Rows165.actual_prime_carries
#print axioms Erdos396.Rows165.single_large_prime
