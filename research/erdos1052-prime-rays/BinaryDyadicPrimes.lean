import Mathlib

/-! Binary seeds at distinct 2-adic scales have no common factor. The
prime-size estimate specializes Mathlib's generalized Fermat divisor theorem. -/
namespace BinaryDyadicPrimes

private theorem seed_odd {a : ℕ} (ap : 0<a) : Odd (2^a+1) :=
  (even_two.pow_of_ne_zero ap.ne').add_odd odd_one

private theorem split_odd {a : ℕ} (ap : 0<a) : Odd (ordCompl[2] a) :=
  Nat.not_even_iff_odd.mp (fun ev=>Nat.not_dvd_ordCompl Nat.prime_two ap.ne' (even_iff_two_dvd.mp ev))

theorem large_divisor {p a : ℕ} (hp : p.Prime) (ap : 0<a) (dv : p∣2^a+1) :
    2^(a.factorization 2+1)<p := by
  have np : p≠2 := by rintro rfl; exact Nat.not_even_iff_odd.mpr (seed_odd ap) (even_iff_two_dvd.mpr dv)
  have z := Nat.ordProj_mul_ordCompl_eq_self a 2
  have divides : p∣(2^(ordCompl[2] a))^(2^a.factorization 2)+1 := by
    rw [←pow_mul,Nat.mul_comm,show 2^a.factorization 2*ordCompl[2] a=a from z]
    exact dv
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp np divides
  have pk : 0<k := by by_contra! no;have := hp.two_le;simp_all
  have le := Nat.le_mul_of_pos_left (2^(a.factorization 2+1)) pk
  omega

private theorem exact_order {p v : ℕ} [Fact p.Prime] [Fact (2<p)] {z : ZMod p}
    (hz : z^(2^v)=-1) : orderOf z=2^(v+1) := by
  apply orderOf_eq_prime_pow
  · rw [hz];exact ZMod.neg_one_ne_one
  · rw [pow_succ,pow_mul,hz,neg_one_sq]

theorem different_scales {a b : ℕ} (ap : 0<a) (bp : 0<b) (ne : a.factorization 2≠b.factorization 2) :
    (2^a+1).Coprime (2^b+1) := by
  by_contra no
  obtain ⟨p,prime,pa,pb⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  have np : p≠2 := by rintro rfl; exact Nat.not_even_iff_odd.mpr (seed_odd ap) (even_iff_two_dvd.mpr pa)
  have : Fact p.Prime := ⟨prime⟩
  have : Fact (2<p) := ⟨lt_of_le_of_ne prime.two_le np.symm⟩
  have lift (j : ℕ) (dv : p∣2^j+1) {k : ℕ} (ok : Odd k) : (2 : ZMod p)^(j*k)=-1 := by
    have hj : (2 : ZMod p)^j=-1 := by
      rw [eq_neg_iff_add_eq_zero]
      exact_mod_cast (ZMod.natCast_eq_zero_iff (2^j+1) p).2 dv
    rw [pow_mul,hj,ok.neg_one_pow]
  let m := ordCompl[2] a
  let n := ordCompl[2] b
  let z := (2 : ZMod p)^(m*n)
  have za : z^(2^a.factorization 2)=-1 := by
    change ((2 : ZMod p)^(m*n))^_= _
    rw [←pow_mul,show (m*n)*2^a.factorization 2=(2^a.factorization 2*m)*n by ring,
      show 2^a.factorization 2*m=a from Nat.ordProj_mul_ordCompl_eq_self a 2]
    exact lift a pa (split_odd bp)
  have zb : z^(2^b.factorization 2)=-1 := by
    change ((2 : ZMod p)^(m*n))^_= _
    rw [←pow_mul,show (m*n)*2^b.factorization 2=(2^b.factorization 2*n)*m by ring,
      show 2^b.factorization 2*n=b from Nat.ordProj_mul_ordCompl_eq_self b 2]
    exact lift b pb (split_odd ap)
  have same := Nat.pow_right_injective (by decide : 2≤2) ((exact_order za).symm.trans (exact_order zb))
  omega

end BinaryDyadicPrimes
#print axioms BinaryDyadicPrimes.large_divisor
#print axioms BinaryDyadicPrimes.different_scales
