import NormalizedCRT

/-! An entire progression of normalized polynomial values in a chosen unit
class, coprime to a prescribed excluded integer. Positive leading coefficient
gives arbitrarily large positive quotients and arbitrarily large parameters. -/
namespace Erdos396.NormalizedCRT
open Polynomial Finset Filter Topology

private theorem coprime_of_congr_one {x m : ℤ} (h : x ≡ 1 [ZMOD m]) :
    IsCoprime x m := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨1,k,by nlinarith only [hk]⟩

/-- In fact the normalized factor is a unit modulo both M and E along a
whole progression. Its exact divisibility by M is expressed by F(T) = M b. -/
theorem quotient_progression (F : ℤ[X]) (hzero : F.eval 0=1) {M E : ℕ}
    (hsq : Squarefree M) (hME : M.Coprime E)
    (hroot : ∀ p ∈ M.primeFactors, ∃ a : ℤ, (p:ℤ)∣F.eval a ∧ ¬(p:ℤ)∣F.derivative.eval a)
    (u : ℤ) (hu : IsCoprime u (M:ℤ)) :
    ∃ r : ℕ, ∀ j : ℕ, let T := r+M^2*E*j
      E∣T ∧ ∃ b : ℤ, F.eval (T:ℤ)=(M:ℤ)*b ∧ b ≡ u [ZMOD (M:ℤ)] ∧
        IsCoprime b (M:ℤ) ∧ IsCoprime b (E:ℤ) := by
  obtain ⟨a,ha⟩ := normalized_class F hsq hroot u
  let crt := Nat.chineseRemainder (hME.pow_left 2) a 0
  refine ⟨crt.val,?_⟩
  intro j
  let T := crt.val+M^2*E*j
  have hM : T ≡ a [MOD M^2] := by
    dsimp [T]
    rw [mul_assoc,Nat.add_modulus_mul_modEq_iff]
    exact crt.property.1
  have hE : T ≡ 0 [MOD E] := by
    dsimp [T]
    rw [show M^2*E*j=E*(M^2*j) by ring,Nat.add_modulus_mul_modEq_iff]
    exact crt.property.2
  refine ⟨Nat.modEq_zero_iff_dvd.mp hE,?_⟩
  have hE' : (T:ℤ) ≡ 0 [ZMOD (E:ℤ)] := by exact_mod_cast Int.natCast_modEq_iff.mpr hE
  have hcop := coprime_of_congr_one (hzero ▸ eval_modEq F hE')
  have hM' : (T:ℤ) ≡ (a:ℤ) [ZMOD (M:ℤ)^2] := by
    exact_mod_cast Int.natCast_modEq_iff.mpr hM
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ((eval_modEq F hM').trans ha)
  let b := u-M*k
  have hF : F.eval (T:ℤ) = (M:ℤ)*b := by dsimp [b]; nlinarith only [hk]
  refine ⟨b,hF,Int.modEq_iff_dvd.mpr ⟨k,by dsimp [b]; ring⟩,?_,?_⟩
  · obtain ⟨x,y,hxy⟩ := hu
    exact ⟨x,y+x*k,by dsimp [b]; nlinarith only [hxy]⟩
  · exact hcop.of_isCoprime_of_dvd_left ⟨M,by rw [hF,mul_comm]⟩

/-- Every prime of M occurs to exactly the first power in the polynomial
value. This also applies to signed polynomial values. -/
theorem exact_order {M : ℕ} {v b : ℤ} (hsq : Squarefree M) (hv : v=(M:ℤ)*b)
    (hb : IsCoprime b (M:ℤ)) (hb0 : b≠0) {p : ℕ} (hp : p∈M.primeFactors) :
    v.natAbs.factorization p=1 := by
  obtain ⟨hprime,hdiv,hM⟩ := Nat.mem_primeFactors.mp hp
  have hco : b.natAbs.Coprime M := by simpa [Int.isCoprime_iff_nat_coprime] using hb
  have hnot : ¬p∣b.natAbs := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd hprime.one_lt h hdiv) hco
  have hsq' := hsq.natFactorization_le_one p
  have hpos := hprime.factorization_pos_of_dvd hM hdiv
  rw [hv,Int.natAbs_mul,Int.natAbs_natCast,Nat.factorization_mul hM (Int.natAbs_ne_zero.mpr hb0),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnot]
  omega

private theorem polynomial_growth (F : ℤ[X]) (hdeg : 0 < F.degree) (hlc : 0 < F.leadingCoeff)
    (N : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (N:ℤ) < F.eval (n:ℤ) := by
  let g := Int.castRingHom ℝ
  have hg : Function.Injective g := Int.cast_injective
  have hdeg' : 0 < (F.map g).degree := by rwa [degree_map_eq_of_injective hg]
  have hlc' : 0 ≤ (F.map g).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hg]; change 0 ≤ (F.leadingCoeff:ℝ); exact_mod_cast hlc.le
  have hnat : Tendsto (fun n : ℕ => g (n:ℤ)) atTop atTop := by
    simpa [g] using (tendsto_natCast_atTop_atTop (R := ℝ))
  have hgrowth := ((F.map g).tendsto_atTop_of_leadingCoeff_nonneg hdeg' hlc').comp hnat
  have h := hgrowth.eventually (eventually_gt_atTop (N:ℝ))
  rw [eventually_atTop] at h
  obtain ⟨n₀,h⟩ := h
  refine ⟨n₀,fun n hn => ?_⟩
  have h' := h n hn
  change (N:ℝ) < (F.map g).eval (g (n:ℤ)) at h'
  rw [eval_map_apply] at h'
  change (N:ℝ) < ((F.eval (n:ℤ) : ℤ) : ℝ) at h'
  exact_mod_cast h'

/-- Both the parameter and the positive normalized quotient can exceed
independently prescribed bounds. E can encode the excluded primes by a product. -/
theorem positive_quotient (F : ℤ[X]) (hzero : F.eval 0=1) (hlc : 0 < F.leadingCoeff)
    {M E : ℕ} (hM : 1<M) (hsq : Squarefree M) (hME : M.Coprime E)
    (hroot : ∀ p ∈ M.primeFactors, ∃ a : ℤ, (p:ℤ)∣F.eval a ∧ ¬(p:ℤ)∣F.derivative.eval a)
    (u : ℤ) (hu : IsCoprime u (M:ℤ)) (A B : ℕ) :
    ∃ T b : ℕ, A<T ∧ B<b ∧ E∣T ∧ F.eval (T:ℤ)=(M:ℤ)*b ∧
      (b:ℤ) ≡ u [ZMOD (M:ℤ)] ∧ b.Coprime M ∧ b.Coprime E ∧
      ∀ p ∈ M.primeFactors, (F.eval (T:ℤ)).natAbs.factorization p=1 := by
  have hdeg : 0 < F.degree := by
    by_contra! hc
    have hconst := Polynomial.eq_C_of_degree_le_zero hc
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : M≠1)
    obtain ⟨a,_,hder⟩ := hroot p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
    rw [hconst,derivative_C,eval_zero] at hder
    exact hder (dvd_zero _)
  obtain ⟨r,hr⟩ := quotient_progression F hzero hsq hME hroot u hu
  obtain ⟨N,hgrow⟩ := polynomial_growth F hdeg hlc (M*B)
  have hE : 0 < E := by
    by_contra! h
    have h0 : E=0 := by omega
    simp [h0] at hME
    omega
  let j := max (A+1) N
  let T := r+M^2*E*j
  have hj : j≤T := by
    have hw : 1≤M^2*E := Nat.mul_pos (pow_pos (by omega) _) hE
    have h := Nat.mul_le_mul_right j hw
    dsimp [T]; omega
  obtain ⟨hd,b,hval,hbu,hbM,hbE⟩ := hr j
  have hf := hgrow T ((le_max_right _ _).trans hj)
  have hbe : (B:ℤ)<b := by
    rw [show F.eval (T:ℤ)=(M:ℤ)*b from hval] at hf
    push_cast at hf
    exact (mul_lt_mul_iff_right₀ (by exact_mod_cast (show 0<M by omega) : (0:ℤ)<M)).mp hf
  have hb0 : 0 ≤ b := by omega
  refine ⟨T,b.toNat,by have := (le_max_left (A+1) N).trans hj; omega,by omega,hd,?_,?_,?_,?_,?_⟩
  · rw [Int.toNat_of_nonneg hb0]; exact hval
  · simpa [Int.toNat_of_nonneg hb0] using hbu
  · apply Nat.isCoprime_iff_coprime.mp; simpa [Int.toNat_of_nonneg hb0] using hbM
  · apply Nat.isCoprime_iff_coprime.mp; simpa [Int.toNat_of_nonneg hb0] using hbE
  · exact fun _ hp => exact_order hsq hval hbM (by omega) hp

#print axioms quotient_progression
#print axioms exact_order
#print axioms positive_quotient
end Erdos396.NormalizedCRT
