import Mathlib

/-!
# Torsion units in the Coates–Wiles division tower

The normalized binomial polynomial and its two expansion identities below are
from @ysanatomic, upstream PR #8652 (commit 2c51b93c40315f0d44015065a3363a1ce9b3503f).
The local hypotheses are supplied by #8650 H1 and the tower degrees by
#37070 H2/H4, also by @ysanatomic. The norm question appears in @strantalis
#30019, refining @ysanatomic #8497. The root exclusion and the ensuing
global norm argument below are separate deductions.
-/

namespace BSDOddTowerRootsOfUnity
open IsLocalRing Polynomial IntermediateField
open scoped Classical

section Local
variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

private def coef (p:ℕ) (t u:R) (k:ℕ) : R := u*(p.choose k / p : ℕ)*t^(k-1)

private noncomputable def liftPoly (p:ℕ) (t u c:R) : R[X] :=
  X^p + ((∑ k ∈ Finset.range p, C (coef p t u k)*X^k)-C c)

private lemma lift_evaluation (t u c y:R) (hu : u*t^(p-1)=(p:R)) :
    t^p*(liftPoly p t u c).eval y=(1+t*y)^p-(1+t^p*c) := by
  classical
  have hp : p.Prime := Fact.out
  have term (k:ℕ) (hk:k∈Finset.range p) :
      (t*y)^k * (p.choose k:R) = t^p*(coef p t u k*y^k) + if k=0 then 1 else 0 := by
    by_cases h0 : k=0
    · subst k; simp [coef,Nat.div_eq_of_lt hp.one_lt]
    · have hpk := Nat.mul_div_cancel' (hp.dvd_choose_self h0 (Finset.mem_range.mp hk))
      have hc : (p:R)*(p.choose k/p:ℕ)=(p.choose k:R) := by simpa only [Nat.cast_mul] using congrArg ((↑):ℕ→R) hpk
      have he : t^p*t^(k-1)=t^(p-1)*t^k := by
        rw [←pow_add,←pow_add,show p+(k-1)=p-1+k by have := hp.pos; omega]
      simp only [if_neg h0,add_zero,coef,mul_pow]
      linear_combination -t^k*y^k*hc - (p.choose k/p:ℕ)*t^k*y^k*hu - u*(p.choose k/p:ℕ)*y^k*he
  have hh := Finset.sum_congr rfl term
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  simp only [Finset.sum_ite_eq',Finset.mem_range.mpr hp.pos,if_true] at hh
  rw [add_comm 1,add_pow,Finset.sum_range_succ]
  simp only [one_pow,mul_one,zero_le,pow_zero,Nat.choose_self,Nat.cast_one,one_mul] 
  simp only [liftPoly,eval_add,eval_sub,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [hh,mul_pow]; ring

private lemma lift_reduction (ρ:R→+* ZMod p) (t u c:R) (ht : ρ t=0) :
    (liftPoly p t u c).map ρ = X^p + (C (ρ u)*X-C (ρ c)) := by
  classical
  have hp:p.Prime := Fact.out
  simp only [liftPoly,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C]
  congr 2
  rw [Finset.sum_eq_single 1]
  · simp [coef,Nat.div_self hp.pos]
  · intro k hk h1
    by_cases h0:k=0
    · subst k; simp [coef,Nat.div_eq_of_lt hp.one_lt]
    · have : k-1≠0 := by omega
      simp [coef,ht,zero_pow this]
  · simp [Finset.mem_range.mpr hp.one_lt]

/-- If the first ramification unit has residue different from minus one,
the local integer ring contains no nontrivial pth root of unity. -/
theorem local_root_eq_one [IsDomain R] [IsLocalRing R] [CharZero R]
    (e : ResidueField R ≃+* ZMod p) (t : R) (u : Rˣ)
    (ht : maximalIdeal R = Ideal.span {t}) (hu : (u : R) * t ^ (p - 1) = p)
    (hn : residue R (u : R) ≠ -1) {x : R} (hx : x ^ p = 1) : x = 1 := by
  have hp : p.Prime := Fact.out
  let ρ := e.toRingHom.comp (residue R)
  have ht0 : t ≠ 0 := by
    rintro rfl
    have : p - 1 ≠ 0 := by have := hp.one_lt; omega
    have h : (0 : R) = p := by simpa [zero_pow this] using hu
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) h.symm
  have hρt : ρ t = 0 := by
    change e (residue R t) = 0
    rw [(residue_eq_zero_iff t).mpr (ht ▸ Ideal.mem_span_singleton_self t), map_zero]
  have hρu : ρ (u : R) ≠ -1 := by
    intro h
    apply hn
    apply e.injective
    simpa [ρ] using h
  have hxρ : ρ x = 1 := by
    rw [← ZMod.pow_card (ρ x), ← map_pow, hx, map_one]
  have hxmem : x - 1 ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    apply e.injective
    simpa [ρ] using (show ρ (x - 1) = ρ 0 by simp [hxρ])
  rw [ht, Ideal.mem_span_singleton] at hxmem
  obtain ⟨y, hy⟩ := hxmem
  have hx' : 1 + t*y = x := by linear_combination -hy
  by_contra hx1
  have hy0 : y ≠ 0 := by rintro rfl; simp_all
  let f := liftPoly p t (u : R) 0
  have hf (z : R) : t^p * f.eval z = (1+t*z)^p-1 := by
    simpa [f] using lift_evaluation (p := p) t (u : R) 0 z hu
  have hpower := pow_ne_zero p ht0
  have hzero : f.eval 0 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hpower
    simpa using hf 0
  have hyf : f.eval y = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hpower
    simpa [hx', hx] using hf y
  obtain ⟨g, hfg⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero f).trans hzero)
  have hyg : g.eval y = 0 := by
    rw [hfg, eval_mul, eval_X] at hyf
    exact (mul_eq_zero.mp hyf).resolve_left hy0
  have hg : g.map ρ = X^(p-1) + C (ρ (u : R)) := by
    apply mul_left_cancel₀ (X_ne_zero : (X : (ZMod p)[X]) ≠ 0)
    rw [← Polynomial.map_X (f := ρ), ← Polynomial.map_mul, ← hfg]
    have hred := lift_reduction ρ t (u : R) 0 hρt
    have hpp : p = (p-1)+1 := by have := hp.pos; omega
    simp only [map_zero, C_0, sub_zero] at hred
    rw [show f.map ρ = _ from hred]
    simp only [Polynomial.map_X, mul_add, ← pow_succ', ← hpp, mul_comm X (C _)]
  have hval := congrArg ρ hyg
  rw [← eval₂_at_apply, eval₂_eq_eval_map, hg] at hval
  simp only [eval_add, eval_pow, eval_X, eval_C, map_zero] at hval
  by_cases h : ρ y = 0
  · have hpow : p - 1 ≠ 0 := by have := hp.one_lt; omega
    exact (u.isUnit.map ρ).ne_zero (by simpa [h, zero_pow hpow] using hval)
  · rw [ZMod.pow_card_sub_one_eq_one h] at hval
    exact hρu (by linear_combination hval)

end Local

/-- A p-power degree extension cannot add a first pth root of unity. -/
theorem root_descends (K D : Type*) [Field K] [Field D] [Algebra K D]
    [FiniteDimensional K D] {p r : ℕ} (hp : p.Prime) (hd : Module.finrank K D ∣ p^r)
    {x : D} (hx : x^p = 1) : ∃ y : K, algebraMap K D y = x := by
  classical
  by_cases h1 : x = 1
  · exact ⟨1, (map_one _).trans h1.symm⟩
  have hpr : IsPrimitiveRoot x p :=
    isPrimitiveRoot_of_mem_nthRootsFinset hp ((mem_nthRootsFinset hp.pos 1).mpr hx) h1
  have hint := Algebra.IsIntegral.isIntegral (R := K) x
  have hc : (aeval x) (cyclotomic p K) = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def] using hpr.isRoot_cyclotomic hp.pos
  have hdvd := (minpoly.degree_dvd hint).trans hd
  have hle := natDegree_le_of_dvd (minpoly.dvd K x hc) (cyclotomic_ne_zero p K)
  rw [natDegree_cyclotomic, Nat.totient_prime hp] at hle
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hs0 : s = 0 := by
    by_contra h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    have hpd : p ∣ (minpoly K x).natDegree := hs ▸ dvd_pow_self p (Nat.succ_ne_zero _)
    have hle' := Nat.le_of_dvd (minpoly.natDegree_pos hint) hpd
    have := hp.pos
    omega
  apply mem_bot.mp
  apply finrank_adjoin_simple_eq_one_iff.mp
  simpa [adjoin.finrank hint, hs, hs0]

/-- The integer-ring computation excludes roots in the field itself and
in every subfield. -/
theorem embedded_root_eq_one {K L : Type} [Field K] [Field L] [CharZero L]
    {p : ℕ} [Fact p.Prime] (ι : K →+* L) (O : ValuationSubring L)
    (e : ResidueField O ≃+* ZMod p) (t : O) (u : Oˣ)
    (ht : maximalIdeal O = Ideal.span {t}) (hu : (u : O) * t ^ (p - 1) = p)
    (hn : residue O (u : O) ≠ -1) {x : K} (hx : x ^ p = 1) : x = 1 := by
  have eliminate (z : L) (hz : z ∈ O) (hpow : z^p = 1) : z = 1 := by
    let a : O := ⟨z, hz⟩
    have ha : a^p = 1 := Subtype.ext hpow
    exact congrArg Subtype.val (local_root_eq_one e t u ht hu hn ha)
  have hy : (ι x)^p = 1 := by rw [←map_pow, hx, map_one]
  apply ι.injective
  rw [map_one]
  rcases O.mem_or_inv_mem (ι x) with h | h
  · exact eliminate _ h hy
  · simpa using eliminate _ h (by rw [inv_pow, hy, inv_one])

/-- The degrees in the CM division tower make every extension over the
first level a pure p-power extension. -/
theorem degree_over_first (K T D : Type*) [Field K] [Field T] [Field D]
    [Algebra K T] [Algebra T D] [Algebra K D] [IsScalarTower K T D]
    {p r : ℕ} (hp : p.Prime) (hT : Module.finrank K T = p.totient)
    (hD : Module.finrank K D = (p^(r+1)).totient) :
    Module.finrank T D = p^r := by
  have h := Module.finrank_mul_finrank K T D
  rw [hT, hD, Nat.totient_prime hp, Nat.totient_prime_pow_succ hp, mul_comm (p^r)] at h
  exact Nat.eq_of_mul_eq_mul_left (by have := hp.one_lt; omega) h

/-- Cauchy's theorem turns exclusion of pth roots in a number field into
coprimality with its full torsion-unit order. -/
theorem coprime_torsionOrder (D : Type*) [Field D] [NumberField D] {p : ℕ}
    (hp : p.Prime) (hD : ∀ x : D, x^p = 1 → x = 1) :
    p.Coprime (NumberField.Units.torsionOrder D) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  letI := Fintype.ofFinite (NumberField.Units.torsion D)
  change p ∣ Nat.card (NumberField.Units.torsion D) at hd
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card p hd
  have hap : a^p = 1 := by rw [← ha, pow_orderOf_eq_one]
  have hcast : (((a.val.val : NumberField.RingOfIntegers D) : D))^p = 1 := by
    exact congrArg (fun z : NumberField.Units.torsion D => (z.val.val.val : D)) hap
  have ha1 : a = 1 := by
    apply Subtype.ext
    apply Units.ext
    apply Subtype.ext
    exact hD _ hcast
  rw [ha1, orderOf_one] at ha
  exact hp.ne_one ha.symm

/-- Under the tower's actual ramification and degree hypotheses, every
torsion unit is the norm of a scalar from the ground field. -/
theorem torsion_norm_in_tower (K T D N L : Type) [Field K] [Field T] [Field D]
    [NumberField D] [Field N] [Field L] [CharZero L]
    [Algebra K T] [Algebra T D] [Algebra K D] [IsScalarTower K T D]
    [Algebra D N] [FiniteDimensional T D] [FiniteDimensional D N]
    {p r m : ℕ} [Fact p.Prime] (ι : T →+* L) (O : ValuationSubring L)
    (e : ResidueField O ≃+* ZMod p) (t : O) (u : Oˣ)
    (ht : maximalIdeal O = Ideal.span {t}) (hu : (u : O) * t ^ (p - 1) = p)
    (hn : residue O (u : O) ≠ -1)
    (hT : Module.finrank K T = p.totient) (hD : Module.finrank K D = (p^(r+1)).totient)
    (hN : Module.finrank D N ∣ p^m) :
    (Module.finrank D N).Coprime (NumberField.Units.torsionOrder D) ∧
    ∀ x : NumberField.Units.torsion D, ∃ y : Nˣ, Algebra.norm D (y : N) = (x.val.val.val : D) := by
  have hp : p.Prime := Fact.out
  have hTD := degree_over_first K T D hp hT hD
  have hc := coprime_torsionOrder D hp fun a ha => by
    obtain ⟨b, rfl⟩ := root_descends T D hp (dvd_of_eq hTD) ha
    have hb : b^p = 1 := (algebraMap T D).injective (by simpa only [map_pow, map_one] using ha)
    rw [embedded_root_eq_one ι O e t u ht hu hn hb, map_one]
  have hcop := Nat.Coprime.of_dvd_left hN (hc.pow_left m)
  refine ⟨hcop, fun x => ?_⟩
  have hx : (Module.finrank D N).Coprime (orderOf x) :=
    Nat.Coprime.of_dvd_right (orderOf_dvd_natCard x) hcop
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hx
  let v := Units.map ((algebraMap D N).comp (algebraMap (NumberField.RingOfIntegers D) D)).toMonoidHom x.val
  refine ⟨v^k, ?_⟩
  change Algebra.norm D ((algebraMap D N (x.val.val.val : D))^k) = _
  rw [← map_pow, Algebra.norm_algebraMap, ← pow_mul, Nat.mul_comm, pow_mul]
  exact congrArg (fun z : NumberField.Units.torsion D => z.val.val.val) hk

end BSDOddTowerRootsOfUnity

