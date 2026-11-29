import Mathlib

/-! Uniform energy estimates for popular translations in additive abelian groups.
All energies are Mathlib's additive energy, counting ordered quadruples. -/
namespace PopularShiftEnergy
open Finset
open scoped Classical Combinatorics.Additive
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
noncomputable section

/-- The ordered pairs realizing a given difference. -/
def differences (A : Finset G) (v : G) : Finset (G × G) :=
  (A ×ˢ A).filter fun x => x.1-x.2 = v

/-- Compute mixed additive energy by pairing the two difference multiplicities. -/
theorem energy_differences (A B D : Finset G) (hD : ∀ a ∈ A, ∀ b ∈ A, a-b ∈ D) :
    E[A,B] = ∑ v ∈ D, (differences A v).card*(differences B v).card := by
  let T := ((A ×ˢ A) ×ˢ B ×ˢ B).filter fun p => p.1.1+p.2.1 = p.1.2+p.2.2
  let f (p : (G × G) × G × G) := p.1.1-p.1.2
  have hm : (T : Set ((G × G) × G × G)).MapsTo f D := by
    rintro ⟨⟨a,b⟩,c,d⟩ hp
    obtain ⟨hab,_⟩ := mem_product.mp (mem_filter.mp hp).1
    exact hD _ (mem_product.mp hab).1 _ (mem_product.mp hab).2
  change T.card = _
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro v _
  rw [←card_product]
  apply card_equiv ((Equiv.refl (G × G)).prodCongr (Equiv.prodComm G G))
  rintro ⟨⟨a,b⟩,c,d⟩
  simp only [T,f,differences,mem_filter,mem_product,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    Equiv.prodComm_apply,Prod.swap_prod_mk]
  constructor
  · rintro ⟨⟨⟨hab,hcd⟩,hadd⟩,hv⟩
    have he : (a-b)-(d-c) = 0 := calc
      _ = (a+c)-(b+d) := by abel
      _ = 0 := sub_eq_zero.mpr hadd
    exact ⟨⟨hab,hv⟩,⟨⟨hcd.2,hcd.1⟩,(sub_eq_zero.mp he).symm.trans hv⟩⟩
  · rintro ⟨⟨hab,hv⟩,⟨⟨hd,hc⟩,hdiff⟩⟩
    refine ⟨⟨⟨hab,hc,hd⟩,?_⟩,hv⟩
    apply sub_eq_zero.mp
    calc
      a+c-(b+d) = (a-b)-(d-c) := by abel
      _ = 0 := by rw [hv,hdiff,sub_self]

theorem mixed_energy_sq_le (A B : Finset G) : E[A,B] ^ 2 ≤ E[A]*E[B] := by
  let D := ((A ×ˢ A).image fun p => p.1-p.2) ∪ ((B ×ˢ B).image fun p => p.1-p.2)
  have hA x (hx : x ∈ A) y (hy : y ∈ A) : x-y ∈ D := mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  have hB x (hx : x ∈ B) y (hy : y ∈ B) : x-y ∈ D := mem_union_right _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  rw [energy_differences A B D hA,energy_differences A A D hA,energy_differences B B D hB]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq D
    (fun v => (differences A v).card) (fun v => (differences B v).card)

/-- Pure energy is invariant under any additive group isomorphism. -/
theorem energy_image (e : G ≃+ H) (A : Finset G) : E[A.image e] = E[A] := by
  symm
  apply card_equiv ((e.toEquiv.prodCongr e.toEquiv).prodCongr (e.toEquiv.prodCongr e.toEquiv))
  rintro ⟨⟨a,b⟩,c,d⟩
  have hm (x : G) : e x ∈ A.image e ↔ x ∈ A := by
    constructor
    · intro hx
      obtain ⟨z,hz,he⟩ := mem_image.mp hx
      exact e.injective he ▸ hz
    · exact mem_image_of_mem _
  simp only [mem_filter,mem_product]
  change (((a ∈ A ∧ b ∈ A) ∧ c ∈ A ∧ d ∈ A) ∧ a+c=b+d) ↔
    (((e a ∈ A.image e ∧ e b ∈ A.image e) ∧ e c ∈ A.image e ∧ e d ∈ A.image e) ∧ e a+e c=e b+e d)
  simp only [hm,←e.map_add,e.injective.eq_iff]

theorem energy_le_cube (A : Finset G) : E[A] ≤ A.card^3 := by
  let T := ((A ×ˢ A) ×ˢ A ×ˢ A).filter fun p => p.1.1+p.2.1 = p.1.2+p.2.2
  change T.card ≤ _
  calc
    _ ≤ (A ×ˢ A ×ˢ A).card := by
      apply card_le_card_of_injOn (fun p : (G × G) × G × G => (p.1.1,p.1.2,p.2.1))
      · rintro ⟨⟨a,b⟩,c,d⟩ hp
        obtain ⟨⟨ha,hb⟩,hc,hd⟩ := by simpa only [mem_product] using (mem_filter.mp hp).1
        exact mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩
      · rintro ⟨⟨a,b⟩,c,d⟩ hp ⟨⟨a',b'⟩,c',d'⟩ hp' he
        obtain rfl : a = a' := congrArg Prod.fst he
        obtain rfl : b = b' := congrArg (fun z => z.2.1) he
        obtain rfl : c = c' := congrArg (fun z => z.2.2) he
        obtain rfl : d = d' := add_left_cancel ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hp').2)
        rfl
    _ = _ := by simp [pow_succ,mul_assoc]

/-- A one-sided bound for arbitrary popular shifts: only the output size occurs
in the first Cauchy–Schwarz inequality. -/
theorem mass_bound (P Q C : Finset G) (m : ℝ) (hm : 0 ≤ m)
    (hpop : ∀ p ∈ P, m ≤ ((Q.filter (fun q => p+q ∈ C)).card : ℝ)) :
    (m*P.card)^4 ≤ (C.card : ℝ)^2 * E[P]*E[Q] := by
  let I := ((P ×ˢ Q).filter fun z => z.1+z.2 ∈ C).card
  have hsum : I = ∑ p ∈ P, (Q.filter fun q => p+q ∈ C).card := by
    simp only [I,card_filter,sum_product]
  have hcount : m*P.card ≤ (I : ℝ) := calc
    _ = ∑ _p ∈ P, m := by simp [mul_comm]
    _ ≤ ∑ p ∈ P, ((Q.filter (fun q => p+q ∈ C)).card : ℝ) := sum_le_sum hpop
    _ = _ := by exact_mod_cast hsum.symm
  have hpair : (I : ℝ)^2 ≤ C.card*(E[P,Q] : ℝ) :=
    by exact_mod_cast card_sq_le_card_mul_addEnergy P Q C
  have hmix : (E[P,Q] : ℝ)^2 ≤ (E[P] : ℝ)*E[Q] := by exact_mod_cast mixed_energy_sq_le P Q
  calc
    _ ≤ (I : ℝ)^4 := pow_le_pow_left₀ (mul_nonneg hm (Nat.cast_nonneg _)) hcount 4
    _ = ((I : ℝ)^2)^2 := by ring
    _ ≤ (C.card*(E[P,Q] : ℝ))^2 := pow_le_pow_left₀ (sq_nonneg _) hpair 2
    _ = (C.card : ℝ)^2*(E[P,Q] : ℝ)^2 := mul_pow .. 
    _ ≤ (C.card : ℝ)^2*((E[P] : ℝ)*E[Q]) := mul_le_mul_of_nonneg_left hmix (sq_nonneg _)
    _ = _ := by ring

private theorem neg_shift_count (Q C : Finset G) (p : G) :
    (Q.filter (fun q => p+q ∈ C)).card = (C.filter (fun c => -p+c ∈ Q)).card := by
  apply card_equiv (Equiv.addLeft p)
  intro q
  simp [and_comm]

/-- The fourth-moment bound. The sets are arbitrary finite subsets of an abelian
group, and the lower bound on overlap uses the common scale n. -/
theorem popular_energy (P Q C : Finset G) (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hQ : Q.card ≤ n) (hC : C.card ≤ n)
    (hpop : ∀ p ∈ P, δ*n ≤ ((Q.filter (fun q => p+q ∈ C)).card : ℝ)) :
    δ^4*(n : ℝ)^2*(P.card : ℝ)^4 ≤ (E[P] : ℝ)*min (E[Q] : ℝ) (E[C] : ℝ) := by
  by_cases hn : n = 0
  · simp only [hn,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let negE := AddEquiv.neg G
  have hneg : ∀ p ∈ P.image negE, δ*n ≤ ((C.filter (fun c => p+c ∈ Q)).card : ℝ) := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    simpa [negE,neg_shift_count Q C a] using hpop a ha
  have h₁ := mass_bound P Q C (δ*n) (by positivity) hpop
  have h₂ := mass_bound (P.image negE) C Q (δ*n) (by positivity) hneg
  rw [card_image_of_injective _ negE.injective,energy_image negE P] at h₂
  have norm (A Z : Finset G) (hA : A.card ≤ n)
      (hh : (δ*n*P.card)^4 ≤ (A.card : ℝ)^2*E[P]*E[Z]) :
      δ^4*(n:ℝ)^2*(P.card:ℝ)^4 ≤ (E[P]:ℝ)*E[Z] := by
    have hAn : (A.card : ℝ) ≤ n := by exact_mod_cast hA
    apply le_of_mul_le_mul_left (a := (n : ℝ)^2) _ (sq_pos_of_pos hnpos)
    calc
      _ = (δ*n*P.card)^4 := by ring
      _ ≤ _ := hh
      _ ≤ (n:ℝ)^2*((E[P]:ℝ)*E[Z]) := by rw [←mul_assoc]; gcongr
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg E[P])]
  exact le_min (norm C Q hC h₁) (norm Q C hQ h₂)

/-- The estimate also permits independent additive changes of variables in
the shifts and inputs, without changing either of their energies. -/
theorem popular_energy_equiv (P Q C : Finset G) (f g : G ≃+ G)
    (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hQ : Q.card ≤ n) (hC : C.card ≤ n)
    (hpop : ∀ p ∈ P, δ*n ≤ ((Q.filter (fun q => f p+g q ∈ C)).card : ℝ)) :
    δ^4*(n : ℝ)^2*(P.card : ℝ)^4 ≤ (E[P] : ℝ)*min (E[Q] : ℝ) (E[C] : ℝ) := by
  have hp (p) (hm : p ∈ P.image f) : δ*n ≤
      (((Q.image g).filter (fun q => p+q ∈ C)).card : ℝ) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    apply (hpop x hx).trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn g _ g.injective.injOn
    intro q hq
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have h := popular_energy (P.image f) (Q.image g) C n δ hδ
    (by simpa only [card_image_of_injective _ g.injective] using hQ) hC hp
  simpa only [card_image_of_injective _ f.injective,energy_image] using h

/-- Equation (2) for arbitrary nonzero real coefficients on shifts and roots. -/
theorem popular_energy_smul [Module ℝ G] (P Q C : Finset G) (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0)
    (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hQ : Q.card ≤ n) (hC : C.card ≤ n)
    (hpop : ∀ p ∈ P, δ*n ≤ ((Q.filter (fun q => α • p + β • q ∈ C)).card : ℝ)) :
    δ^4*(n : ℝ)^2*(P.card : ℝ)^4 ≤ (E[P] : ℝ)*min (E[Q] : ℝ) (E[C] : ℝ) :=
  popular_energy_equiv P Q C (LinearEquiv.smulOfNeZero ℝ G α hα).toAddEquiv
    (LinearEquiv.smulOfNeZero ℝ G β hβ).toAddEquiv n δ hδ hQ hC hpop

/-- Quadratic shift energy forces δ² times the number of shifts to be at most
sqrt(K n). Applies directly to the translation and scaled estimates above. -/
theorem low_shift_energy (P Q C : Finset G) (n : ℕ) (δ K : ℝ) (hn : 0 < n)
    (hK : 0 ≤ K) (hQ : Q.card ≤ n) (hEP : (E[P] : ℝ) ≤ K*(P.card : ℝ)^2)
    (h : δ^4*(n : ℝ)^2*(P.card : ℝ)^4 ≤ (E[P] : ℝ)*min (E[Q] : ℝ) (E[C] : ℝ)) :
    δ^2*(P.card : ℝ) ≤ Real.sqrt (K*n) := by
  by_cases hP : P.card = 0
  · simpa only [hP,Nat.cast_zero,mul_zero] using Real.sqrt_nonneg (K*n)
  have hp : (0 : ℝ) < P.card := by exact_mod_cast Nat.pos_of_ne_zero hP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (Q.card : ℝ) ≤ n := by exact_mod_cast hQ
  have hEq : (E[Q] : ℝ) ≤ (Q.card : ℝ)^3 := by exact_mod_cast energy_le_cube Q
  have hmin : min (E[Q] : ℝ) (E[C] : ℝ) ≤ (n:ℝ)^3 :=
    (min_le_left ..).trans (hEq.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 3))
  have hmajor := h.trans (mul_le_mul hEP hmin (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg hK (sq_nonneg _)))
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_left (a := (n : ℝ)^2*(P.card : ℝ)^2) _ (by positivity)
  nlinarith only [hmajor]

/-- If the roots or the outputs have energy at most K n², the number of
popular shifts is bounded independently of n. -/
theorem low_root_or_output_energy (P Q C : Finset G) (n : ℕ) (δ K : ℝ)
    (hn : 0 < n) (hK : 0 ≤ K)
    (hmin : min (E[Q] : ℝ) (E[C] : ℝ) ≤ K*(n : ℝ)^2)
    (h : δ^4*(n : ℝ)^2*(P.card : ℝ)^4 ≤ (E[P] : ℝ)*min (E[Q] : ℝ) (E[C] : ℝ)) :
    δ^4*(P.card : ℝ) ≤ K := by
  by_cases hP : P.card = 0
  · simpa [hP] using hK
  have hp : (0 : ℝ) < P.card := by exact_mod_cast Nat.pos_of_ne_zero hP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hEp : (E[P] : ℝ) ≤ (P.card : ℝ)^3 := by exact_mod_cast energy_le_cube P
  have hmajor := h.trans (mul_le_mul hEp hmin (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (pow_nonneg (Nat.cast_nonneg _) 3))
  apply le_of_mul_le_mul_left (a := (n : ℝ)^2*(P.card : ℝ)^3) _ (by positivity)
  nlinarith only [hmajor]

/-- info: 'PopularShiftEnergy.popular_energy_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms popular_energy_smul

/-- info: 'PopularShiftEnergy.low_shift_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms low_shift_energy

/-- info: 'PopularShiftEnergy.low_root_or_output_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms low_root_or_output_energy

end
end PopularShiftEnergy
