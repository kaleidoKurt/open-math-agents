import ConicPacking
import Mathlib

/-! Elementary interpolation and packing for real affine conics, in the chart (1,x,y). -/
namespace RealConics
open Finset Module
open scoped Classical
noncomputable section
abbrev Point := ℝ × ℝ
abbrev Line := Fin 3 → ℝ
abbrev Quad := Fin 6 → ℝ

def lin (l : Line) (p : Point) := l 0 + l 1*p.1 + l 2*p.2

def val (a : Quad) (p : Point) := a 0 + a 1*p.1 + a 2*p.2 +
    a 3*p.1^2 + a 4*p.1*p.2 + a 5*p.2^2

def through (p q : Point) : Line :=
  ![p.1*q.2-p.2*q.1, p.2-q.2, q.1-p.1]

@[simp] theorem through_left (p q : Point) : lin (through p q) p = 0 := by
  simp [lin,through]; ring
@[simp] theorem through_right (p q : Point) : lin (through p q) q = 0 := by
  simp [lin,through]; ring

theorem through_ne_zero {p q : Point} (h : p ≠ q) : through p q ≠ 0 := by
  intro e
  have h₁ := congrFun e 1
  have h₂ := congrFun e 2
  simp [through] at h₁ h₂
  exact h (Prod.ext (by linarith only [h₂]) (by linarith only [h₁]))

def mulLine (l : Line) : Line →ₗ[ℝ] Quad where
  toFun b := ![l 0*b 0, l 0*b 1+l 1*b 0, l 0*b 2+l 2*b 0,
               l 1*b 1, l 1*b 2+l 2*b 1, l 2*b 2]
  map_add' a b := by ext i; fin_cases i <;> simp <;> ring
  map_smul' k a := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem mulLine_val (l b : Line) (p : Point) :
    val (mulLine l b) p = lin l p * lin b p := by
  simp [val,mulLine,lin]; ring

theorem mulLine_injective {l : Line} (hl : l ≠ 0) : Function.Injective (mulLine l) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro b hb
  have h0 := congrFun hb 0
  have h1 := congrFun hb 1
  have h2 := congrFun hb 2
  have h3 := congrFun hb 3
  have h4 := congrFun hb 4
  have h5 := congrFun hb 5
  simp [mulLine] at h0 h1 h2 h3 h4 h5
  by_cases e0 : l 0 = 0
  · by_cases e1 : l 1 = 0
    · have e2 : l 2 ≠ 0 := fun e => hl (by ext i; fin_cases i <;> assumption)
      simp_all
      ext i; fin_cases i <;> assumption
    · simp_all
      ext i; fin_cases i <;> assumption
  · simp_all
    ext i; fin_cases i <;> assumption

def evalMap {k : ℕ} (p : Fin k → Point) : Quad →ₗ[ℝ] (Fin k → ℝ) where
  toFun a i := val a (p i)
  map_add' a b := by ext i; simp [val]; ring
  map_smul' t a := by ext i; simp [val]; ring

private theorem eval_surjective {k : ℕ} (p : Fin k → Point)
    (h : ∀ i, ∃ a, val a (p i) ≠ 0 ∧ ∀ j, j ≠ i → val a (p j) = 0) :
    Function.Surjective (evalMap p) := by
  choose a ha hz using h
  intro b
  use ∑ i, (b i / val (a i) (p i)) • a i
  rw [map_sum]
  ext j
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single j]
  · change b j / val (a j) (p j) * val (a j) (p j) = b j
    exact div_mul_cancel₀ _ (ha j)
  · intro i _ hij
    change b i / val (a i) (p i) * val (a i) (p j) = 0
    rw [hz i j (Ne.symm hij),mul_zero]
  · simp

private theorem centered {k : ℕ} (p : Fin k → Point) (j i : Fin k)
    (h : ∀ q : Fin k → Point, (∃ e : Equiv.Perm (Fin k), q = p ∘ e) →
      ∃ a, val a (q j) ≠ 0 ∧ ∀ b, b ≠ j → val a (q b) = 0) :
    ∃ a, val a (p i) ≠ 0 ∧ ∀ b, b ≠ i → val a (p b) = 0 := by
  let e := Equiv.swap i j
  obtain ⟨a, ha, hz⟩ := h (p ∘ e) ⟨e,rfl⟩
  refine ⟨a,by simpa [e] using ha, ?_⟩
  intro b hb
  have he : e b ≠ j := by
    intro h'
    exact hb (e.injective (h'.trans (Equiv.swap_apply_left i j).symm))
  simpa [e] using hz (e b) he

def GeneralPosition {k : ℕ} (p : Fin k → Point) : Prop :=
  ∀ i j b, i ≠ j → i ≠ b → j ≠ b → lin (through (p i) (p j)) (p b) ≠ 0

/-- Five general-position points give five independent real quadratic evaluations. -/
theorem five_surjective (p : Fin 5 → Point) (hp : GeneralPosition p) :
    Function.Surjective (evalMap p) := by
  apply eval_surjective
  intro i
  apply centered p 4 i
  rintro _ ⟨e,rfl⟩
  let q := p ∘ e
  have hg (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      lin (through (q a) (q b)) (q c) ≠ 0 :=
    hp _ _ _ (e.injective.ne hab) (e.injective.ne hac) (e.injective.ne hbc)
  refine ⟨mulLine (through (q 0) (q 1)) (through (q 2) (q 3)), ?_, ?_⟩
  · exact (mulLine_val ..).trans_ne (mul_ne_zero
      (hg 0 1 4 (by decide) (by decide) (by decide))
      (hg 2 3 4 (by decide) (by decide) (by decide)))
  · intro j hj
    change val _ (q j) = 0
    fin_cases j <;> simp_all

private theorem kernel_dimension {k : ℕ} (p : Fin k → Point) (h : Function.Surjective (evalMap p)) :
    k + finrank ℝ (LinearMap.ker (evalMap p)) = 6 := by
  have hr := (evalMap p).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr h,finrank_top,finrank_fin_fun,finrank_fin_fun] at hr

/-- Any real affine quadratic vanishing at the five points is a scalar multiple
of any prescribed nonzero quadratic through them. -/
theorem five_determine (p : Fin 5 → Point) (hp : GeneralPosition p)
    (a b : Quad) (ha : a ≠ 0) (ha₀ : ∀ i, val a (p i)=0) (hb₀ : ∀ i, val b (p i)=0) :
    ∃ t : ℝ, t • a = b := by
  let S := LinearMap.ker (evalMap p)
  have hdim : finrank ℝ S = 1 := by
    have := kernel_dimension p (five_surjective p hp)
    dsimp [S]; omega
  have hA : a ∈ S := funext ha₀
  have hB : b ∈ S := funext hb₀
  obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hdim
    (x := (⟨a,hA⟩ : S)) (fun e => ha (congrArg Subtype.val e)) (⟨b,hB⟩ : S)
  exact ⟨t,congrArg Subtype.val ht⟩

private theorem separate_two {p q : Point} (hpq : p ≠ q) :
    ∃ l : Line, lin l p ≠ 0 ∧ lin l q = 0 := by
  by_cases h : p.1 = q.1
  · have hy : p.2 ≠ q.2 := fun e => hpq (Prod.ext h e)
    exact ⟨![-q.2,0,1],by simpa [lin,sub_eq_add_neg,add_comm] using sub_ne_zero.mpr hy,
      by simp [lin]⟩
  · exact ⟨![-q.1,1,0],by simpa [lin,sub_eq_add_neg,add_comm] using sub_ne_zero.mpr h,
      by simp [lin]⟩

/-- Three distinct points impose three conditions even when they are collinear. -/
theorem three_surjective (p : Fin 3 → Point) (hinj : Function.Injective p) :
    Function.Surjective (evalMap p) := by
  apply eval_surjective
  intro i
  apply centered p 2 i
  rintro _ ⟨e,rfl⟩
  let q := p ∘ e
  have hq : Function.Injective q := hinj.comp e.injective
  obtain ⟨l,hl,hl'⟩ := separate_two (hq.ne (show (2:Fin 3) ≠ 0 by decide))
  obtain ⟨b,hb,hb'⟩ := separate_two (hq.ne (show (2:Fin 3) ≠ 1 by decide))
  refine ⟨mulLine l b,(mulLine_val ..).trans_ne (mul_ne_zero hl hb),?_⟩
  intro j hj
  change val _ (q j) = 0
  fin_cases j <;> simp_all

/-- A quadratic vanishing at three distinct points of a line is divisible by
its defining affine linear form. -/
theorem factor_of_three (p : Fin 3 → Point) (hinj : Function.Injective p)
    (l : Line) (hl : l ≠ 0) (hl₀ : ∀ i, lin l (p i)=0)
    (a : Quad) (ha₀ : ∀ i, val a (p i)=0) : ∃ b : Line, mulLine l b = a := by
  let S := LinearMap.ker (evalMap p)
  have hdim : finrank ℝ S = 3 := by
    have := kernel_dimension p (three_surjective p hinj)
    dsimp [S]; omega
  have hR : LinearMap.range (mulLine l) ≤ S := by
    rintro _ ⟨b,rfl⟩
    exact funext (fun i => by change val _ (p i)=0; simp [hl₀])
  have hdimR : finrank ℝ (LinearMap.range (mulLine l)) = 3 := by
    rw [LinearMap.finrank_range_of_inj (mulLine_injective hl), finrank_fin_fun]
  have heq := Submodule.eq_of_le_of_finrank_le hR (hdim.trans hdimR.symm).le
  have hA : a ∈ S := funext ha₀
  rwa [←heq] at hA

def trace (T : Finset Point) (a : Quad) := T.filter (fun p => val a p = 0)
def lineTrace (T : Finset Point) (l : Line) := T.filter (fun p => lin l p = 0)
def CapFour (T : Finset Point) : Prop := ∀ l : Line, l ≠ 0 → (lineTrace T l).card ≤ 4

private theorem product_card (T : Finset Point) (hcap : CapFour T) {l b : Line}
    (hl : l ≠ 0) (hb : b ≠ 0) : (trace T (mulLine l b)).card ≤ 8 := by
  have hsub : trace T (mulLine l b) ⊆ lineTrace T l ∪ lineTrace T b := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    rw [mulLine_val,mul_eq_zero] at h
    rcases h with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add (hcap l hl) (hcap b hb)))

/-- A nine-rich nonzero conic in a cap-four set has no three collinear marked zeros. -/
theorem no_three_on_line (T : Finset Point) (hcap : CapFour T) (a : Quad)
    (ha : a ≠ 0) (hr : 8 < (trace T a).card) (p : Fin 3 → Point)
    (hinj : Function.Injective p) (hp : ∀ i, val a (p i)=0)
    (l : Line) (hl : l ≠ 0) : ¬ ∀ i, lin l (p i)=0 := by
  intro h
  obtain ⟨b,hb⟩ := factor_of_three p hinj l hl h a hp
  have hbn : b ≠ 0 := by rintro rfl; exact ha (by simpa using hb.symm)
  rw [←hb] at hr
  exact (Nat.not_lt_of_ge (product_card T hcap hl hbn)) hr

theorem triple_injective {α : Type*} (x y z : α)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (![x,y,z] : Fin 3 → α) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-- Two nonproportional affine quadratics, one of them nonzero and nine-rich on
the cap-four configuration, share at most four marks. -/
theorem intersection_four (T : Finset Point) (hcap : CapFour T) (a b : Quad)
    (ha : a ≠ 0) (hr : 8 < (trace T a).card) (hab : ¬∃ k : ℝ, k • a = b) :
    (trace T a ∩ trace T b).card ≤ 4 := by
  by_contra! hlarge
  let V := trace T a ∩ trace T b
  have hV : 5 ≤ Fintype.card V := by rw [Fintype.card_coe]; exact hlarge
  let e : Fin 5 ↪ V := (Fin.castLEEmb hV).trans (Fintype.equivFin V).symm.toEmbedding
  let p (i : Fin 5) : Point := (e i).val
  have hi : Function.Injective p := Subtype.val_injective.comp e.injective
  have hm (i : Fin 5) := mem_inter.mp (e i).property
  have hA (i : Fin 5) : val a (p i)=0 := (mem_filter.mp (hm i).1).2
  have hB (i : Fin 5) : val b (p i)=0 := (mem_filter.mp (hm i).2).2
  apply hab (five_determine p ?_ a b ha hA hB)
  intro i j k hij hik hjk h
  let q : Fin 3 → Point := ![p i,p j,p k]
  have hq : Function.Injective q := triple_injective _ _ _ (hi.ne hij) (hi.ne hik) (hi.ne hjk)
  apply no_three_on_line T hcap a ha hr q hq (by intro t; fin_cases t <;> apply hA)
    (through (p i) (p j)) (through_ne_zero (hi.ne hij))
  intro t
  fin_cases t <;> simp_all [q]

/-- The inverse-square exceptional-point tail for actual nine-rich real conics. -/
theorem packing_tail (T P : Finset Point) (C : Finset Quad) (t : ℕ)
    (hcap : CapFour T) (hnine : 9 ≤ t)
    (hzero : ∀ a ∈ C, a ≠ 0) (hr : ∀ a ∈ C, t ≤ (trace T a).card)
    (hsep : ∀ a ∈ C, ∀ b ∈ C, a≠b → ¬∃ s : ℝ, s • a = b)
    (hw : ∀ x ∈ P, ∃ a ∈ C, ∃ b ∈ C, a≠b ∧ x∈trace T a ∧ x∈trace T b)
    (hgap : 8*T.card ≤ t^2) :
    C.card*t ≤ 2*T.card ∧ 2*P.card ≤ 4*(C.card*(C.card-1)) ∧ P.card*t^2 ≤ 8*T.card^2 :=
  ConicPacking.four_intersections T P C (trace T) t (fun _ _ => filter_subset ..) hr
    (fun a ha b hb hab => by
      convert intersection_four T hcap a b (hzero a ha) (hnine.trans (hr a ha))
        (hsep a ha b hb hab) using 1
      congr 1
      ext x
      simp) hw hgap

/-- info: 'RealConics.five_determine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms five_determine
/-- info: 'RealConics.factor_of_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factor_of_three
/-- info: 'RealConics.intersection_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms intersection_four
/-- info: 'RealConics.packing_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms packing_tail

end
end RealConics
