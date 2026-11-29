import RealConics

/-! Proper motions by nonsingular real 3×3 matrices on a pencil in an affine chart. -/
namespace RealConics
open Finset Matrix
open scoped Classical
noncomputable section
abbrev Vec := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def hom (x : Point) : Vec := ![1,x.1,x.2]
def rows (u v w : Vec) : Mat := Matrix.of (![u,v,w] : Fin 3 → Vec)
def bracket (u v w : Vec) : ℝ :=
  u 0*v 1*w 2+u 1*v 2*w 0+u 2*v 0*w 1-u 2*v 1*w 0-u 1*v 0*w 2-u 0*v 2*w 1

private theorem bracket_det (u v w : Vec) : bracket u v w = (rows u v w).det := by
  rw [Matrix.det_fin_three]
  simp [rows,bracket]; ring

private theorem bracket_transform (g : Mat) (u v w : Vec) :
    bracket (g *ᵥ u) (g *ᵥ v) (g *ᵥ w) = g.det*bracket u v w := by
  have he : rows (g *ᵥ u) (g *ᵥ v) (g *ᵥ w) = rows u v w * g.transpose := by
    ext i j
    fin_cases i <;> simp [rows,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]
  rw [bracket_det,he, Matrix.det_mul,Matrix.det_transpose,mul_comm,bracket_det]

private theorem bracket_smul_last (u v w : Vec) (s : ℝ) :
    bracket u v (s • w) = s*bracket u v w := by
  simp [bracket]; ring

private theorem bracket_chart (p x y : Point) : bracket (hom p) (hom x) (hom y) = lin (through p x) y := by
  simp [bracket,hom,through,lin]; ring

/-- The coefficient vector of det(P,X,GX) as a homogeneous quadratic. -/
def pencilForm (P : Vec) (g : Mat) : Quad :=
  mulLine ![0,-P 2,P 1] (g 0) +
  mulLine ![P 2,0,-P 0] (g 1) +
  mulLine ![-P 1,P 0,0] (g 2)

def hval (a : Quad) (v : Vec) : ℝ := a 0*v 0^2+a 1*v 0*v 1+a 2*v 0*v 2+
    a 3*v 1^2+a 4*v 1*v 2+a 5*v 2^2

@[simp] theorem hval_chart (a : Quad) (x : Point) : hval a (hom x) = val a x := by
  simp [hval,hom,val]

theorem hval_pencil (P : Vec) (g : Mat) (v : Vec) :
    hval (pencilForm P g) v = bracket P v (g *ᵥ v) := by
  simp [hval,pencilForm,mulLine,bracket,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

private theorem hval_smul (a : Quad) (v : Vec) (s : ℝ) : hval a (s • v) = s^2*hval a v := by
  simp [hval]; ring

private theorem hval_transform (P : Vec) (g : Mat) (v : Vec) :
    hval (pencilForm (g *ᵥ P) g) (g *ᵥ v) = g.det * hval (pencilForm P g) v := by
  simp only [hval_pencil,bracket_transform]

/-- The projective image exists in this chart when G(1,x) is a nonzero
multiple of the affine representative of y. -/
def Maps (g : Mat) (x y : Point) : Prop := ∃ s : ℝ, s ≠ 0 ∧ g *ᵥ hom x = s • hom y

/-- At some homogeneous input, its image is outside the line joining the input to p. -/
def NoncentralAt (p : Point) (g : Mat) : Prop :=
  ∃ v : Vec, bracket (hom p) v (g *ᵥ v) ≠ 0

/-- An affine direction and the corresponding homogeneous pencil line. -/
def direction (d : Point) : Vec := ![0,d.1,d.2]
def rayVal (p d : Point) (z : Vec) : ℝ :=
  d.1*(z 2-p.2*z 0)-d.2*(z 1-p.1*z 0)

/-- Each projective line through (1,p) is spanned by (1,p) and a nonzero
direction (0,d). Its equation in homogeneous coordinates is rayVal p d = 0. -/
def PreservesPencil (p : Point) (g : Mat) : Prop :=
  ∀ d : Point, d ≠ 0 → ∀ a b : ℝ,
    rayVal p d (g *ᵥ (a • hom p + b • direction d)) = 0

private theorem bracket_ray (p : Point) (d : Point) (a b : ℝ) (v : Vec) :
    bracket (hom p) (a • hom p + b • direction d) v = b * rayVal p d v := by
  simp [hom,bracket,direction,rayVal]; ring

private theorem ray_linear (p d : Point) (a b : ℝ) (u v : Vec) :
    rayVal p d (a • u + b • v) = a*rayVal p d u + b*rayVal p d v := by
  simp [rayVal]; ring

theorem noncentral_iff_not_preserves (p : Point) (g : Mat) :
    NoncentralAt p g ↔ ¬ PreservesPencil p g := by
  constructor
  · rintro ⟨z,hz⟩ h
    let d : Point := (z 1-p.1*z 0,z 2-p.2*z 0)
    have he : z = z 0 • hom p + (1:ℝ) • direction d := by
      ext i
      fin_cases i <;> simp [hom,direction,d] <;> ring
    apply hz
    calc bracket (hom p) z (g *ᵥ z) = rayVal p d (g *ᵥ z) := by
           conv_lhs => arg 2; rw [he]
           rw [bracket_ray,one_mul]
         _ = 0 := by
           by_cases hd : d=0
           · simp [hd,rayVal]
           · exact (congrArg (fun k => rayVal p d (g *ᵥ k)) he).trans (h d hd _ _)
  · intro h
    by_contra! hzero
    apply h
    intro d _ a b
    have allz (z : Vec) : bracket (hom p) z (g *ᵥ z)=0 := by
      by_contra h'; exact hzero ⟨z,h'⟩
    have hd := allz ((0:ℝ) • hom p + (1:ℝ) • direction d)
    have hd' := allz ((1:ℝ) • hom p + (1:ℝ) • direction d)
    rw [bracket_ray,one_mul,zero_smul,one_smul,zero_add] at hd
    rw [bracket_ray,one_mul,Matrix.mulVec_add, Matrix.mulVec_smul,Matrix.mulVec_smul,ray_linear,
      hd,mul_zero,add_zero,one_mul] at hd'
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,ray_linear,hd,hd']
    ring

private theorem forms_nonzero {p : Point} {g : Mat} (hg : g.det ≠ 0) (hn : NoncentralAt p g) :
    pencilForm (hom p) g ≠ 0 ∧ pencilForm (g *ᵥ hom p) g ≠ 0 := by
  obtain ⟨v,h⟩ := hn
  have h₁ : hval (pencilForm (hom p) g) v ≠ 0 := by rwa [hval_pencil]
  have h₂ : hval (pencilForm (g *ᵥ hom p) g) (g *ᵥ v) ≠ 0 := by
    rw [hval_transform]; exact mul_ne_zero hg h₁
  exact ⟨fun e => h₁ (by rw [e]; simp [hval]), fun e => h₂ (by rw [e]; simp [hval])⟩

private theorem center_on_forms (p : Point) (g : Mat) :
    val (pencilForm (hom p) g) p=0 ∧ val (pencilForm (g *ᵥ hom p) g) p=0 := by
  simp only [←hval_chart,hval_pencil,bracket]
  constructor <;> ring

private theorem move_on_forms {p x y : Point} {g : Mat}
    (hm : Maps g x y) (hline : lin (through p x) y=0) :
    val (pencilForm (hom p) g) x=0 ∧ val (pencilForm (g *ᵥ hom p) g) y=0 := by
  obtain ⟨s,hs,he⟩ := hm
  have hz : hval (pencilForm (hom p) g) (hom x)=0 := by
    rw [hval_pencil,he,bracket_smul_last,bracket_chart,hline,mul_zero]
  have ht := hval_transform (hom p) g (hom x)
  rw [hz,mul_zero,he,hval_smul] at ht
  exact ⟨by simpa using hz,by simpa using (mul_eq_zero.mp ht).resolve_left (pow_ne_zero 2 hs)⟩

private theorem maps_source_unique {g : Mat} (hg : g.det ≠ 0) {x z y : Point}
    (h : Maps g x y) (h' : Maps g z y) : x=z := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨t,_,ht⟩ := h'
  have hv : t • hom x = s • hom z := Matrix.mulVec_injective_of_det_ne_zero hg (by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, he, ht, smul_smul,smul_smul,mul_comm])
  have hst : t=s := by simpa [hom] using congrFun hv 0
  subst t
  have hx := congrFun hv 1
  have hy := congrFun hv 2
  simp [hom,hs] at hx hy
  exact Prod.ext hx hy

/-- A source x counts once when G moves it to another marked point on its
pencil line. The definition permits x=p and permits its image to equal p. -/
def sources (T : Finset Point) (p : Point) (g : Mat) : Finset Point :=
  T.filter fun x => ∃ y ∈ T, Maps g x y ∧ x≠y ∧ lin (through p x) y=0

private theorem proper_index {ι : Type*} [Fintype ι] (x y : ι → Point)
    (hx : Function.Injective x) (hy : Function.Injective y) (p : Point)
    (hn : 2 < Fintype.card ι) : ∃ i, x i≠p ∧ y i≠p := by
  classical
  by_contra! h
  let A := univ.filter fun i => x i=p
  let B := univ.filter fun i => y i=p
  have hA : A.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    hx ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hB : B.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    hy ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have hsub : univ ⊆ A ∪ B := by
    intro i _
    by_cases hi : x i=p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h i hi⟩)
  have ht := (card_le_card hsub).trans (card_union_le ..)
  rw [card_univ] at ht
  omega

/-- One noncentral matrix at a marked center produces two distinct nonzero
nine-rich quadratic traces through that center. Both full traces are on T. -/
theorem pencil_witnesses (T : Finset Point) (p : Point) (hp : p ∈ T) (g : Mat)
    (hg : g.det ≠ 0) (hn : NoncentralAt p g) (hc : CapFour T)
    (t : ℕ) (ht : 9≤t) (hr : t ≤ (sources T p g).card) :
    ∃ a b : Quad, a ≠ 0 ∧ b ≠ 0 ∧ t ≤ (trace T a).card ∧ t ≤ (trace T b).card ∧
      p ∈ trace T a ∧ p ∈ trace T b ∧ trace T a ≠ trace T b := by
  let A := pencilForm (hom p) g
  let B := pencilForm (g *ᵥ hom p) g
  let S := sources T p g
  have h (x : S) := (mem_filter.mp x.property).2
  choose y hyt hmap hne hline using h
  have hxy (x : S) := move_on_forms (hmap x) (hline x)
  have hsource (x : S) : x.val ∈ trace T A := mem_filter.mpr ⟨(mem_filter.mp x.property).1,(hxy x).1⟩
  have htarget (x : S) : y x ∈ trace T B := mem_filter.mpr ⟨hyt x,(hxy x).2⟩
  have hy : Function.Injective y := by
    intro x z he
    apply Subtype.ext
    exact maps_source_unique hg (hmap x) (he ▸ hmap z)
  have hA : t ≤ (trace T A).card := hr.trans (card_le_card (fun x hx => hsource ⟨x,hx⟩))
  have hB : t ≤ (trace T B).card := hr.trans (by
    simpa using (card_le_card_of_injOn (s := (univ : Finset S)) (t := trace T B) y
      (fun x _ => htarget x) (fun _ _ _ _ e => hy e)))
  have hz := forms_nonzero hg hn
  have h₀ := center_on_forms p g
  refine ⟨A,B,hz.1,hz.2,hA,hB,mem_filter.mpr ⟨hp,h₀.1⟩,mem_filter.mpr ⟨hp,h₀.2⟩,?_⟩
  intro he
  have hsz : 2 < Fintype.card S := by rw [Fintype.card_coe]; dsimp [S]; omega
  obtain ⟨x,hxp,hyp⟩ := proper_index (fun x : S => x.val) y Subtype.val_injective hy p hsz
  have hya := htarget x
  rw [←he] at hya
  let q : Fin 3 → Point := ![p,x.val,y x]
  have hq : Function.Injective q := triple_injective _ _ _ hxp.symm hyp.symm (hne x)
  apply no_three_on_line T hc A hz.1 (ht.trans hA) q hq ?_
    (through p x.val) (through_ne_zero (Ne.symm hxp)) ?_
  · intro i
    fin_cases i
    · exact h₀.1
    · exact (hxy x).1
    · exact (mem_filter.mp hya).2
  · intro i
    fin_cases i <;> simp [q,hline]

private theorem trace_smul (T : Finset Point) (a : Quad) (s : ℝ) (hs : s ≠ 0) :
    trace T (s • a) = trace T a := by
  ext x
  have he : val (s • a) x = s*val a x := by simp [val]; ring
  simp [trace,he,hs]

/-- Exact inverse-square bound for the number of marked centers admitting a
noncentral projectivity with at least t distinct moved sources on its pencil. -/
theorem noncentral_tail (T P : Finset Point) (hPT : P ⊆ T) (hc : CapFour T)
    (t : ℕ) (ht : 9 ≤ t) (hgap : 8*T.card ≤ t^2)
    (hmatch : ∀ p ∈ P, ∃ g : Mat, g.det ≠ 0 ∧ NoncentralAt p g ∧ t ≤ (sources T p g).card) :
    P.card*t^2 ≤ 8*T.card^2 := by
  classical
  let C := T.powerset.filter (fun F =>
    ∃ a : Quad, a ≠ 0 ∧ F = trace T a ∧ t ≤ F.card)
  have spec (F : Finset Point) (hF : F ∈ C) := (mem_filter.mp hF).2
  have member (a : Quad) (ha : a ≠ 0) (hr : t ≤ (trace T a).card) : trace T a ∈ C :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),a,ha,rfl,hr⟩
  have hpair (F : Finset Point) (hF : F ∈ C) (G : Finset Point) (hG : G ∈ C) (hne : F ≠ G) :
      (F ∩ G).card ≤ 4 := by
    obtain ⟨a,ha,rfl,hr⟩ := spec F hF
    obtain ⟨b,hb,rfl,_⟩ := spec G hG
    convert intersection_four T hc a b ha (ht.trans hr) ?_ using 1
    · rintro ⟨s,rfl⟩
      have hs : s ≠ 0 := fun e => hb (by simp [e])
      exact hne (trace_smul T a s hs).symm
  have hw (p : Point) (hp : p ∈ P) :
      ∃ F ∈ C, ∃ G ∈ C, F ≠ G ∧ p ∈ F ∧ p ∈ G := by
    obtain ⟨g,hg,hn,hr⟩ := hmatch p hp
    obtain ⟨a,b,ha,hb,hA,hB,hpA,hpB,hAB⟩ := pencil_witnesses T p (hPT hp) g hg hn hc t ht hr
    exact ⟨_,member a ha hA,_,member b hb hB,hAB,hpA,hpB⟩
  exact (ConicPacking.four_intersections T P C id t
    (fun _ hF => mem_powerset.mp (mem_filter.mp hF).1)
    (fun F hF => by obtain ⟨_,_,_,h⟩ := spec F hF; exact h)
    (fun i hi j hj hij => by
      convert hpair i hi j hj hij using 1
      congr 1
      ext x
      simp) hw hgap).2.2

/-- Summing the largest attainable match counts costs at most 2nK once
K ≥ 8 and K² ≥ 8n. Scores at or below K can be arbitrary. -/
theorem noncentral_sum (T : Finset Point) (hc : CapFour T) (K : ℕ)
    (hK : 8 ≤ K) (hgap : 8*T.card ≤ K^2) (score : Point → ℕ)
    (hmatch : ∀ p ∈ T, K < score p → ∃ g : Mat, g.det ≠ 0 ∧ NoncentralAt p g ∧
      score p ≤ (sources T p g).card) :
    (∑ p ∈ T, score p) ≤ 2*T.card*K := by
  apply ConicPacking.sum_scores T score K (by omega)
  intro t ht
  let P := T.filter (fun p => t ≤ score p)
  have h : P.card*t^2 ≤ 8*T.card^2 := noncentral_tail T P (filter_subset ..) hc t
    (by omega) (hgap.trans (Nat.pow_le_pow_left ht.le 2)) (by
      intro p hp
      obtain ⟨hp,hs⟩ := mem_filter.mp hp
      obtain ⟨g,hg,hn,hr⟩ := hmatch p hp (ht.trans_le hs)
      exact ⟨g,hg,hn,hs.trans hr⟩)
  calc _ ≤ 8*T.card^2 := h
       _ = T.card*(8*T.card) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ hgap

/-- info: 'RealConics.noncentral_iff_not_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noncentral_iff_not_preserves
/-- info: 'RealConics.pencil_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pencil_witnesses
/-- info: 'RealConics.noncentral_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noncentral_tail
/-- info: 'RealConics.noncentral_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms noncentral_sum

end
end RealConics
