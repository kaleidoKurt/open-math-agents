import OMAReductions.R_Erdos101_erdos_101_R8_H2_R2_H2_R1
import Mathlib


/-! Four rays refute the registered four-part origin-circle sparsity bound.

Our earlier four-ray grid refutes the dyadic-circle ancestor. Whole-edge
pruning supplies the other premise of the merged reduction by retaining one
point per colour and a positive minimum degree. Composing these facts gives
the exact negation below. The parent reduction supplies the cap on the number
of selected circles through a single marked point and the colour extraction.
A related four-ray polar construction was reported by @itsrainingmani in
lefttosolve2/open-math-agents issue 63965 for the separate R13.H2 target. -/
namespace FourRaysBucket
open EuclideanGeometry Finset
open scoped Classical

noncomputable section

private def pt (x y : ℝ) : ℝ² :=
  EuclideanSpace.single 0 x + EuclideanSpace.single 1 y

@[simp] private theorem pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
@[simp] private theorem pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

private def den (j : ℕ) : ℝ := 1 + (j:ℝ)^2

private theorem den_pos (j : ℕ) : 0 < den j := by dsimp [den]; positivity

private def ray (j : ℕ) (t : ℝ) : ℝ² :=
  pt (t / den j) ((j:ℝ) * (t / den j))

private theorem ray_x (j : ℕ) (t : ℝ) : (ray j t) 0 = t / den j := by simp [ray]
private theorem ray_y (j : ℕ) (t : ℝ) : (ray j t) 1 = (j:ℝ) * (ray j t) 0 := by simp [ray]

private theorem slope_unique {j l : ℕ} {t s : ℝ} (ht : 0 < t)
    (heq : ray j t = ray l s) : j = l := by
  have hx : 0 < (ray j t) 0 := by rw [ray_x]; exact div_pos ht (den_pos _)
  have h : (j:ℝ) * (ray j t) 0 = (l:ℝ) * (ray j t) 0 := by
    calc
      _ = (ray j t) 1 := (ray_y ..).symm
      _ = (ray l s) 1 := by rw [heq]
      _ = (l:ℝ) * (ray l s) 0 := ray_y ..
      _ = _ := by rw [heq]
  exact Nat.cast_inj (R := ℝ) |>.mp (mul_right_cancel₀ hx.ne' h)

private def onCircle (u q : ℝ²) : Prop :=
  q 0^2 + q 1^2 = u 0 * q 0 + u 1 * q 1

private theorem incident_iff (u : ℝ²) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    onCircle u (ray j t) ↔ t = u 0 + j * u 1 := by
  let x := (ray j t) 0
  have hx : 0 < x := by dsimp [x]; rw [ray_x]; exact div_pos ht (den_pos _)
  have hmul : x * den j = t := by dsimp [x]; rw [ray_x,div_mul_cancel₀ _ (den_pos _).ne']
  have hsq : x^2 + ((j:ℝ)*x)^2 = t*x := calc
    _ = (x * den j) * x := by dsimp [den]; ring
    _ = _ := by rw [hmul]
  unfold onCircle
  rw [ray_y]
  change x^2 + ((j:ℝ)*x)^2 = u 0*x + u 1*((j:ℝ)*x) ↔ _
  rw [hsq, show u 0*x + u 1*((j:ℝ)*x) = (u 0+j*u 1)*x by ring]
  exact ⟨fun h => mul_right_cancel₀ hx.ne' h, fun h => congrArg (· * x) h⟩

private def gridPoint (p : ℕ × ℕ) : ℝ² := pt (p.1+1) (p.2+1)
private def rayPoint (p : ℕ × ℕ) : ℝ² := ray p.1 (p.2+1)

private theorem gridPoint_inj : Function.Injective gridPoint := by
  intro p q h
  have h0 := congrArg (fun x : ℝ² => x 0) h
  have h1 := congrArg (fun x : ℝ² => x 1) h
  simp only [gridPoint, pt_zero, pt_one, add_left_inj, Nat.cast_inj] at h0 h1
  exact Prod.ext h0 h1

private theorem rayPoint_inj : Function.Injective rayPoint := by
  rintro ⟨j,a⟩ ⟨l,b⟩ h
  change ray j ((a:ℝ)+1) = ray l ((b:ℝ)+1) at h
  have hsl := slope_unique (by positivity) h
  subst l
  have he := congrArg (fun x : ℝ² => x 0) h
  simp only [ray_x,div_left_inj' (den_pos _).ne',add_left_inj,Nat.cast_inj] at he
  exact Prod.ext rfl he

/-- For each m>0, exactly 16m nonzero sample points suffice for m² distinct
parameters. Every origin-circle has at most four sample points and each
listed parameter has exactly four. -/
private def sites (m : ℕ) : Finset ℝ² := ((range 4) ×ˢ (range (4*m))).image rayPoint
private def circles (m : ℕ) : Finset ℝ² := ((range m) ×ˢ (range m)).image gridPoint

theorem examples (m : ℕ) (_hm : 0 < m) :
    let S := sites m
    let U := circles m
    S.card = 16*m ∧ U.card = m^2 ∧ (0 : ℝ²) ∉ S ∧
      (∀ u : ℝ², u ≠ 0 →
        (S.filter (fun q => q 0^2 + q 1^2 = u 0*q 0 + u 1*q 1)).card ≤ 4) ∧
      (∀ u ∈ U, u ≠ 0 ∧
        (S.filter (fun q => q 0^2 + q 1^2 = u 0*q 0 + u 1*q 1)).card = 4) := by
  classical
  let S := ((range 4) ×ˢ (range (4*m))).image rayPoint
  let U := ((range m) ×ˢ (range m)).image gridPoint
  let projected (u : ℝ²) (j : ℕ) := ray j (u 0 + j * u 1)
  let C (u : ℝ²) := S.filter (onCircle u)
  have hcov (u : ℝ²) : C u ⊆ (range 4).image (projected u) := by
    intro q hq
    obtain ⟨hqS,hinc⟩ := mem_filter.mp hq
    obtain ⟨⟨j,t⟩,hjt,rfl⟩ := mem_image.mp hqS
    have ht : 0 < (t:ℝ)+1 := by positivity
    have he := (incident_iff u j ((t:ℝ)+1) ht).mp hinc
    exact mem_image.mpr ⟨j,(mem_product.mp hjt).1,congrArg (ray j) he.symm⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · change S.card = 16*m
    dsimp [S]
    rw [card_image_of_injective _ rayPoint_inj,card_product,card_range,card_range]
    ring
  · change U.card = m^2
    dsimp [U]
    rw [card_image_of_injective _ gridPoint_inj,card_product,card_range,sq]
  · intro h
    obtain ⟨⟨j,t⟩,_,he⟩ := mem_image.mp h
    have hx := congrArg (fun q : ℝ² => q 0) he
    change (ray j ((t:ℝ)+1)) 0 = 0 at hx
    rw [ray_x] at hx
    exact (div_pos (by positivity) (den_pos j)).ne' hx
  · intro u _
    exact ((card_le_card (hcov u)).trans card_image_le).trans_eq (card_range 4)
  · rintro u hu
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    rw [mem_range] at ha hb
    let u := gridPoint (a,b)
    have hu0 : u 0 = (a:ℝ)+1 := by simp [u,gridPoint]
    have hu1 : u 1 = (b:ℝ)+1 := by simp [u,gridPoint]
    have hpos (j : ℕ) : 0 < u 0+j*u 1 := by rw [hu0,hu1]; positivity
    refine ⟨?_,?_⟩
    · intro he
      have hzero : u 0 = 0 := congrArg (fun q : ℝ² => q 0) he
      rw [hu0] at hzero
      linarith [Nat.cast_nonneg (α := ℝ) a]
    · have hall : (range 4).image (projected u) ⊆ C u := by
        rintro q hq
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
        refine mem_filter.mpr ⟨?_,(incident_iff u j _ (hpos j)).mpr rfl⟩
        have hj3 : j ≤ 3 := by have hj4 := mem_range.mp hj; omega
        have hidx : a+j*(b+1) < 4*m := by
          have hprod := Nat.mul_le_mul hj3 (show b+1 ≤ m by omega)
          omega
        refine mem_image.mpr ⟨⟨j,a+j*(b+1)⟩,mem_product.mpr ⟨hj,mem_range.mpr hidx⟩,?_⟩
        apply congrArg (ray j)
        rw [hu0,hu1]
        push_cast
        ring
      have hinj : Function.Injective (projected u) := fun j l he => slope_unique (hpos j) he
      change (C u).card = 4
      rw [le_antisymm (hcov u) hall,card_image_of_injective _ hinj,card_range]

private def horizontal (m : ℕ) : Finset ℝ² :=
  (range m).image fun a => rayPoint (0,a)

private theorem horizontal_card (m : ℕ) : (horizontal m).card = m := by
  have inj : Function.Injective (fun a : ℕ => rayPoint (0,a)) :=
    fun _ _ h => congrArg Prod.snd (rayPoint_inj h)
  simp [horizontal, card_image_of_injective _ inj]

private theorem horizontal_subset (m : ℕ) : horizontal m ⊆ sites m := by
  intro q hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
  apply mem_image.mpr
  exact ⟨(0,a),mem_product.mpr ⟨by change 0 ∈ range 4; decide,
    mem_range.mpr (by have := mem_range.mp ha; change a < 4*m; omega)⟩,rfl⟩

private theorem horizontal_degree {m : ℕ} {q : ℝ²} (hq : q ∈ horizontal m) :
    ((circles m).filter (fun u => q 0^2 + q 1^2 = u 0*q 0 + u 1*q 1)).card = m := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
  let row := (range m).image fun b => gridPoint (a,b)
  have inj : Function.Injective (fun b : ℕ => gridPoint (a,b)) :=
    fun _ _ h => congrArg Prod.snd (gridPoint_inj h)
  have eq : (circles m).filter (fun u =>
        (rayPoint (0,a)) 0^2 + (rayPoint (0,a)) 1^2 =
        u 0*(rayPoint (0,a)) 0 + u 1*(rayPoint (0,a)) 1) = row := by
    ext u
    constructor
    · intro hu
      obtain ⟨hu,hinc⟩ := mem_filter.mp hu
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hu
      have he := (incident_iff (gridPoint (i,j)) 0 ((a:ℝ)+1) (by positivity)).mp hinc
      have hi : a = i := by simpa [gridPoint] using he
      subst i
      exact mem_image.mpr ⟨j,(mem_product.mp hij).2,rfl⟩
    · intro hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(a,j),mem_product.mpr ⟨ha,hj⟩,rfl⟩,?_⟩
      apply (incident_iff (gridPoint (a,j)) 0 ((a:ℝ)+1) (by positivity)).mpr
      simp [gridPoint]
  rw [eq]
  simp [row,card_image_of_injective _ inj]

/-- The dyadic restrictions also hold for the four-ray example. Pair-packing and
hinge energy are the author's lemmas in reduction PR 53619. -/
theorem refutes_bucket_step : ¬ OMA.R_Erdos101_erdos_101_R8_H2_R2.H2 := by
  intro h
  obtain ⟨N,hN⟩ := h (1/512) (1/256) (by norm_num) (by norm_num)
  let m := N+1
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨hs,hu,hzero,hcap,hcount⟩ := examples m hm
  have hlarge : N ≤ (sites m).card := by rw [hs]; dsimp [m]; omega
  have hc : 0 < (m:ℝ) := by exact_mod_cast hm
  have hbad := hN (sites m) (circles m) (horizontal m) m hlarge hzero hcap hcount
    (OMA.R_Erdos101_erdos_101_R8_H2_R2.origin_circle_pair_packing hzero hcount)
    (OMA.R_Erdos101_erdos_101_R8_H2_R2.origin_circle_hinge_energy hcount)
    (horizontal_subset m)
    (by rw [hs,horizontal_card]; push_cast; linarith)
    (by rw [hs]; push_cast; linarith)
    (by rw [hs]; omega)
    (by rw [hs,horizontal_card]; push_cast; nlinarith)
    (fun q hq => by rw [horizontal_degree hq]; omega)
  rw [hs,hu] at hbad
  push_cast at hbad
  nlinarith [sq_pos_of_pos hc]

end
end FourRaysBucket


/- Whole-edge pruning and the fractional Sylvester–Gallai condition.

The whole-support potential used below generalizes the planar proofs by @SlipstreamAI
(Erdos101.erdos_101.R3.H1) and @Narden91 (Erdos101.erdos_101.R2.H1.R1.H1.R4)
to arbitrary indexed subfamilies and arbitrary ambient dimension. -/

namespace FourLineCore
open Finset
open scoped Classical
noncomputable section

variable {α β : Type*}

/-- Keep an induced family with minimum degree at least t. The loss of whole
edges is at most t times the number of removed vertices. -/
theorem prune (X : Finset α) (E : Finset β) (support : β → Finset α)
    (hs : ∀ e ∈ E, support e ⊆ X) (t : ℝ) :
    ∃ W ⊆ X, ∃ A : Finset β, A = E.filter (fun e => support e ⊆ W) ∧
      E.card - t * ((X.card:ℝ) - W.card) ≤ A.card ∧
      ∀ x ∈ W, t ≤ ((A.filter fun e => x ∈ support e).card : ℝ) := by
  classical
  let kept := fun W : Finset α => E.filter (fun e => support e ⊆ W)
  let score := fun W : Finset α => ((kept W).card : ℝ) - t * W.card
  obtain ⟨W,hW,hmax⟩ := X.powerset.exists_max_image score ⟨X,mem_powerset.mpr Subset.rfl⟩
  have hWX := mem_powerset.mp hW
  have hself : kept X = E := filter_eq_self.mpr hs
  refine ⟨W,hWX,kept W,rfl,?_,?_⟩
  · have h := hmax X (mem_powerset.mpr Subset.rfl)
    simp only [score,hself] at h
    linarith
  · intro x hx
    have h := hmax (W.erase x) (mem_powerset.mpr ((erase_subset x W).trans hWX))
    have hdel : (kept W).filter (fun e => x ∉ support e) = kept (W.erase x) := by
      ext e
      simp [kept, subset_erase, and_assoc]
    have hsplit := (kept W).card_filter_add_card_filter_not fun e => x ∈ support e
    rw [hdel] at hsplit
    have hsplit' : (((kept W).filter fun e => x ∈ support e).card : ℝ) +
        (kept (W.erase x)).card = (kept W).card := by exact_mod_cast hsplit
    have hsize : ((W.erase x).card : ℝ) + 1 = W.card := by exact_mod_cast card_erase_add_one hx
    change (kept (W.erase x)).card - t * ((W.erase x).card : ℝ) ≤
      (kept W).card - t * (W.card : ℝ) at h
    nlinarith only [h, hsplit', congrArg (fun a : ℝ => t*a) hsize]

end
end FourLineCore

namespace FourRayCore
open EuclideanGeometry Finset
open scoped Classical
noncomputable section

private def onCircle (u q : ℝ²) : Prop :=
  q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1

private theorem four_part_pruning : OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1.H1 := by
  classical
  intro δ hδ _ S0 S1 S2 S3 U S h0 d01 d02 d03 d12 d13 d23 hone hd
  change δ * (S.card : ℝ)^2 ≤ U.card at hd
  let t := (δ / 4) * S.card
  let support (u : ℝ²) := S.filter (onCircle u)
  have total (u) (hu : u ∈ U) : (S.filter (onCircle u)).card = 4 := by
    obtain ⟨_,h1,h2,h3,h4⟩ := hone u hu
    have add (A B : Finset ℝ²) (h : Disjoint A B) :
        ((A ∪ B).filter (onCircle u)).card =
          (A.filter (onCircle u)).card + (B.filter (onCircle u)).card := by
      rw [filter_union,card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..))]
    change ((S0 ∪ S1 ∪ S2 ∪ S3).filter (onCircle u)).card = 4
    rw [add _ _ (by simp [d03,d13,d23]),add _ _ (by simp [d02,d12]),add _ _ d01]
    rw [show (S0.filter (onCircle u)).card = 1 from h1,
      show (S1.filter (onCircle u)).card = 1 from h2,
      show (S2.filter (onCircle u)).card = 1 from h3,
      show (S3.filter (onCircle u)).card = 1 from h4]
  obtain ⟨W,hWS,C,hC,hloss,hmin⟩ :=
    FourLineCore.prune S U support (fun _ _ => filter_subset ..) t
  have retained (u) (hu : u∈C) : u∈U ∧ support u ⊆ W := by
    rw [hC] at hu
    simpa only [mem_filter] using hu
  have hCU : C ⊆ U := fun u hu => (retained u hu).1
  have hkeep (u) (hu : u∈C) : support u ⊆ W := (retained u hu).2
  have hsize : (δ/4)*(S.card:ℝ)^2 ≤ C.card := by
    dsimp only [t] at hloss
    have room : 0 ≤ (δ / 4 * (S.card:ℝ)) * W.card := by positivity
    nlinarith only [hd,hloss,room,
      mul_nonneg hδ.le (sq_nonneg (S.card:ℝ))]
  have subset0 : S0 ⊆ S := by intro x hx; simp [S,hx]
  have subset1 : S1 ⊆ S := by intro x hx; simp [S,hx]
  have subset2 : S2 ⊆ S := by intro x hx; simp [S,hx]
  have subset3 : S3 ⊆ S := by intro x hx; simp [S,hx]
  have full (X : Finset ℝ²) (hX : X ⊆ S) (u) (hu : u∈C) :
      ((X ∩ W).filter (onCircle u)) = X.filter (onCircle u) := by
    ext p
    simp only [mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hkeep u hu (mem_filter.mpr ⟨hX h.1,h.2⟩)⟩,h.2⟩⟩
  have degree (p) (hp : p ∈ W) : t ≤ ((C.filter fun u => onCircle u p).card : ℝ) := by
    simpa [support, hWS hp] using hmin p hp
  have size (X : Finset ℝ²) (hX : X ⊆ S)
      (hXone : ∀ u∈C, (X.filter (onCircle u)).card = 1) : t ≤ ((X ∩ W).card : ℝ) := by
    have inc : C.card = ∑ p ∈ X ∩ W, (C.filter (fun u => onCircle u p)).card := calc
      _ = ∑ u ∈ C, ((X ∩ W).filter (onCircle u)).card := by
        rw [sum_congr rfl (fun u hu => (congrArg card (full X hX u hu)).trans (hXone u hu))]
        simp
      _ = _ := by simp only [card_filter]; rw [sum_comm]
    have cap (p) (hp : p ∈ X ∩ W) : (C.filter (fun u => onCircle u p)).card ≤ S.card := by
      have h := OMA.R_Erdos101_erdos_101_R8_H2_R2.origin_circle_star_cap (Sstar:=S) (U:=C)
        h0 (fun u hu => ⟨(hone u (hCU hu)).1,total u (hCU hu)⟩) (hX (mem_inter.mp hp).1)
      change 3 * (C.filter (fun u => onCircle u p)).card ≤ S.card - 1 at h
      omega
    have hb : C.card ≤ (X ∩ W).card * S.card := by
      calc C.card = _ := inc
           _ ≤ ∑ _ ∈ X ∩ W, S.card := sum_le_sum cap
           _ = _ := by simp
    by_cases hs : S.card = 0
    · simp [t,hs]
    have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    apply le_of_mul_le_mul_right (a:=(S.card:ℝ)) _ hp
    calc t * S.card = (δ/4)*(S.card:ℝ)^2 := by dsimp [t]; ring
         _ ≤ C.card := hsize
         _ ≤ _ := by exact_mod_cast hb
  refine ⟨S0∩W,S1∩W,S2∩W,S3∩W,C,inter_subset_left,inter_subset_left,
    inter_subset_left,inter_subset_left,hCU,?_,hsize,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u hu
    change ((S0 ∩ W).filter (onCircle u)).card = 1 ∧ ((S1 ∩ W).filter (onCircle u)).card = 1 ∧
      ((S2 ∩ W).filter (onCircle u)).card = 1 ∧ ((S3 ∩ W).filter (onCircle u)).card = 1
    rw [full _ subset0 _ hu,full _ subset1 _ hu,full _ subset2 _ hu,full _ subset3 _ hu]
    exact (hone u (hCU hu)).2
  · exact size _ subset0 (fun u hu => (hone u (hCU hu)).2.1)
  · exact size _ subset1 (fun u hu => (hone u (hCU hu)).2.2.1)
  · exact size _ subset2 (fun u hu => (hone u (hCU hu)).2.2.2.1)
  · exact size _ subset3 (fun u hu => (hone u (hCU hu)).2.2.2.2)
  all_goals exact fun q hq => degree q (mem_inter.mp hq).2

end
end FourRayCore

/-- Four-ray circles refute the actual four-part sparsity statement in the merged reduction. -/
theorem OMA.disproof : ¬ OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1.H2 :=
  fun sparse => FourRaysBucket.refutes_bucket_step
    (OMA.R_Erdos101_erdos_101_R8_H2_R2_H2_R1.main FourRayCore.four_part_pruning sparse)
