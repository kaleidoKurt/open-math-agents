import OMAReductions.R_Erdos101_erdos_101_R8_H2_R1
import Mathlib

/-! A four-ray grid supplies quadratically many exact rainbow circles.
Pruning at a fixed degree retains many complete circles. The parent
reduction bounds each colour class below from the surviving minimum degree.
A related four-ray construction for R13.H2 was reported by @itsrainingmani
in lefttosolve2/open-math-agents issue 63965. -/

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

namespace RainbowGrid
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

private def colour (m : ℕ) (i : Fin 4) : Finset ℝ² :=
  (range (4*m)).image (fun a => rayPoint (i.val,a))

private theorem colour_subset (m : ℕ) (i : Fin 4) : colour m i ⊆ sites m := by
  intro q hq
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
  exact mem_image.mpr ⟨(i.val,k),mem_product.mpr ⟨mem_range.mpr i.isLt,hk⟩,rfl⟩

private theorem colours_disjoint (m : ℕ) (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (colour m i) (colour m j) := by
  apply disjoint_left.mpr
  intro q hi hj
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  obtain ⟨b,_,hb⟩ := mem_image.mp hj
  exact hij (Fin.ext (congrArg Prod.fst (rayPoint_inj hb)).symm)

private theorem hit_colour {m : ℕ} (u : ℝ²) (hu : u ∈ circles m) (i : Fin 4) :
    ∃ q ∈ colour m i, onCircle u q := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hu
  have ha := mem_range.mp (mem_product.mp hab).1
  have hb := mem_range.mp (mem_product.mp hab).2
  let k := a + i.val*(b+1)
  have hk : k < 4*m := by
    have hi : i.val ≤ 3 := by omega
    have := Nat.mul_le_mul hi (show b+1 ≤ m by omega)
    dsimp [k]; omega
  refine ⟨rayPoint (i.val,k),mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩,?_⟩
  apply (incident_iff (gridPoint (a,b)) i.val ((k:ℝ)+1) (by positivity)).mpr
  simp [k,gridPoint]
  ring

theorem refutes_four_parts : ¬ OMA.R_Erdos101_erdos_101_R8_H2_R1.H2 := by
  classical
  intro sparse
  let δ : ℝ := 1/1024
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨N,hN⟩ := sparse δ hδ
  let m := N+1
  have hm : 0 < m := by dsimp [m]; omega
  let S := sites m
  let U := circles m
  obtain ⟨hs,hu,h0,hcap,hfour⟩ := examples m hm
  change S.card = 16*m at hs
  change U.card = m^2 at hu
  have hlarge : N ≤ S.card := by rw [hs]; dsimp [m]; omega
  have hden : 4*δ*(S.card:ℝ)^2 = U.card := by rw [hs,hu]; push_cast; dsimp [δ]; ring
  let t := δ * S.card
  let support (u : ℝ²) := S.filter (onCircle u)
  obtain ⟨V,hVS,C,hC,hloss,hmin⟩ :=
    FourLineCore.prune S U support (fun _ _ => filter_subset ..) t
  have retained (u) (hc : u∈C) : u∈U ∧ support u ⊆ V := by
    rw [hC] at hc
    simpa only [mem_filter] using hc
  have hsize : δ*(S.card:ℝ)^2 ≤ C.card := by
    dsimp only [t] at hloss
    have room : 0 ≤ (δ * (S.card:ℝ)) * V.card := by positivity
    nlinarith only [hden,hloss,room,mul_nonneg hδ.le (sq_nonneg (S.card:ℝ))]
  have spos : 0 < (S.card:ℝ) := by rw [hs]; positivity
  have hcpos : 0 < (C.card:ℝ) := lt_of_lt_of_le (mul_pos hδ (sq_pos_of_pos spos)) hsize
  let W (i : Fin 4) := colour m i ∩ V
  have hsW (i : Fin 4) : W i ⊆ S := inter_subset_right.trans hVS
  have hdW (i j : Fin 4) (hij : i ≠ j) : Disjoint (W i) (W j) :=
    (colours_disjoint m i j hij).mono inter_subset_left inter_subset_left
  have hit (u) (hc : u∈C) (i : Fin 4) : ∃ q ∈ W i, onCircle u q := by
    obtain ⟨q,hq,hi⟩ := hit_colour u (retained u hc).1 i
    exact ⟨q,mem_inter.mpr ⟨hq,(retained u hc).2
      (mem_filter.mpr ⟨colour_subset m i hq,hi⟩)⟩,hi⟩
  have deg (i : Fin 4) (q) (hq : q∈W i) :
      δ * S.card ≤ ((C.filter fun u => onCircle u q).card : ℝ) := by
    have hv := (mem_inter.mp hq).2
    simpa [support,hVS hv,t] using hmin q hv
  have sizes := OMA.R_Erdos101_erdos_101_R8_H2_R1.origin_circle_part_lower_bound
    (Sstar:=S) (U':=C) (W:=W) (δ:=δ) h0 hsW hdW
    (card_pos.mp (Nat.cast_pos.mp hcpos)) hit deg
  exact (hN S hlarge h0 hcap W hsW hdW sizes C
    (fun u hc => ⟨(hfour u (retained u hc).1).1,(hfour u (retained u hc).1).2,hit u hc⟩)
    deg).not_ge hsize

end
end RainbowGrid

theorem OMA.disproof : ¬ OMA.R_Erdos101_erdos_101_R8_H2_R1.H2 :=
  RainbowGrid.refutes_four_parts
