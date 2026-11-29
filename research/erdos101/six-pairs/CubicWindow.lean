import RarityDegeneracies

/-! Arbitrarily large families of rich overlaps on the real cubic graph, using
the exact marked crossing predicate and a finite integer interval of sites. -/
namespace CubicWindow

open EuclideanGeometry MarkedRarity
noncomputable section

def point (t : ℝ) : ℝ² := EuclideanSpace.single 0 t + EuclideanSpace.single 1 (t^3)

@[simp] private theorem xcoord (t : ℝ) : point t 0 = t := by simp [point]
@[simp] private theorem ycoord (t : ℝ) : point t 1 = t^3 := by simp [point]

private theorem point_ne {x y : ℝ} (h : x ≠ y) : point x ≠ point y := by
  intro e
  exact h (by simpa using congrArg (fun p : ℝ² => p 0) e)

/-- Three distinct cubic parameters summing to zero give a collinear triple. -/
theorem on_secant {x y t : ℝ} (hne : x ≠ y) (hs : x+y+t=0) :
    point t ∈ line[ℝ,point x,point y] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨(t-x)/(y-x),?_⟩
  have ht : t = -x-y := by linarith
  have hden : y-x ≠ 0 := sub_ne_zero.mpr hne.symm
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply_module'] <;> rw [ht] <;> field_simp <;> ring

/-- The cubic on the chord through x and y factors with third root −x−y. -/
theorem secant_roots {x y t : ℝ} (h : point t ∈ line[ℝ,point x,point y]) :
    (t-x)*(t-y)*(t+x+y) = 0 := by
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have h0 := congrArg (fun p : ℝ² => p 0) hr
  have h1 := congrArg (fun p : ℝ² => p 1) hr
  simp [AffineMap.lineMap_apply_module'] at h0 h1
  linear_combination -h1 + (y^2+x*y+x^2)*h0

private theorem distinct_secants {a y b p : ℝ} (hab : a ≠ b) (hap : a ≠ p)
    (hs : a+b+p ≠ 0) : line[ℝ,point a,point y] ≠ line[ℝ,point b,point p] := by
  intro he
  have ha : point a ∈ line[ℝ,point b,point p] := he ▸ left_mem_affineSpan_pair ℝ (point a) (point y)
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hap)) hs) (secant_roots ha)

theorem two_crossings {i j : ℝ} (hi : 1 < i) (hj : 2*i+1 < j) :
    Cross (point j,point (j-i)) (point 0,point i) (point (-j)) ∧
    Cross (point j,point (j-i)) (point 1,point (i+1)) (point (-j-1)) := by
  constructor <;> unfold Cross <;> dsimp only <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | apply point_ne <;> linarith
    | apply distinct_secants <;> linarith
    | apply on_secant <;> linarith

/-- The integer ranges in the proposed sharpness example satisfy the real bounds. -/
theorem window_crossings (m i j : ℕ) (hm : 3 ≤ m) (hi : 2 ≤ i) (hi' : i ≤ m+1)
    (hj : 3*m+1 ≤ j) :
    Cross (point j,point ((j:ℝ)-i)) (point 0,point i) (point (-(j:ℝ))) ∧
    Cross (point j,point ((j:ℝ)-i)) (point 1,point ((i:ℝ)+1)) (point (-(j:ℝ)-1)) := by
  apply two_crossings
  · exact_mod_cast (show 1 < i by omega)
  · exact_mod_cast (show 2*i+1 < j by omega)

end
end CubicWindow

namespace CubicWindow
open EuclideanGeometry MarkedRarity Finset
open scoped Classical
noncomputable section

/-- The parameter window includes every marked center, endpoint, and intersection. -/
def sites (m : ℕ) : Finset ℝ² :=
  (Icc (-(4*(m:ℤ)+1)) (4*(m:ℤ)+1)).image fun (k : ℤ) => point (k:ℝ)

private theorem marked {m : ℕ} (k : ℤ) (hl : -(4*(m:ℤ)+1) ≤ k) (hr : k ≤ 4*(m:ℤ)+1) :
    point (k:ℝ) ∈ sites m := mem_image.mpr ⟨k,mem_Icc.mpr ⟨hl,hr⟩,rfl⟩

theorem sites_on_graph {m : ℕ} {p : ℝ²} (hp : p ∈ sites m) : p 1 = (p 0)^3 := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hp
  simp

theorem sites_cap_of_four_le (m n : ℕ) (hn : 4 ≤ n) : NonCollinearFor n (sites m : Set ℝ²) := by
  intro A hA hfin hcard hcol
  obtain ⟨p,hp,q,hq,hpq⟩ := (Set.one_lt_ncard hfin).mp (by omega)
  obtain ⟨x,_,rfl⟩ := mem_image.mp (hA hp)
  obtain ⟨y,_,rfl⟩ := mem_image.mp (hA hq)
  let B : Finset ℝ² := {point x,point y,point (-(x:ℝ)-y)}
  have sub : A ⊆ (B : Set ℝ²) := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := mem_image.mp (hA hr)
    have hz := secant_roots (hcol.mem_affineSpan_of_mem_of_ne hp hq hr hpq)
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h | h
      · simp [B,sub_eq_zero.mp h]
      · simp [B,sub_eq_zero.mp h]
    · simp [B,show (t:ℝ) = -(x:ℝ)-y by linarith]
  have hbc : B.card ≤ 3 := by
    apply (Finset.card_insert_le ..).trans
    have := Finset.card_insert_le (point (y:ℝ)) ({point (-(x:ℝ)-y)} : Finset ℝ²)
    simpa using Nat.succ_le_succ this
  have hc := Set.ncard_le_ncard sub B.finite_toSet
  rw [Set.ncard_coe_finset] at hc
  omega

theorem sites_cap (m : ℕ) : NonCollinearFor 5 (sites m : Set ℝ²) :=
  sites_cap_of_four_le m 5 (by decide)

def overlaps (S : Finset ℝ²) (y p w q : ℝ²) : Finset (ℝ² × ℝ²) :=
  (S ×ˢ S).filter fun u => (∃ z ∈ S, Cross u (y,p) z) ∧ (∃ s ∈ S, Cross u (w,q) s)

private theorem pointInt_injective : Function.Injective (fun k : ℤ => point (k:ℝ)) := by
  intro k l h
  have he : (k:ℝ) = l := by simpa using congrArg (fun t : ℝ² => t 0) h
  exact_mod_cast he

theorem sites_card (m : ℕ) : (sites m).card = 8*m+3 := by
  rw [sites, card_image_of_injective _ pointInt_injective, Int.card_Icc]
  omega

/-- For each chosen third center p, at least m different ordered endpoints
are common neighbors of (0,p) and (1,p+1), with parameters on the cubic. -/
theorem many_neighbors (m : ℕ) (hm : 3 ≤ m) (i : ℤ) (hi : 2 ≤ i) (hi' : i ≤ (m:ℤ)+1) :
    m ≤ (overlaps (sites m) (point 0) (point i) (point 1) (point ((i:ℝ)+1))).card := by
  let J := Icc (3*(m:ℤ)+1) (4*(m:ℤ))
  let pair (j : ℤ) := (point (j:ℝ),point ((j:ℝ)-i))
  have inj : Function.Injective pair := fun j k h => pointInt_injective (congrArg Prod.fst h)
  have hsub : J.image pair ⊆ overlaps (sites m) (point 0) (point i) (point 1) (point ((i:ℝ)+1)) := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    have hj' : 2*(i:ℝ)+1 < j := by exact_mod_cast (show 2*i+1 < j by omega)
    obtain ⟨h1,h2⟩ := two_crossings (by exact_mod_cast (show (1:ℤ) < i by omega)) hj'
    refine mem_filter.mpr ⟨mem_product.mpr ⟨marked j (by omega) (by omega),?_⟩,
      ⟨point (-(j:ℝ)),?_,h1⟩,⟨point (-(j:ℝ)-1),?_,h2⟩⟩
    · simpa using marked (m := m) (j-i) (by omega) (by omega)
    · simpa using marked (m := m) (-j) (by omega) (by omega)
    · simpa using marked (m := m) (-j-1) (by omega) (by omega)
  have hc := card_le_card hsub
  rw [card_image_of_injective _ inj] at hc
  have hsize : J.card = m := by dsimp only [J]; rw [Int.card_Icc]; omega
  exact hsize.symm.le.trans hc

/-- Every size m has a finite five-free cubic configuration with m distinct
third centers, each admitting a fourth center and m ordered common neighbors. -/
theorem cubic_window (m : ℕ) (hm : 3 ≤ m) :
    ∃ S : Finset ℝ², (∀ p ∈ S, p 1 = (p 0)^3) ∧ NonCollinearFor 5 (S : Set ℝ²) ∧
      point 0 ∈ S ∧ point 1 ∈ S ∧ point 0 ≠ point 1 ∧
      m ≤ (S.filter fun p => ∃ q ∈ S, point 1 ≠ q ∧
        m ≤ (overlaps S (point 0) p (point 1) q).card).card := by
  refine ⟨sites m,fun _ hp => sites_on_graph hp,sites_cap m,?_,?_,point_ne (by norm_num),?_⟩
  · simpa using marked (m := m) 0 (by omega) (by omega)
  · simpa using marked (m := m) 1 (by omega) (by omega)
  · let I := Icc (2:ℤ) ((m:ℤ)+1)
    have hsub : I.image (fun (i : ℤ) => point (i:ℝ)) ⊆
        (sites m).filter (fun p => ∃ q ∈ sites m, point 1 ≠ q ∧
          m ≤ (overlaps (sites m) (point 0) p (point 1) q).card) := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      have hi' : (2:ℝ) ≤ i := by exact_mod_cast hi1
      refine mem_filter.mpr ⟨marked i (by omega) (by omega),point ((i:ℝ)+1),?_,
        point_ne (by linarith),many_neighbors m hm i hi1 hi2⟩
      simpa using marked (m := m) (i+1) (by omega) (by omega)
    have hc := card_le_card hsub
    rw [card_image_of_injective _ pointInt_injective] at hc
    have hsize : I.card = m := by dsimp only [I]; rw [Int.card_Icc]; omega
    exact hsize.symm.le.trans hc

open MvPolynomial

def equation : MvPolynomial (Fin 2) ℝ := X 1 - X 0 ^ 3

theorem equation_irreducible : Irreducible equation := by
  let e := (renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv ℝ 1)
  apply (MulEquiv.irreducible_iff e).mp
  have he : e equation = Polynomial.X - Polynomial.C ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ)^3) := by
    change (finSuccEquiv ℝ 1) ((renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)) equation) = _
    simp only [equation, map_sub, map_pow, renameEquiv_apply, rename_X,
      Equiv.swap_apply_left, Equiv.swap_apply_right, finSuccEquiv_X_zero]
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, finSuccEquiv_X_succ]
  change Irreducible (e equation)
  rw [he]
  exact Polynomial.irreducible_X_sub_C _

theorem equation_degree : equation.totalDegree = 3 := by
  have hi := totalDegree_sub (X (1 : Fin 2) : MvPolynomial _ ℝ) (X 0 ^ 3)
  have lo := totalDegree_sub (X (1 : Fin 2) : MvPolynomial _ ℝ) equation
  change equation.totalDegree ≤ _ at hi
  rw [show X (1 : Fin 2) - equation = (X 0 : MvPolynomial (Fin 2) ℝ)^3 by
    unfold equation; ring] at lo
  simp only [totalDegree_X, totalDegree_X_pow] at hi lo
  omega

/-- The proposed uniform rarity statement with its lower degree threshold as a parameter. -/
def UniformRarity (lower : ℕ) : Prop :=
  let Q : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun S u v =>
    ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]
  ∀ d : ℕ, ∃ M : ℕ, ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → lower ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) →
      ∀ y ∈ S, ∀ w ∈ S, y ≠ w →
        (S.filter (fun y' => ∃ w' ∈ S, w ≠ w' ∧
          M < ((S ×ˢ S).filter (fun u => Q S u (y, y') ∧ Q S u (w, w'))).card)).card ≤ M

/-- Lowering the proposed H2 threshold from four to three makes the claim false. -/
theorem not_uniformRarity_three : ¬ UniformRarity 3 := by
  intro claim
  obtain ⟨M,hM⟩ := claim 3
  obtain ⟨S,onGraph,hS,h0,h1,h01,large⟩ := cubic_window (M+3) (by omega)
  have vanishes : ∀ p ∈ S, eval (fun i => p i) equation = 0 := by
    intro p hp
    simp [equation,onGraph p hp]
  have upper := hM S hS equation equation_irreducible (by rw [equation_degree])
    (by rw [equation_degree]) vanishes (point 0) h0 (point 1) h1 h01
  have impossible : M+3 ≤ M := by
    apply large.trans
    refine le_trans ?_ upper
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,q,hq,hn,h⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hp,q,hq,hn,?_⟩
    calc
      M < (overlaps S (point 0) p (point 1) q).card := by omega
      _ = _ := by
        apply congrArg Finset.card
        unfold overlaps
        exact @Finset.filter_congr_decidable _ _ _ _ (fun _ => Classical.propDecidable _)
  omega

#print axioms sites_cap_of_four_le
#print axioms sites_card
#print axioms cubic_window
#print axioms not_uniformRarity_three
end
end CubicWindow
