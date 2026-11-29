import Mathlib

/-! The seven-point non-Fano configuration cannot lie on two real conics
whose defining quadratic forms have a strict, fixed sign on each other.
Coordinates are normalized by a projective frame. -/
namespace Erdos101NonFanoConics

abbrev V := Fin 3 → ℝ

/-- The seven nonzero binary triples, read as real homogeneous coordinates.
Their order is X, Y, X+Y, W, X+W, Y+W, X+Y+W. -/
def mark (i : Fin 7) (j : Fin 3) : ℝ := (((i.val + 1) / 2 ^ j.val) % 2 : ℕ)

def mixed (x y z : Bool) : Prop := x ≠ y ∨ y ≠ z

def sixLines (x y z o p q r : Bool) : Prop :=
  mixed x y z ∧ mixed x o p ∧ mixed y o q ∧ mixed z o r ∧ mixed p y r ∧ mixed q x r

/-- The one missing Fano triple is monochromatic in every two-coloring
that is mixed on the six geometric triples. -/
theorem missing_fano_triple : ∀ x y z o p q r : Bool, sixLines x y z o p q r →
    z = p ∧ z = q ∧ (z ≠ x ∨ z ≠ y) := by
  unfold sixLines mixed
  decide

/-- A conic containing no projective line cannot vanish at all three
distinct directions represented by u, v, and u + v for a nonzero minor. -/
def noLine (F : QuadraticForm ℝ V) : Prop :=
  ∀ u v : V, (∃ i j : Fin 3, u i * v j ≠ u j * v i) →
    F u = 0 → F v = 0 → F (u+v) ≠ 0

theorem noLine_of_no_projective_line (F : QuadraticForm ℝ V)
    (hF : ∀ u v : V, (∃ i j : Fin 3, u i * v j ≠ u j * v i) →
      ∃ s t : ℝ, F (s • u + t • v) ≠ 0) : noLine F := by
  intro u v huv hu hv huv0
  obtain ⟨B, hB⟩ := F.exists_companion
  have hcross : B u v = 0 := by linarith [hB u v]
  obtain ⟨s,t,hst⟩ := hF u v huv
  apply hst
  rw [hB, QuadraticMap.map_smul, QuadraticMap.map_smul]
  simp [hu,hv,hcross]

private theorem mark_sum {i j k : Fin 7} (h : mark i + mark j = mark k)
    (hn : ∃ u v : Fin 3, mark i u * mark j v ≠ mark i v * mark j u)
    (F : Bool → QuadraticForm ℝ V) (hline : ∀ c, noLine (F c))
    (color : Fin 7 → Bool) (hz : ∀ u, F (color u) (mark u) = 0) :
    mixed (color i) (color j) (color k) := by
  unfold mixed
  by_contra! same
  have hj : F (color i) (mark j) = 0 := by rw [same.1]; exact hz j
  have hk : F (color i) (mark k) = 0 := by rw [same.1, same.2]; exact hz k
  exact (hline (color i) _ _ hn (hz i) hj) (by rw [h]; exact hk)

/-- Two quadratic zero sets with no line component and with defining
forms positive on the opposite assigned marks exclude the configuration. -/
theorem separated_conics_exclude (F : Bool → QuadraticForm ℝ V)
    (color : Fin 7 → Bool) (hline : ∀ c, noLine (F c))
    (hz : ∀ i, F (color i) (mark i) = 0)
    (hs : ∀ i c, c ≠ color i → 0 < F c (mark i)) : False := by
  have incidence (i j k : Fin 7) (u v : Fin 3)
      (he : mark i + mark j = mark k)
      (hm : mark i u * mark j v ≠ mark i v * mark j u) :=
    mark_sum he ⟨u,v,hm⟩ F hline color hz
  have hmix : sixLines (color 0) (color 1) (color 2) (color 3)
      (color 4) (color 5) (color 6) := by
    refine ⟨incidence 0 1 2 0 1 ?_ ?_, incidence 0 3 4 0 2 ?_ ?_,
      incidence 1 3 5 1 2 ?_ ?_, incidence 2 3 6 0 2 ?_ ?_,
      incidence 4 1 6 0 1 ?_ ?_, incidence 5 0 6 1 0 ?_ ?_⟩
    all_goals first | (apply funext; intro i; fin_cases i <;> norm_num [mark]) | norm_num [mark]
  obtain ⟨h4,h5,hother⟩ := missing_fano_triple _ _ _ _ _ _ _ hmix
  let Q := F (color 2)
  have nonneg (i : Fin 7) : 0 ≤ Q (mark i) := by
    by_cases h : color 2 = color i
    · exact (show Q (mark i) = 0 by simpa [Q,h] using hz i).ge
    · exact (hs i _ h).le
  have h2 : Q (mark 2) = 0 := hz 2
  have h4z : Q (mark 4) = 0 := by simpa [Q,h4] using hz 4
  have h5z : Q (mark 5) = 0 := by simpa [Q,h5] using hz 5
  have e01 : mark 0 + mark 1 = mark 2 := by ext i; fin_cases i <;> norm_num [mark]
  have e13 : mark 1 + mark 3 = mark 5 := by ext i; fin_cases i <;> norm_num [mark]
  have e30 : mark 3 + mark 0 = mark 4 := by ext i; fin_cases i <;> norm_num [mark]
  have e23 : mark 2 + mark 3 = mark 6 := by ext i; fin_cases i <;> norm_num [mark]
  have identity := Q.map_add_add_add_map (mark 0) (mark 1) (mark 3)
  rw [e01,e13,e30,e23,h2,h4z,h5z] at identity
  rcases hother with hx | hy
  · have hx' : 0 < Q (mark 0) := hs 0 _ hx
    linarith [nonneg 1, nonneg 3, nonneg 6]
  · have hy' : 0 < Q (mark 1) := hs 1 _ hy
    linarith [nonneg 0, nonneg 3, nonneg 6]

#print axioms missing_fano_triple
#print axioms noLine_of_no_projective_line
#print axioms separated_conics_exclude
end Erdos101NonFanoConics
