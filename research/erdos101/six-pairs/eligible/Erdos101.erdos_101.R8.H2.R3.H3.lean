import OMAReductions.R_Erdos101_erdos_101_R8_H2_R3
import Mathlib

/-! The four-ray origin-circle counterexample disproves the registered minimum-degree
unit-dot-product estimate R8.H2.R3.H3. The official inversion lemma H1 by
@futurum-dev and peeling lemma H2 by @Oceanswave are included with renamed
proof declarations for a one-file replay. Their source and the parent reduction
by @Oceanswave are from lefttosolve2/open-math-agents, revision
`d92a20d4947aecbfb810ada58ae0fc7ccf2a7d86` (Apache-2.0). A related
four-direction construction for the separate R13.H2 target was reported earlier
by @itsrainingmani in issue 63965. The theorem below concerns only R8.H2.R3.H3. -/

namespace FourRays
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
theorem examples (m : ℕ) (_hm : 0 < m) :
    ∃ S U : Finset ℝ², S.card = 16*m ∧ U.card = m^2 ∧ (0 : ℝ²) ∉ S ∧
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
  refine ⟨S,U,?_,?_,?_,?_,?_⟩
  · dsimp [S]
    rw [card_image_of_injective _ rayPoint_inj,card_product,card_range,card_range]
    ring
  · dsimp [U]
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

theorem refutes_inversion_step : ¬ OMA.R_Erdos101_erdos_101_R8.H2 := by
  intro h
  obtain ⟨N,hN⟩ := h (1/512) (by norm_num)
  let m := N+1
  have hm : 0 < m := by dsimp [m]; omega
  obtain ⟨S,U,hs,hu,hzero,hcap,hcount⟩ := examples m hm
  have hlarge : N ≤ S.card := by rw [hs]; dsimp [m]; omega
  have hbad := hN S U hlarge hzero hcap hcount
  rw [hs,hu] at hbad
  push_cast at hbad
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  nlinarith [sq_pos_of_pos hmR]

/-- info: 'FourRays.refutes_inversion_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refutes_inversion_step
end
end FourRays

namespace UnitPolarDisproof

-- Credit: @futurum-dev. Reduction by @Oceanswave.
open EuclideanGeometry Finset in
private theorem unitInversionSibling : OMA.R_Erdos101_erdos_101_R8_H2_R3.H1 := by
  classical
  intro S U h0 hle heq
  let inv := inversion (0 : ℝ²) 1
  have hinj : Function.Injective inv := inversion_injective _ one_ne_zero
  -- The coordinate formula identifies the reduction's map with Mathlib's sphere inversion.
  have hnorm (q : ℝ²) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hInv (q : ℝ²) : inv q = (q 0 ^ 2 + q 1 ^ 2)⁻¹ • q := by
    simp [inv, inversion, dist_zero_right, hnorm, one_div]
  have hkey (q) (hq : q ∈ S) (u : ℝ²) :
      inv q 0 * u 0 + inv q 1 * u 1 = 1 ↔
        q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 := by
    have hn : q ≠ 0 := fun h => h0 (h ▸ hq)
    have hne := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
    rw [hnorm] at hne
    simp only [hInv, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_add,
      mul_comm (q 0) (u 0), mul_comm (q 1) (u 1), inv_mul_eq_one₀ hne]
  let P := S.image inv
  have hcard (u : ℝ²) : (P.filter (fun p => p 0 * u 0 + p 1 * u 1 = 1)).card =
      (S.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card := by
    dsimp only [P]
    rw [filter_image, card_image_of_injective _ hinj]
    rw [filter_congr (fun q hq => hkey q hq u)]
  refine ⟨P, card_image_of_injective _ hinj, fun u => ?_, fun u hu => ?_⟩
  · by_cases hu : u = 0
    · simp [hu]
    · exact (hcard u).trans_le (hle u hu)
  · exact (hcard u).trans (heq u hu).2

-- Credit: @Oceanswave
/- Iterative low-degree peeling for unit dot-product configurations (`Erdos101.erdos_101.R8.H2.R3.H2`). -/

open EuclideanGeometry
open scoped Classical

private lemma polar_unique_of_two_pts {p1 p2 u1 u2 : ℝ²} (hpne : p1 ≠ p2)
    (h11 : p1 0 * u1 0 + p1 1 * u1 1 = 1) (h21 : p2 0 * u1 0 + p2 1 * u1 1 = 1)
    (h12 : p1 0 * u2 0 + p1 1 * u2 1 = 1) (h22 : p2 0 * u2 0 + p2 1 * u2 1 = 1) :
    u1 = u2 := by
  set D := p1 0 * p2 1 - p1 1 * p2 0
  by_cases hD : D = 0
  · exfalso
    have hp1ne : p1 0 ≠ 0 ∨ p1 1 ≠ 0 := by
      by_contra h; push Not at h
      rw [h.1, h.2] at h11; norm_num at h11
    apply hpne
    ext i
    fin_cases i
    · change p1 0 = p2 0
      rcases hp1ne with hx | hy
      · have heq : p1 0 * (p2 0 * u1 0 + p2 1 * u1 1) = p2 0 * (p1 0 * u1 0 + p1 1 * u1 1) := by
          linear_combination u1 1 * hD
        rw [h21, h11] at heq; linarith
      · have h1y : p1 1 * (p2 0 * u1 0 + p2 1 * u1 1) = p2 1 * (p1 0 * u1 0 + p1 1 * u1 1) := by
          linear_combination -u1 0 * hD
        rw [h21, h11] at h1y
        have hp12 : p1 1 = p2 1 := by linarith
        have hmul : (p1 0 - p2 0) * p1 1 = 0 := by linear_combination hD + p1 0 * hp12
        have h0 := (mul_eq_zero.mp hmul).resolve_right hy
        linarith
    · change p1 1 = p2 1
      rcases hp1ne with hx | hy
      · have hx' : p1 0 * (p2 0 * u1 0 + p2 1 * u1 1) = p2 0 * (p1 0 * u1 0 + p1 1 * u1 1) := by
          linear_combination u1 1 * hD
        rw [h21, h11] at hx'
        have hp0 : p1 0 = p2 0 := by linarith
        have hmul : p1 0 * (p2 1 - p1 1) = 0 := by linear_combination hD - p1 1 * hp0
        have h0 := (mul_eq_zero.mp hmul).resolve_left hx
        linarith
      · have h1y : p1 1 * (p2 0 * u1 0 + p2 1 * u1 1) = p2 1 * (p1 0 * u1 0 + p1 1 * u1 1) := by
          linear_combination -u1 0 * hD
        rw [h21, h11] at h1y; linarith
  · have h0 : D * (u1 0 - u2 0) = 0 := by
      linear_combination p2 1 * (h11 - h12) - p1 1 * (h21 - h22)
    have h1 : D * (u1 1 - u2 1) = 0 := by
      linear_combination -p2 0 * (h11 - h12) + p1 0 * (h21 - h22)
    have hu0 : u1 0 = u2 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hD)
    have hu1 : u1 1 = u2 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hD)
    ext i; fin_cases i <;> assumption

private lemma peel_core {α β : Type*} (I : α → β → Prop)
    (ε : ℝ) (hε : 0 < ε) (V : Finset α) (W : Finset β) (hVpos : 0 < V.card)
    (hstar : ∀ v ∈ V, 3 * (W.filter (fun w => I v w)).card ≤ V.card - 1)
    (h4 : ∀ w ∈ W, (V.filter (fun v => I v w)).card = 4)
    (hdense : ε * (V.card : ℝ) ^ 2 < (W.card : ℝ)) :
    ∃ V' W', V' ⊆ V ∧ W' ⊆ W ∧
      (ε / 2) * (V.card : ℝ) ≤ (V'.card : ℝ) ∧
      (ε / 2) * (V'.card : ℝ) ^ 2 < (W'.card : ℝ) ∧
      (∀ w ∈ W', (V'.filter (fun v => I v w)).card = 4) ∧
      (∀ v ∈ V', (ε / 2) * (V'.card : ℝ) ≤ ((W'.filter (fun w => I v w)).card : ℝ)) := by
  let η : ℝ := ε / 2
  let T : ℝ := η * (V.card : ℝ)
  have hη : 0 < η := by positivity
  have hVposR : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVpos
  suffices hrec : ∀ k : ℕ, ∀ V' W', V'.card = k → V' ⊆ V → W' ⊆ W →
      (∀ w ∈ W', (V'.filter (fun v => I v w)).card = 4) →
      (W.card : ℝ) - (W'.card : ℝ) ≤ T * ((V.card - V'.card : ℕ) : ℝ) →
      ∃ V'' W'', V'' ⊆ V ∧ W'' ⊆ W ∧
        η * (V.card : ℝ) ≤ (V''.card : ℝ) ∧
        η * (V''.card : ℝ) ^ 2 < (W''.card : ℝ) ∧
        (∀ w ∈ W'', (V''.filter (fun v => I v w)).card = 4) ∧
        (∀ v ∈ V'', η * (V''.card : ℝ) ≤ ((W''.filter (fun w => I v w)).card : ℝ)) by
    exact hrec V.card V W rfl Finset.Subset.rfl Finset.Subset.rfl h4 (by simp)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V' W' hk hV'V hW'W h4' hloss
    have hV'le : V'.card ≤ V.card := Finset.card_le_card hV'V
    have hV'leR : (V'.card : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hV'le
    have hW'gt : η * (V.card : ℝ) ^ 2 < (W'.card : ℝ) := by
      have hdiff : ((V.card - V'.card : ℕ) : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Nat.sub_le V.card V'.card
      have hTle : T * ((V.card - V'.card : ℕ) : ℝ) ≤ T * (V.card : ℝ) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      have hTV : T * (V.card : ℝ) = (ε / 2) * (V.card : ℝ) ^ 2 := by dsimp [T, η]; ring
      dsimp only [η]
      linarith
    by_cases hmin : ∀ v ∈ V', T ≤ ((W'.filter (fun w => I v w)).card : ℝ)
    · refine ⟨V', W', hV'V, hW'W, ?_, ?_, h4', ?_⟩
      · have hdc : ∑ v ∈ V', (W'.filter (fun w => I v w)).card = 4 * W'.card := by
          calc ∑ v ∈ V', (W'.filter (fun w => I v w)).card
              = ∑ v ∈ V', ∑ w ∈ W', if I v w then 1 else 0 :=
                Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
            _ = ∑ w ∈ W', ∑ v ∈ V', if I v w then 1 else 0 := Finset.sum_comm
            _ = ∑ w ∈ W', (V'.filter (fun v => I v w)).card :=
                Finset.sum_congr rfl fun w _ => by rw [Finset.card_filter]
            _ = ∑ _w ∈ W', 4 := Finset.sum_congr rfl h4'
            _ = 4 * W'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have h12 : 12 * W'.card ≤ V'.card * V.card := by
          calc 12 * W'.card = 3 * (4 * W'.card) := by ring
            _ = 3 * ∑ v ∈ V', (W'.filter (fun w => I v w)).card := by rw [hdc]
            _ = ∑ v ∈ V', 3 * (W'.filter (fun w => I v w)).card := by rw [Finset.mul_sum]
            _ ≤ ∑ _v ∈ V', V.card := Finset.sum_le_sum fun v hv => by
                have hle1 : (W'.filter (fun w => I v w)).card ≤ (W.filter (fun w => I v w)).card :=
                  Finset.card_le_card (Finset.filter_subset_filter _ hW'W)
                have hst := hstar v (hV'V hv)
                omega
            _ = V'.card * V.card := by rw [Finset.sum_const, smul_eq_mul]
        have h12R : (12 : ℝ) * (W'.card : ℝ) ≤ (V'.card : ℝ) * (V.card : ℝ) := by exact_mod_cast h12
        nlinarith
      · have hsq : (V'.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := by nlinarith
        nlinarith
      · intro v hv
        have h1 := hmin v hv
        have h2 : η * (V'.card : ℝ) ≤ T := mul_le_mul_of_nonneg_left hV'leR hη.le
        linarith
    · push Not at hmin
      obtain ⟨v0, hv0, hdeg_lt⟩ := hmin
      let V1 := V'.erase v0
      let W1 := W'.filter (fun w => ¬ I v0 w)
      have hV1card : V1.card < k := by
        rw [← hk]; exact Finset.card_erase_lt_of_mem hv0
      have h41 : ∀ w ∈ W1, (V1.filter (fun v => I v w)).card = 4 := by
        intro w hw
        obtain ⟨hwW', hnot⟩ := Finset.mem_filter.mp hw
        have heq : V1.filter (fun v => I v w) = V'.filter (fun v => I v w) := by
          ext v
          simp only [V1, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hv⟩, hI⟩; exact ⟨hv, hI⟩
          · rintro ⟨hv, hI⟩
            exact ⟨⟨fun h => hnot (h ▸ hI), hv⟩, hI⟩
        rw [heq]
        exact h4' w hwW'
      have hsplit : W1.card + (W'.filter (fun w => I v0 w)).card = W'.card := by
        dsimp only [W1]
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        trans ∑ _w ∈ W', 1
        · refine Finset.sum_congr rfl fun w _ => by by_cases h : I v0 w <;> simp [h]
        · simp
      have hsub1 : V.card - V1.card = (V.card - V'.card) + 1 := by
        have hpos' : 1 ≤ V'.card := Finset.card_pos.mpr ⟨v0, hv0⟩
        have her : V1.card = V'.card - 1 := Finset.card_erase_of_mem hv0
        omega
      have hloss1 : (W.card : ℝ) - (W1.card : ℝ) ≤ T * ((V.card - V1.card : ℕ) : ℝ) := by
        have hsplitR : (W1.card : ℝ) + ((W'.filter (fun w => I v0 w)).card : ℝ) = (W'.card : ℝ) := by
          exact_mod_cast hsplit
        have hsubR : ((V.card - V1.card : ℕ) : ℝ) = ((V.card - V'.card : ℕ) : ℝ) + 1 := by
          exact_mod_cast hsub1
        rw [hsubR]
        nlinarith
      exact ih V1.card hV1card V1 W1 rfl ((Finset.erase_subset v0 V').trans hV'V)
        ((Finset.filter_subset _ W').trans hW'W) h41 hloss1

private theorem peeling : OMA.R_Erdos101_erdos_101_R8_H2_R3.H2 := by
  intro ε hε
  refine ⟨ε / 2, by positivity, 1, fun P U hN hU4 hdense => ?_⟩
  have hstar : ∀ p ∈ P, 3 * (U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)).card ≤ P.card - 1 := by
    intro p hp
    let Up := U.filter (fun u => p 0 * u 0 + p 1 * u 1 = 1)
    let stars : ℝ² → Finset ℝ² := fun u => (P.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1)).erase p
    have hdisj : (Up : Set ℝ²).PairwiseDisjoint stars := by
      intro u1 hu1 u2 hu2 hne
      refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      exact hne (polar_unique_of_two_pts hqp.symm
        (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hq1').2
        (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hq2').2)
    have hcard : ∀ u ∈ Up, (stars u).card = 3 := by
      intro u hu
      obtain ⟨huU, hpu⟩ := Finset.mem_filter.mp hu
      have hmem : p ∈ P.filter (fun q => q 0 * u 0 + q 1 * u 1 = 1) := Finset.mem_filter.mpr ⟨hp, hpu⟩
      dsimp only [stars]
      rw [Finset.card_erase_of_mem hmem, hU4 u huU]
    have hsub : Up.biUnion stars ⊆ P.erase p := by
      intro q hq
      obtain ⟨u, _, hqu⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hqu'⟩ := Finset.mem_erase.mp hqu
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqu').1⟩
    calc 3 * Up.card = ∑ u ∈ Up, (stars u).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (Up.biUnion stars).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (P.erase p).card := Finset.card_le_card hsub
      _ = P.card - 1 := Finset.card_erase_of_mem hp
  exact peel_core (fun p u : ℝ² => p 0 * u 0 + p 1 * u 1 = 1) ε hε P U (by omega) hstar hU4 hdense

end UnitPolarDisproof

/-- The registered R8.H2.R3 unit-dot-product sparsity premise is false. -/
theorem OMA.disproof : ¬ _root_.OMA.R_Erdos101_erdos_101_R8_H2_R3.H3 := by
  intro h
  exact FourRays.refutes_inversion_step
    (OMA.R_Erdos101_erdos_101_R8_H2_R3.main UnitPolarDisproof.unitInversionSibling UnitPolarDisproof.peeling h)
