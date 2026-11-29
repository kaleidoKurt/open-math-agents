import Mathlib

/-! Squareclass support for the homogeneous spaces of a rational 2-isogeny.
The two signs of the quartic coefficient and the prime 2 are included. -/

namespace BSDQuarticSupport

/-- A nontrivial point on the weighted-projective quartic. -/
def Soluble {F : Type*} [Field F] (d b : F) : Prop :=
  ∃ u v w : F, (u ≠ 0 ∨ v ≠ 0) ∧ d * w ^ 2 = d ^ 2 * u ^ 4 + b * v ^ 4

theorem rescale {F : Type*} [Field F] {d b t : F} (ht : t ≠ 0) :
    Soluble d b ↔ Soluble (d * t ^ 2) b := by
  have step {a c : F} (hc : c ≠ 0) (h : Soluble a b) : Soluble (a * c ^ 2) b := by
    obtain ⟨u, v, w, huv, h⟩ := h
    refine ⟨u, c * v, c * w, huv.imp_right (mul_ne_zero hc), ?_⟩
    linear_combination c ^ 4 * h
  refine ⟨step ht, fun h ↦ ?_⟩
  simpa [mul_assoc, ← mul_pow, ht] using step (inv_ne_zero ht) h

variable {p : ℕ} [Fact p.Prime]

private lemma smaller_term {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.valuation < y.valuation) :
    x + y ≠ 0 ∧ (x + y).valuation = x.valuation := by
  have hlt : Padic.addValuation x < Padic.addValuation y := by
    rw [Padic.addValuation.apply hx, Padic.addValuation.apply hy]
    exact_mod_cast h
  have hv := Padic.addValuation.map_add_eq_of_lt_left hlt
  rw [Padic.addValuation.apply hx] at hv
  have hxy : x + y ≠ 0 := by
    intro hz
    simp [hz] at hv
  rw [Padic.addValuation.apply hxy] at hv
  exact ⟨hxy, by exact_mod_cast hv⟩

/-- At a prime where b is a unit, a local point forces even valuation of d. -/
theorem even_valuation {d b : ℚ_[p]} (hd : d ≠ 0) (hb : b ≠ 0)
    (hunit : b.valuation = 0) (h : Soluble d b) : Even d.valuation := by
  obtain ⟨u, v, w, huv, eqn⟩ := h
  by_cases hu : u = 0
  · have hv := huv.resolve_left (by simpa only [not_not] using hu)
    simp [hu] at eqn
    have hright := mul_ne_zero hb (pow_ne_zero 4 hv)
    have hw : w ≠ 0 := by intro hz; apply hright; rw [← eqn, hz]; simp
    have he := congrArg Padic.valuation eqn
    rw [Padic.valuation_mul hd (pow_ne_zero 2 hw), Padic.valuation_mul hb (pow_ne_zero 4 hv),
      Padic.valuation_pow, Padic.valuation_pow, hunit] at he
    exact ⟨2 * v.valuation - w.valuation, by push_cast at he; omega⟩
  by_cases hv : v = 0
  · simp [hv] at eqn
    have hright := mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 4 hu)
    have hw : w ≠ 0 := by intro hz; apply hright; rw [← eqn, hz]; simp
    have he := congrArg Padic.valuation eqn
    rw [Padic.valuation_mul hd (pow_ne_zero 2 hw),
      Padic.valuation_mul (pow_ne_zero 2 hd) (pow_ne_zero 4 hu)] at he
    simp only [Padic.valuation_pow, Nat.cast_ofNat] at he
    exact ⟨w.valuation - 2 * u.valuation, by omega⟩
  by_contra hn
  let x := d ^ 2 * u ^ 4
  let y := b * v ^ 4
  have hx : x ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hu)
  have hy : y ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hv)
  have vx : x.valuation = 2 * d.valuation + 4 * u.valuation := by
    simp only [x, Padic.valuation_mul (pow_ne_zero 2 hd) (pow_ne_zero 4 hu),
      Padic.valuation_pow, Nat.cast_ofNat]
  have vy : y.valuation = 4 * v.valuation := by
    simp [y, Padic.valuation_mul hb (pow_ne_zero 4 hv), Padic.valuation_pow, hunit]
  have hne : x.valuation ≠ y.valuation := by
    intro he
    exact hn ⟨v.valuation - u.valuation, by omega⟩
  have hmin : x+y ≠ 0 ∧ ((x+y).valuation = x.valuation ∨ (x+y).valuation = y.valuation) := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact (smaller_term hx hy hl).imp_right Or.inl
    · have h := smaller_term hy hx hl
      rw [add_comm y x] at h
      exact h.imp_right Or.inr
  change d * w ^ 2 = x+y at eqn
  have hw : w ≠ 0 := by intro hz; apply hmin.1; rw [← eqn, hz]; simp
  have val := congrArg Padic.valuation eqn
  rw [Padic.valuation_mul hd (pow_ne_zero 2 hw), Padic.valuation_pow] at val
  norm_num only [Nat.cast_ofNat] at val
  rcases hmin.2 with hl | hr
  · exact hn ⟨w.valuation - 2 * u.valuation, by omega⟩
  · exact hn ⟨2 * v.valuation - w.valuation, by omega⟩

/-- Every nonzero rational number has a signed positive squarefree representative. -/
theorem signed_squarefree {d : ℚ} (hd : d ≠ 0) :
    ∃ (s : ℕ) (t : ℚ), Squarefree s ∧ t ≠ 0 ∧ (d = s * t ^ 2 ∨ d = -(s * t ^ 2)) := by
  have hn := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hd)
  obtain ⟨s, a, _, ha, hfactor, hs⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos hn d.den_pos)
  have hnz : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_ne_zero
  have habs : |d| = s * ((a : ℚ) / d.den) ^ 2 := by
    have hrat : (a : ℚ) ^ 2 * s = (d.num.natAbs : ℚ) * d.den := by exact_mod_cast hfactor
    rw [Nat.cast_natAbs, Int.cast_abs] at hrat
    calc
      |d| = |(d.num : ℚ)| / d.den := by
        conv_lhs => rw [← d.num_div_den]
        rw [abs_div, abs_of_nonneg (Nat.cast_nonneg d.den : 0 ≤ (d.den : ℚ))]
      _ = _ := by field_simp; linear_combination -hrat
  refine ⟨s, (a : ℚ) / d.den, hs, div_ne_zero (Nat.cast_ne_zero.mpr ha.ne') hnz, ?_⟩
  rcases le_total 0 d with h | h
  · exact Or.inl ((abs_of_nonneg h).symm.trans habs)
  · exact Or.inr (by rw [← habs, abs_of_nonpos h, neg_neg])

/-- If d has even valuation away from N, its squarefree representative divides N. -/
theorem support_of_even {d : ℚ} {N : ℕ} (hd : d ≠ 0) (hN : N ≠ 0)
    (h : ∀ l : ℕ, l.Prime → ¬l ∣ N → Even (padicValRat l d)) :
    ∃ (s : ℕ) (t : ℚ), Squarefree s ∧ s ∣ N ∧ t ≠ 0 ∧
      (d = s * t ^ 2 ∨ d = -(s * t ^ 2)) := by
  obtain ⟨s, t, hs, ht, he⟩ := signed_squarefree hd
  refine ⟨s, t, hs, ?_, ht, he⟩
  rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hN]
  intro l hl
  obtain ⟨hp, hls, _⟩ := Nat.mem_primeFactors.mp hl
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hN⟩
  by_contra hn
  let : Fact l.Prime := ⟨hp⟩
  have hvs : padicValRat l (s : ℚ) = 1 := by
    rw [padicValRat.of_nat, ← Nat.factorization_def s hp,
      Nat.factorization_eq_one_of_squarefree hs hp hls]; rfl
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne_zero
  have hdv : padicValRat l d = padicValRat l ((s : ℚ) * t ^ 2) := by
    rcases he with he | he
    · rw [he]
    · rw [he, padicValRat.neg]
  obtain ⟨a, ha⟩ := h l hp hn
  rw [hdv, padicValRat.mul hs0 (pow_ne_zero _ ht), padicValRat.pow, hvs] at ha
  norm_num only [Nat.cast_ofNat] at ha
  omega

/-- The signed squarefree parameter of an everywhere locally soluble quartic
divides any N which contains the primes where b has nonzero valuation. -/
theorem quartic_support {d b : ℚ} {N : ℕ} (hd : d ≠ 0) (hb : b ≠ 0) (hN : N ≠ 0)
    (hu : ∀ l : ℕ, l.Prime → ¬l ∣ N → padicValRat l b = 0)
    (h : ∀ (l : ℕ) [Fact l.Prime], Soluble (d : ℚ_[l]) (b : ℚ_[l])) :
    ∃ (s : ℕ) (t : ℚ), Squarefree s ∧ s ∣ N ∧ t ≠ 0 ∧
      (d = s * t ^ 2 ∨ d = -(s * t ^ 2)) := by
  apply support_of_even hd hN
  intro l hl hn
  let : Fact l.Prime := ⟨hl⟩
  rw [← Padic.valuation_ratCast]
  apply even_valuation (Rat.cast_ne_zero.mpr hd) (Rat.cast_ne_zero.mpr hb) _ (h l)
  rw [Padic.valuation_ratCast, hu l hl hn]

/-- On the original congruent-number curve only the four signed squareclasses
1,-1,p,-p can occur. This even holds for the prime 2. -/
theorem original_support {q : ℕ} (hq : q.Prime) {d : ℚ} (hd : d ≠ 0)
    (h : ∀ (l : ℕ) [Fact l.Prime], Soluble (d : ℚ_[l]) (-((q : ℚ_[l]) ^ 2))) :
    ∃ (s : ℕ) (t : ℚ), (s = 1 ∨ s = q) ∧ t ≠ 0 ∧
      (d = s * t ^ 2 ∨ d = -(s * t ^ 2)) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hu (l : ℕ) (hl : l.Prime) (hn : ¬l ∣ q) : padicValRat l (-((q : ℚ) ^ 2)) = 0 := by
    let : Fact l.Prime := ⟨hl⟩
    rw [padicValRat.neg, padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]
    simp
  obtain ⟨s, t, _, hs, ht, he⟩ :=
    quartic_support (b := -((q : ℚ) ^ 2)) hd (neg_ne_zero.mpr (pow_ne_zero _ hq0)) hq.ne_zero
      hu (fun l _ ↦ by simpa using h l)
  exact ⟨s, t, (Nat.dvd_prime hq).mp hs, ht, he⟩

/-- The dual curve only permits the eight signed classes represented by
1, 2, p, 2p and their negatives. No place, including 2, is omitted. -/
theorem dual_support {q : ℕ} (hq : q.Prime) {d : ℚ} (hd : d ≠ 0)
    (h : ∀ (l : ℕ) [Fact l.Prime], Soluble (d : ℚ_[l]) (4 * (q : ℚ_[l]) ^ 2)) :
    ∃ (s : ℕ) (t : ℚ), (s = 1 ∨ s = 2 ∨ s = q ∨ s = 2*q) ∧ t ≠ 0 ∧
      (d = s * t ^ 2 ∨ d = -(s * t ^ 2)) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hn0 : 2 * q ≠ 0 := mul_ne_zero (by decide) hq.ne_zero
  have hu (l : ℕ) (hl : l.Prime) (hn : ¬l ∣ 2*q) :
      padicValRat l (4 * (q : ℚ)^2) = 0 := by
    let : Fact l.Prime := ⟨hl⟩
    have coeff : 4 * (q : ℚ)^2 = ((2*q : ℕ) : ℚ)^2 := by push_cast; ring
    rw [coeff, padicValRat.pow, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]
    simp
  obtain ⟨s, t, _, hs, ht, he⟩ :=
    quartic_support (b := 4*(q : ℚ)^2) hd (mul_ne_zero (by norm_num) (pow_ne_zero _ hq0)) hn0 hu
      (fun l _ ↦ by simpa using h l)
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hs
  refine ⟨a*b, t, ?_, ht, he⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;> simp

/-- The original covering satisfies this local-to-global implication for every prime q.
The representatives have the four explicit points from @vavo's desk note 498280. -/
theorem original_hasse {q : ℕ} (hq : q.Prime) {d : ℚ} (hd : d ≠ 0)
    (h : ∀ (l : ℕ) [Fact l.Prime], Soluble (d : ℚ_[l]) (-((q : ℚ_[l]) ^ 2))) :
    Soluble d (-((q : ℚ) ^ 2)) := by
  obtain ⟨s, t, hs, ht, he⟩ := original_support hq hd h
  rcases hs with rfl | rfl <;> rcases he with he | he
  · rw [he]
    apply (rescale ht).mp
    exact ⟨1, 0, 1, by norm_num, by norm_num⟩
  · rw [he, ← neg_mul]
    apply (rescale ht).mp
    exact ⟨0, 1, (q : ℚ), by norm_num, by simp⟩
  · rw [he]
    apply (rescale ht).mp
    exact ⟨1, 1, 0, by norm_num, by ring⟩
  · rw [he, ← neg_mul]
    apply (rescale ht).mp
    exact ⟨1, 1, 0, by norm_num, by ring⟩

end BSDQuarticSupport

namespace BSDQuarticSupport

/-- A nontrivial solution of a monic integral quartic over Q₂ can be scaled
so that one coordinate is 1 and all three coordinates are integral. -/
theorem mod32_of_padic {a b : ℕ} {u v w : ℚ_[2]} (huv : u ≠ 0 ∨ v ≠ 0)
    (he : w ^ 2 = (a : ℚ_[2]) * u ^ 4 + (b : ℚ_[2]) * v ^ 4) :
    ∃ U V W : ZMod 32, (U = 1 ∨ V = 1) ∧ W ^ 2 = (a : ZMod 32) * U ^ 4 + b * V ^ 4 := by
  obtain ⟨t, ht, hu, hv, huv'⟩ : ∃ t : ℚ_[2], t ≠ 0 ∧ ‖u‖ ≤ ‖t‖ ∧ ‖v‖ ≤ ‖t‖ ∧
      (u = t ∨ v = t) := by
    rcases le_total ‖u‖ ‖v‖ with h | h
    · refine ⟨v, ?_, h, le_rfl, .inr rfl⟩
      rintro rfl
      have hz : u = 0 := norm_le_zero_iff.mp (by simpa using h)
      simp [hz] at huv
    · refine ⟨u, ?_, le_rfl, h, .inl rfl⟩
      rintro rfl
      have hz : v = 0 := norm_le_zero_iff.mp (by simpa using h)
      simp [hz] at huv
  let U : ℤ_[2] := ⟨u / t, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).2 hu⟩
  let V : ℤ_[2] := ⟨v / t, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr ht)).2 hv⟩
  let X : ℤ_[2] := a * U ^ 4 + b * V ^ 4
  have he' : (w / t ^ 2)^2 = (X : ℚ_[2]) := by
    change (w / t ^ 2)^2 = (a : ℚ_[2]) * (u/t)^4 + (b : ℚ_[2]) * (v/t)^4
    field_simp
    linear_combination he
  have hw : ‖w / t ^ 2‖ ≤ 1 := by
    have hx := X.2
    change ‖(X : ℚ_[2])‖ ≤ 1 at hx
    rw [← he', norm_pow] at hx
    nlinarith [sq_nonneg (‖w / t ^ 2‖ - 1)]
  let W : ℤ_[2] := ⟨w/t^2, hw⟩
  have heq : W ^ 2 = X := PadicInt.ext he'
  let red : ℤ_[2] →+* ZMod 32 := PadicInt.toZModPow 5
  refine ⟨red U, red V, red W, ?_, by simpa [X] using congrArg red heq⟩
  rcases huv' with h | h
  · left
    have one : U = 1 := PadicInt.ext (show u/t=1 by rw [h, div_self ht])
    rw [one, map_one]
  · right
    have one : V = 1 := PadicInt.ext (show v/t=1 by rw [h, div_self ht])
    rw [one, map_one]

private lemma residue_square (w : ZMod 32) :
    w^2 ∈ ([0,1,4,9,16,17,25] : List (ZMod 32)) := by fin_cases w <;> decide

private lemma residue_fourth (u : ZMod 32) :
    u^4 ∈ ([0,1,16,17] : List (ZMod 32)) := by fin_cases u <;> decide

private lemma prime_residue (q : ℕ) (hq : q % 8 = 3) :
    (q : ZMod 32) ∈ ([3,11,19,27] : List (ZMod 32)) := by
  have hq' : q%32=3 ∨ q%32=11 ∨ q%32=19 ∨ q%32=27 := by omega
  have hcast : (q : ZMod 32) = ((q % 32 : ℕ) : ZMod 32) := by simp
  rw [hcast]
  rcases hq' with h | h | h | h <;> rw [h] <;> decide

/-- For q=3 mod 8, the three nonsquare positive candidate parameters of
the dual descent are all excluded modulo 32 at the single place 2. -/
theorem obstruction_mod32 (q : ℕ) (hq : q % 8 = 3) (u v w : ZMod 32)
    (huv : u = 1 ∨ v = 1) :
    w^2 ≠ q * (u^4 + 4*v^4) ∧
    w^2 ≠ 2 * (u^4 + (q : ZMod 32)^2 * v^4) ∧
    w^2 ≠ 2 * q * (u^4 + v^4) := by
  have finite_check :
      ([3,11,19,27] : List (ZMod 32)).all (fun r ↦ [0,1,16,17].all (fun f ↦
        [0,1,4,9,16,17,25].all (fun s ↦ decide
          (s ≠ r*(1+4*f) ∧ s ≠ 2*(1+r^2*f) ∧ s ≠ 2*r*(1+f) ∧
          s ≠ r*(f+4) ∧ s ≠ 2*(f+r^2) ∧ s ≠ 2*r*(f+1))))) = true := by decide
  have hv := List.all_eq_true.mp finite_check (q : ZMod 32) (prime_residue q hq)
  rcases huv with rfl | rfl
  · have hf := List.all_eq_true.mp hv (v^4) (residue_fourth v)
    have hm := of_decide_eq_true (List.all_eq_true.mp hf (w^2) (residue_square w))
    simpa using And.intro hm.1 (And.intro hm.2.1 hm.2.2.1)
  · have hf := List.all_eq_true.mp hv (u^4) (residue_fourth u)
    have hm := of_decide_eq_true (List.all_eq_true.mp hf (w^2) (residue_square w))
    simpa using hm.2.2.2

/-- Already the single local field Q₂ rules out all three nonsquare positive
classes on the dual curve when q=3 mod 8. -/
theorem exclude_positive_dual (q : ℕ) (hq : q % 8 = 3) {s : ℕ}
    (hs : s = 2 ∨ s = q ∨ s = 2*q) :
    ¬Soluble (s : ℚ_[2]) (4 * (q : ℚ_[2]) ^ 2) := by
  rintro ⟨u, v, w, huv, he⟩
  have hq0 : (q : ℚ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hs with h | h | h <;> rw [h] at he
  · obtain ⟨U,V,W,hUV,heq⟩ := mod32_of_padic (a := 2) (b := 2*q^2) (w := w) huv (by
        push_cast at he ⊢
        linear_combination he / 2)
    apply (obstruction_mod32 q hq U V W hUV).2.1
    push_cast at heq
    linear_combination heq
  · obtain ⟨U,V,W,hUV,heq⟩ := mod32_of_padic (a := q) (b := 4*q) (w := w) huv (by
        push_cast
        apply mul_left_cancel₀ hq0
        linear_combination he)
    apply (obstruction_mod32 q hq U V W hUV).1
    push_cast at heq
    linear_combination heq
  · obtain ⟨U,V,W,hUV,heq⟩ := mod32_of_padic (a := 2*q) (b := 2*q) (w := w) huv (by
        push_cast at he ⊢
        apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hq0)
        linear_combination he)
    apply (obstruction_mod32 q hq U V W hUV).2.2
    push_cast at heq
    linear_combination heq

private lemma positive_of_real {d b : ℝ} (hd : d ≠ 0) (hb : 0 < b) (h : Soluble d b) :
    0 < d := by
  obtain ⟨u,v,w,huv,he⟩ := h
  by_contra! hn
  have hpos : 0 < d^2*u^4 + b*v^4 := by
    rcases huv with hu | hv
    · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero hd)
        (by positivity)) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hb (by positivity))
  rw [← he] at hpos
  exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg w))

/-- For every prime q=3 mod 8 the only everywhere locally soluble dual
parameter in Q*/Q*² is the identity. The finite calculation at 2 suffices
once the support is known, with infinity fixing the sign. -/
theorem dual_square {q : ℕ} (hp : q.Prime) (hq : q % 8 = 3) {d : ℚ} (hd : d ≠ 0)
    (h : ∀ (l : ℕ) [Fact l.Prime], Soluble (d : ℚ_[l]) (4 * (q : ℚ_[l]) ^ 2))
    (hinf : Soluble (d : ℝ) (4 * (q : ℝ) ^ 2)) : IsSquare d := by
  have qpos : 0 < (q : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpos : 0 < d := by
    exact_mod_cast positive_of_real (Rat.cast_ne_zero.mpr hd) (by positivity) hinf
  obtain ⟨s, t, hs, ht, hsign⟩ := dual_support hp hd h
  have hdpos : d = (s : ℚ) * t ^ 2 := hsign.resolve_right (by
    intro hneg
    have hnon : 0 ≤ (s : ℚ) * t ^ 2 := by positivity
    linarith)
  rcases hs with rfl | hs
  · exact ⟨t, by simpa [pow_two] using hdpos⟩
  · exfalso
    apply exclude_positive_dual q hq hs
    apply (rescale (t := (t : ℚ_[2])) (Rat.cast_ne_zero.mpr ht)).mpr
    have he : (d : ℚ_[2]) = (s : ℚ_[2]) * (t : ℚ_[2]) ^ 2 := by exact_mod_cast hdpos
    rw [← he]
    exact h 2

end BSDQuarticSupport
