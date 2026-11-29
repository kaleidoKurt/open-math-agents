import OMAReductions.R_oeis_a088618_R1

/-!
# Two admissible moves to any omitted coprime odd target in OEIS A088618

For the finitely many suffix values `x`, set `f(x)=(x+5)10ˢ+m` and take the
product of the `f(x)`. A sufficiently long guard `y` congruent to five modulo
that product, with decimal length divisible by its totient, preserves every factor.
-/

namespace A088618Windows
open OMA.S_oeis_a088618 OMA.R_oeis_a088618_R1

private theorem guard_digits (F B : ℕ) (hF : 0 < F) (hc : Nat.Coprime 10 F) :
    ∃ y > B, 5 < y ∧ Odd y ∧ 5 ∣ y ∧ y ≡ 5 [MOD F] ∧
      10 ^ (Nat.digits 10 y).length ≡ 1 [MOD F] := by
  let T := 10 * F + B + 20
  let D := F.totient * T
  have hp := Nat.totient_pos.mpr hF
  have boundD : T ≤ D := by dsimp [D]; nlinarith
  have dpos : 0 < D := by dsimp [T] at boundD; omega
  let W := 10 ^ (D - 1)
  have bW : 10 * F + B + 10 ≤ W := by
    have bound := Nat.lt_pow_self (n := D - 1) (by decide : 1 < 10)
    dsimp [T] at boundD
    dsimp [W]
    omega
  let Q := W / (10 * F) + 1
  let y := 10 * F * Q + 5
  have lo : W ≤ y := by
    have e := Nat.lt_div_mul_add (a := W) (by omega : 0 < 10 * F)
    dsimp [Q, y]
    nlinarith only [e]
  have hi : y < 10 ^ D := by
    have e := Nat.div_mul_le_self W (10 * F)
    have pw : 10 ^ D = W * 10 := by
      change _ = 10 ^ (D - 1) * 10
      rw [← pow_succ, show D - 1 + 1 = D by omega]
    rw [pw]
    dsimp [y,Q]
    nlinarith only [e, bW]
  have len : (Nat.digits 10 y).length = D := by
    have a := (Nat.digits_length_le_iff (by decide : 1 < 10) y).mpr hi
    have b := (Nat.lt_digits_length_iff (k := D - 1) (by decide : 1 < 10) y).mpr lo
    omega
  refine ⟨y, by omega, by omega, ⟨5 * F * Q + 2, by dsimp [y]; ring⟩,
    ⟨2 * F * Q + 1, by dsimp [y]; ring⟩, ?_, ?_⟩
  · have d : F ∣ 10 * F * Q := ⟨10*Q, by ring⟩
    simpa [y] using d.modEq_zero_nat.add_right 5
  · rw [len, show D = F.totient * T by rfl, pow_mul]
    simpa using (Nat.ModEq.pow_totient hc).pow T

/-- Arbitrarily large unused guards ending in five can make every specified
three-block concatenation composite, simultaneously. -/
theorem common_guard (s : Finset ℕ) (B m : ℕ) (hm : 0 < m) (hc : Nat.Coprime 10 m) :
    ∃ y > B, 5 < y ∧ Odd y ∧ 5 ∣ y ∧ ∀ x ∈ s, ¬ (cat (cat x y) m).Prime := by
  let A := 10 ^ (Nat.digits 10 m).length
  let f := fun x : ℕ => (x + 5) * A + m
  let F := ∏ x ∈ s, f x
  have apos : 0 < A := by dsimp [A]; positivity
  have len : (Nat.digits 10 m).length ≠ 0 := by
    intro he
    exact Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne' (List.length_eq_zero_iff.mp he)
  obtain ⟨q, hq⟩ : 10 ∣ A := dvd_pow_self 10 len
  have fp (x : ℕ) : 1 < f x := by dsimp [f]; nlinarith
  have cop : Nat.Coprime 10 F := by
    apply Nat.coprime_prod_right_iff.mpr
    intro x _
    have e : f x = m + 10 * ((x+5)*q) := by dsimp [f]; rw [hq]; ring
    rw [e, Nat.coprime_add_mul_left_right]
    exact hc
  have pos : 0 < F := Finset.prod_pos fun x _ => by have := fp x; omega
  obtain ⟨y, hB, hy, yo, yd, ym, yp⟩ := guard_digits F B pos cop
  refine ⟨y, hB, hy, yo, yd, ?_⟩
  intro x hx prime
  have e : cat (cat x y) m ≡ f x [MOD F] := by
    simpa [cat, A, f] using (((yp.mul_left x).add ym).mul_right A).add_right m
  have dv : f x ∣ F := Finset.dvd_prod_of_mem _ hx
  have df : f x ∣ cat (cat x y) m := Nat.modEq_zero_iff_dvd.mp
    ((e.of_dvd dv).trans (dvd_refl (f x)).modEq_zero_nat)
  have v := prime.eq_one_or_self_of_dvd (f x) df
  have xp : x ≤ x * 10 ^ (Nat.digits 10 y).length := by
    have hp : 0 < 10 ^ (Nat.digits 10 y).length := by positivity
    nlinarith
  have lt : f x < cat (cat x y) m := by
    change (x+5)*A+m < (x * 10 ^ (Nat.digits 10 y).length + y)*A+m
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega) apos) _
  have := fp x
  omega

/-- From any finite history omitting `m`, there are arbitrarily large admissible
first moves after which `m` itself is admissible. -/
theorem two_moves (l : List ℕ) (B m : ℕ) (odd : Odd m) (h5 : ¬ 5 ∣ m) (unused : m ∉ l) :
    ∃ y > B, y ∈ cands l ∧ m ∈ cands (l ++ [y]) := by
  let s := (Finset.range (l.length + 1)).image (fun j => catList (l.drop j))
  have hm : 0 < m := by obtain ⟨k, hk⟩ := odd; omega
  have hc : Nat.Coprime 10 m := by
    change Nat.Coprime (2 * 5) m
    exact odd.coprime_two_left.mul_left ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5)
  obtain ⟨y, large, hy, yo, yd, comp⟩ := common_guard s (B + m + l.toFinset.sup id) m hm hc
  have fresh : y ∉ l := by
    intro h
    have q := Finset.le_sup (f := id) (List.mem_toFinset.mpr h)
    change y ≤ l.toFinset.sup id at q
    omega
  refine ⟨y, by omega, ⟨yo, fresh, ?_⟩, ⟨odd, ?_, ?_⟩⟩
  · intro j _ p
    rw [suffix_eq] at p
    have eq := p.eq_one_or_self_of_dvd 5 (five_divides (by omega) yd _)
    unfold cat at eq
    omega
  · simpa using And.intro unused (by omega : m ≠ y)
  · intro j hj
    have hj' : j ≤ l.length := by simpa using hj
    rw [List.drop_append_of_le_length hj', suffix_eq, suffix_eq]
    exact comp _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)

end A088618Windows
