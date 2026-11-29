import Mathlib

/-!
# Consecutive-square XOR masks for OEIS A224241

The construction in OEIS A224515 motivates studying the inverse of the single
XOR map. Here a comparison of differences of squares gives an exact inverse
test modulo powers of two. The proof uses the signed reflection `x ↦ -x-1`
to deduce injectivity on the natural numbers.

Problem sources: https://oeis.org/A224241 and https://oeis.org/A224515.
-/

namespace A224241Inverse

private def sqN (x : ℤ) : ℕ := (x ^ 2).toNat

/-- Consecutive squares on either side of an integer step. -/
def mask (x : ℤ) : ℕ := sqN x ^^^ sqN (x + 1)

private theorem sqN_cast (x : ℤ) : (sqN x : ℤ) = x ^ 2 :=
  Int.toNat_of_nonneg (sq_nonneg x)

private theorem sqN_congr {x y : ℤ} {a b : ℕ}
    (hd : (2 : ℤ)^a ∣ y-x) (hs : (2 : ℤ)^b ∣ y+x) :
    sqN x ≡ sqN y [MOD 2^(a+b)] := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨s, hs⟩ := hs
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨d*s, ?_⟩
  push_cast
  rw [sqN_cast, sqN_cast, show y^2-x^2=(y-x)*(y+x) by ring, hd, hs, pow_add]
  ring

private theorem lift_dvd {x y : ℤ} {n : ℕ}
    (hp : 2 ∣ y-x) (hd : (2 : ℤ)^n ∣ y-x)
    (hm : mask x ≡ mask y [MOD 2^(n+2)]) : (2 : ℤ)^(n+1) ∣ y-x := by
  let m := 2^(n+2)
  change (sqN x ^^^ sqN (x+1)) % 2^(n+2) =
    (sqN y ^^^ sqN (y+1)) % 2^(n+2) at hm
  rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow] at hm
  have hd' : (2 : ℤ)^n ∣ (y+1)-(x+1) := by simpa using hd
  have both : sqN x ≡ sqN y [MOD m] ∧ sqN (x+1) ≡ sqN (y+1) [MOD m] := by
    by_cases h : 4 ∣ y+x
    · have e := sqN_congr (b:=2) hd (by norm_num; exact h)
      refine ⟨e, ?_⟩
      change sqN x % m = sqN y % m at e
      change sqN (x+1) % m = sqN (y+1) % m
      change (sqN x % m ^^^ sqN (x+1) % m) = _ at hm
      rw [e] at hm
      simpa [m, ← Nat.xor_assoc] using congrArg (fun t => sqN y % m ^^^ t) hm
    · have h' : (2:ℤ)^2 ∣ (y+1)+(x+1) := by norm_num; omega
      have e := sqN_congr hd' h'
      refine ⟨?_, e⟩
      change sqN (x+1) % m = sqN (y+1) % m at e
      change sqN x % m = sqN y % m
      change (sqN x % m ^^^ sqN (x+1) % m) = _ at hm
      rw [e] at hm
      simpa [m] using congrArg (fun t => t ^^^ sqN (y+1) % m) hm
  have ⟨u,hu⟩ := both.1.dvd
  have ⟨v,hv⟩ := both.2.dvd
  simp only [sqN_cast, m] at hu hv
  push_cast at hu hv
  refine ⟨v-u, ?_⟩
  have e : 2*(y-x) = 2*(2^(n+1)*(v-u)) := by
    rw [show (2:ℤ)^(n+2) = 2^(n+1)*2 from pow_succ _ _] at hu hv
    linear_combination hv-hu
  omega

/-- Within one parity, the first n+2 XOR bits determine the first n+1 input bits. -/
theorem mask_mod_iff {x y : ℤ} (hp : 2 ∣ y-x) (n : ℕ) :
    mask x ≡ mask y [MOD 2^(n+2)] ↔ (2 : ℤ)^(n+1) ∣ y-x := by
  constructor
  · intro hm
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      apply lift_dvd hp (ih (hm.of_dvd (pow_dvd_pow _ (by omega)))) hm
  · intro hd
    have hd' : (2 : ℤ)^(n+1) ∣ (y+1)-(x+1) := by simpa using hd
    have a := sqN_congr (b:=1) hd (by norm_num; omega)
    have b := sqN_congr (b:=1) hd' (by norm_num; omega)
    change (sqN x ^^^ sqN (x+1)) % 2^(n+2) = (sqN y ^^^ sqN (y+1)) % 2^(n+2)
    rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, a, b]

private theorem eq_of_mask_of_parity {x y : ℤ} (hp : 2 ∣ y-x)
    (hm : mask x = mask y) : x = y := by
  by_contra h
  let n := (y-x).natAbs
  have hd := (mask_mod_iff hp n).mp (by rw [hm])
  have hn : 0 < n := Int.natAbs_pos.mpr (by omega)
  have hg : 2^(n+1) ≤ n := Nat.le_of_dvd hn (by simpa [n] using Int.natAbs_dvd_natAbs.mpr hd)
  have hl : n < 2^n := Nat.lt_pow_self (by decide)
  rw [pow_succ] at hg
  omega

private theorem reflect_mask (y : ℤ) : mask (-y-1) = mask y := by
  simp only [mask, sqN, show (-y-1)^2=(y+1)^2 by ring,
    show (-y-1+1)^2=y^2 by ring, Nat.xor_comm]

/-- A natural number is uniquely determined by the XOR of its consecutive squares. -/
theorem mask_injective : Function.Injective (fun k : ℕ => k^2 ^^^ (k+1)^2) := by
  intro a b h
  have nat_mask (k : ℕ) : mask k = k^2 ^^^ (k+1)^2 := by
    unfold mask sqN
    norm_cast
  have hm : mask a = mask b := by simpa only [nat_mask] using h
  by_cases hp : (2 : ℤ) ∣ (b:ℤ)-a
  · exact_mod_cast eq_of_mask_of_parity hp hm
  · have hp' : (2 : ℤ) ∣ (-(b:ℤ)-1)-a := by omega
    have he := eq_of_mask_of_parity hp' (hm.trans (reflect_mask _).symm)
    omega

/-- For even input, the second XOR is four times the first XOR at half the input. -/
theorem even_second (j : ℕ) :
    (2*j)^2 ^^^ (2*j+2)^2 = (j^2 ^^^ (j+1)^2)*4 := by
  have h := Nat.shiftLeft_xor_distrib (a := j^2) (b := (j+1)^2) (i := 2)
  simp only [Nat.shiftLeft_eq] at h
  rw [show (2*j)^2 = j^2*2^2 by ring, show (2*j+2)^2 = (j+1)^2*2^2 by ring]
  exact h.symm

private theorem isSquare_four (a : ℕ) : IsSquare (a*4) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    have h : 2 ∣ r*r := by rw [← hr]; omega
    obtain h | h := Nat.prime_two.dvd_mul.mp h <;>
      obtain ⟨u, rfl⟩ := h <;> exact ⟨u, by nlinarith only [hr]⟩
  · rintro ⟨r, rfl⟩
    exact ⟨2*r, by ring⟩

/-- The even A224241 inputs are exactly the doubles of j for which j and 2j
both belong to the single-XOR sequence A221643. -/
theorem even_solution_iff (j : ℕ) :
    (IsSquare ((2*j)^2 ^^^ (2*j+1)^2) ∧ IsSquare ((2*j)^2 ^^^ (2*j+2)^2)) ↔
    (IsSquare (j^2 ^^^ (j+1)^2) ∧ IsSquare ((2*j)^2 ^^^ (2*j+1)^2)) := by
  rw [even_second, isSquare_four, and_comm]

end A224241Inverse
