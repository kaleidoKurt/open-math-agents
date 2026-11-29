import BinaryFiveValuation

/-! # A numerical consequence of the augmented divisor

For a≥42 and e≥556, the minimum of the supplied divisor expression occurs
at a=42 and e=556. Under the stronger a≥43 its minimum occurs at
a=43 and e=556. Positivity of n is needed to turn divisibility into
an inequality. The estimate on the five-part uses BinaryFiveValuation. -/

set_option exponentiation.threshold 2000
set_option maxRecDepth 2048

namespace FourSeedMagnitude

def divisor (a e : ℕ) : ℕ :=
  2^a * 5^e * ((2^a+1)/5^((2^a+1).factorization 5)) * ((1+5^e)/2) * 12403

/-- The factor 5 is the full five-part of the binary seed at the endpoint. -/
def minimum : ℕ := (2^42*((2^42+1)/5)) * 5^556 * ((1+5^556)/2) * 12403

private theorem at_42 : (2^42+1).factorization 5=1 := by
  rw [BinaryFiveValuation.exact_valuation]
  norm_num [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣21)]

theorem attained : divisor 42 556=minimum := by
  unfold divisor minimum
  rw [at_42,pow_one]
  rw [Nat.mul_right_comm (2^42) (5^556) ((2^42+1)/5)]

private theorem coarse {k C a : ℕ} (start : 0<k) (base : 5*k*C ≤ 2^k*2^k) (ha : k≤a) :
    5*a*C ≤ 2^a*2^a := by
  induction a, ha using Nat.le_induction with
  | base => exact base
  | succ t ht ih =>
    calc
      _ ≤ 4*(5*t*C) := by
        rw [show 4*(5*t*C)=(4*(5*t))*C by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4*(2^t*2^t) := Nat.mul_le_mul_left 4 ih
      _ = _ := by rw [pow_succ];ring

private theorem binary_of_coarse {a C : ℕ} (ha : 0<a) (estimate : 5*a*C ≤ 2^a*2^a) :
    C ≤ 2^a*((2^a+1)/5^((2^a+1).factorization 5)) := by
  let d := 5^((2^a+1).factorization 5)
  have dpos : 0<d := by dsimp [d];positivity
  have dvd : d∣2^a+1 := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (by positivity)).mpr le_rfl
  have mul : (2^a+1)/d*d=2^a+1 := Nat.div_mul_cancel dvd
  have de : d≤5*a := BinaryFiveValuation.bound ha
  apply Nat.le_of_mul_le_mul_left (c:=d) _ dpos
  calc
    _ ≤ 5*a*C := Nat.mul_le_mul_right _ de
    _ ≤ 2^a*2^a := estimate
    _ ≤ 2^a*(2^a+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = _ := by
      change 2^a*(2^a+1)=d*(2^a*((2^a+1)/d))
      calc
        _ = 2^a*((2^a+1)/d*d) := congrArg (2^a*·) mul.symm
        _ = _ := by ac_rfl

theorem binary_lower {a : ℕ} (ha : 42≤a) :
    2^42*((2^42+1)/5) ≤ 2^a*((2^a+1)/5^((2^a+1).factorization 5)) := by
  by_cases large : 45≤a
  · exact binary_of_coarse (by omega) (coarse (by decide) (by decide +kernel) large)
  · have cases : a=42 ∨ a=43 ∨ a=44 := by omega
    rcases cases with rfl|rfl|rfl
    · rw [at_42,pow_one]
    · rw [BinaryFiveValuation.exact_valuation];norm_num
    · rw [BinaryFiveValuation.exact_valuation];norm_num

private theorem lower_of_binary {n a e C : ℕ} (hn : 0<n) (he : 556≤e)
    (binary : C≤2^a*((2^a+1)/5^((2^a+1).factorization 5))) (hd : divisor a e ∣ n) :
    C*5^556*((1+5^556)/2)*12403 ≤ n := by
  have five : (5:ℕ)^556 ≤ 5^e := Nat.pow_le_pow_right (by decide : 0<5) he
  have half : (1+5^556)/2 ≤ (1+5^e)/2 := Nat.div_le_div_right (Nat.add_le_add_left five 1)
  have h := Nat.mul_le_mul_right 12403 (Nat.mul_le_mul (Nat.mul_le_mul binary five) half)
  apply le_trans _ (Nat.le_of_dvd hn hd)
  unfold divisor
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

/-- The exact best bound under a≥42 and e≥556. -/
theorem lower_bound {n a e : ℕ} (hn : 0<n) (ha : 42≤a) (he : 556≤e)
    (hd : divisor a e ∣ n) : minimum≤n :=
  lower_of_binary hn he (binary_lower ha) hd

theorem decimal_precision :
    4312123604229858*10^790 ≤ minimum ∧ minimum < 4312123604229859*10^790 := by
  decide +kernel

theorem decimal_lower_bound {n a e : ℕ} (hn : 0<n) (ha : 42≤a) (he : 556≤e)
    (hd : divisor a e ∣ n) : 4312123604229858*10^790 ≤ n :=
  decimal_precision.1.trans (lower_bound hn ha he hd)

/-- For a=43 the binary seed is coprime to five. -/
def minimum43 : ℕ := (2^43*(2^43+1)) * 5^556 * ((1+5^556)/2) * 12403

theorem attained43 : divisor 43 556=minimum43 := by
  have v : (2^43+1).factorization 5=0 := by rw [BinaryFiveValuation.exact_valuation];norm_num
  unfold divisor minimum43
  rw [v,pow_zero,Nat.div_one,Nat.mul_right_comm (2^43) (5^556) (2^43+1)]

theorem binary_lower43 {a : ℕ} (ha : 43≤a) :
    2^43*(2^43+1) ≤ 2^a*((2^a+1)/5^((2^a+1).factorization 5)) := by
  by_cases large : 47≤a
  · exact binary_of_coarse (by omega) (coarse (by decide) (by decide +kernel) large)
  · have cases : a=43 ∨ a=44 ∨ a=45 ∨ a=46 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> rw [BinaryFiveValuation.exact_valuation] <;>
      norm_num [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬5∣23)]

theorem lower_bound43 {n a e : ℕ} (hn : 0<n) (ha : 43≤a) (he : 556≤e)
    (hd : divisor a e ∣ n) : minimum43≤n :=
  lower_of_binary hn he (binary_lower43 ha) hd

theorem decimal_precision43 :
    8624247208458736*10^791 ≤ minimum43 ∧ minimum43 < 8624247208458737*10^791 := by
  decide +kernel

theorem decimal_lower_bound43 {n a e : ℕ} (hn : 0<n) (ha : 43≤a) (he : 556≤e)
    (hd : divisor a e ∣ n) : 8624247208458736*10^791 ≤ n :=
  decimal_precision43.1.trans (lower_bound43 hn ha he hd)

end FourSeedMagnitude

namespace FourSeedMagnitude

/-- A lower bound at one index propagates to all later binary indices. -/
theorem binary_lower_from {A C a : ℕ} (start : 0<A) (base : 5*A*C≤2^A*2^A) (ha : A≤a) :
    C ≤ 2^a*((2^a+1)/5^((2^a+1).factorization 5)) :=
  binary_of_coarse (start.trans_le ha) (coarse start base ha)

end FourSeedMagnitude
