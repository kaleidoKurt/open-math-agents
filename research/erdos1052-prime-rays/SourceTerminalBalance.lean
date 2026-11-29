import VariableCoreComponents

/-! # Odd prime factors in all component shifts

The product identity uses @ubuwaits's registered R2 decomposition into full
odd prime powers and @adammcarter's unitary divisor product formula, in the
form supplied by VariableCoreComponents. Stripping the powers of two follows
@ubuwaits's odd-part product calculation in OddExponent. Applying the
additive prime-factor count keeps multiplicities in every source, including
the binary component and all repeated prime powers. -/

namespace SourceTerminalBalance
open VariableCoreComponents ArithmeticFunction

abbrev part (x : ℕ) := ordCompl[2] (1+x)
def h (x : ℕ) := cardFactors (part x)
def terminals (n : ℕ) := ((simple n).filter (fun q => part q = 1)).card
def excess (n : ℕ) := ∑ q ∈ simple n, (h q - 1)

private theorem part_ne_zero (x : ℕ) : part x ≠ 0 :=
  (Nat.ordCompl_pos 2 (by omega : 1+x ≠ 0)).ne'

private theorem strip_prod (s : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ x ∈ s, f x) = ∏ x ∈ s, ordCompl[2] (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, ← ih]
    exact Nat.ordCompl_mul _ _ 2

/-- Every odd prime factor supplied by a successor is accounted for exactly. -/
theorem product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    part (2^n.factorization 2) * (∏ x ∈ marked n, part x) * (∏ q ∈ simple n, part q)
       = CorePair.core n * ∏ q ∈ simple n, q := by
  have raw : (1+2^n.factorization 2) * (∏ x ∈ vertices n, (1+x)) =
      2^(n.factorization 2+1) * (∏ x ∈ vertices n, x) := by
    calc _ = 2*n := (component_products hn).2
         _ = 2*(2^n.factorization 2*(∏ x ∈ vertices n, x)) :=
           congrArg (2*·) (component_products hn).1
         _ = _ := by rw [pow_succ]; ac_rfl
  have strip := congrArg (fun z : ℕ => ordCompl[2] z) raw
  change ordCompl[2] ((1+2^n.factorization 2)*(∏ x ∈ vertices n, (1+x))) =
      ordCompl[2] (2^(n.factorization 2+1)*(∏ x ∈ vertices n, x)) at strip
  rw [Nat.ordCompl_mul, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,
    strip_prod, strip_prod] at strip
  have odd : (∏ x ∈ vertices n, ordCompl[2] x) = ∏ x ∈ vertices n, x := by
    apply Finset.prod_congr rfl
    intro x hx
    obtain ⟨k,hk⟩ := (odd_vertices hx).1
    exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr (by omega))
  rw [odd] at strip
  change part (2^n.factorization 2) * (∏ x ∈ vertices n, part x) = ∏ x ∈ vertices n, x at strip
  rw [vertices, Finset.prod_union (disjoint n), Finset.prod_union (disjoint n), marked_product] at strip
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using strip

private theorem count_prod (s : Finset ℕ) (f : ℕ → ℕ) (nz : ∀ x ∈ s, f x ≠ 0) :
    cardFactors (∏ x ∈ s, f x) = ∑ x ∈ s, cardFactors (f x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      cardFactors_mul (nz x (by simp)) (Finset.prod_ne_zero_iff.mpr fun y hy => nz y (by simp [hy])),
      ih (fun y hy => nz y (by simp [hy]))]

/-- Simple sources with trivial odd part pay for the sources and factors
in excess of one per nontrivial simple shift. -/
theorem identity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    h (2^n.factorization 2) + (∑ x ∈ marked n, h x) + excess n =
      cardFactors (CorePair.core n) + terminals n := by
  have nz (s : Finset ℕ) : (∏ x ∈ s, part x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ => part_ne_zero x
  have nc : CorePair.core n ≠ 0 := OMA.R_Erdos1052_erdos_1052_R2.ppart_ne_zero
    (S:=bases n) (n:=n) (Finset.filter_subset ..)
  have ns : (∏ q ∈ simple n, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hq => (mem_simple.mp hq).1.ne_zero
  have counts := congrArg cardFactors (product hn)
  rw [cardFactors_mul (mul_ne_zero (part_ne_zero _) (nz _)) (nz _),
      cardFactors_mul (part_ne_zero _) (nz _), cardFactors_mul nc ns,
      count_prod (marked n) part (fun x _ => part_ne_zero x),
      count_prod (simple n) part (fun x _ => part_ne_zero x),
      count_prod (simple n) (fun x => x) (fun _ hx => (mem_simple.mp hx).1.ne_zero)] at counts
  have ones : (∑ q ∈ simple n, cardFactors q) = (simple n).card :=
    (Finset.sum_congr rfl (fun q hq => cardFactors_apply_prime (mem_simple.mp hq).1)).trans (by simp)
  rw [ones] at counts
  change h (2^n.factorization 2) + (∑ x ∈ marked n, h x) + (∑ q ∈ simple n, h q) =
    cardFactors (CorePair.core n) + (simple n).card at counts
  have point (x : ℕ) : h x + (if part x = 1 then 1 else 0) = 1+(h x-1) := by
    by_cases unit : part x = 1
    · simp [h,unit]
    have pos : 0 < h x := cardFactors_pos_iff_one_lt.mpr
      (lt_of_le_of_ne (Nat.pos_of_ne_zero (part_ne_zero x)) (Ne.symm unit))
    rw [if_neg unit]
    omega
  have adjust := Finset.sum_congr (s₁:=simple n) rfl (fun x _ => point x)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter] at adjust
  unfold terminals excess
  omega

theorem binary_add_marked_le {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hx : x ∈ marked n) :
    h (2^n.factorization 2) + h x ≤ cardFactors (CorePair.core n) + terminals n := by
  have lower : h x ≤ ∑ y ∈ marked n, h y := Finset.single_le_sum (fun y _ => Nat.zero_le (h y)) hx
  have total := identity hn
  omega

theorem marked_le {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hx : x ∈ marked n) :
    h x ≤ cardFactors (CorePair.core n) + terminals n := by
  have e := binary_add_marked_le hn hx
  omega

#print axioms product
#print axioms identity
#print axioms binary_add_marked_le
#print axioms marked_le
end SourceTerminalBalance
