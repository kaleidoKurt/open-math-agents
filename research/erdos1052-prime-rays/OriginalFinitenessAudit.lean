import OriginalFiniteness

/-! Independently check the literal arithmetic predicates and the registered root. -/

open ArithmeticFunction

-- Independently spell out the refined filter and check the event's root type.
def auditedCount (v : ℕ) : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) → u*(∏ p ∈ S, (1+p))=(2*b)*(∏ p ∈ S, p) →
      (S.filter (fun q =>
        let d := ordCompl[2] (1+q)
        let j := (1+q).factorization 2
        d∈S ∧ v∣1+q ∧ (q%5=d%5 ∧ (q%5=1 ∨ q%5=3)) ∧ ¬(j%32760=3 ∨ j%32760=7))).card ≤ K

example : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    OMA.R_Erdos1052_erdos_1052_R2.H1 ∧ OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧
    auditedCount 32 := OriginalFiniteness.root_iff

example (oneFive : PrimeRayFour.NoOneFive) : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    OMA.R_Erdos1052_erdos_1052_R2.H1 ∧ OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧
    auditedCount 512 := OriginalFiniteness.root_iff_512 oneFive

#print axioms OriginalFiniteness.root_iff
#print axioms OriginalFiniteness.root_iff_512
