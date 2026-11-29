import FixedCore512

/-! Exact checks of the four ordinary steps, the surviving exceptional count,
and the registered propositions. -/
example : FixedCore512.LongShiftCount ↔
    (∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
        (S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 512∣q+1)).card ≤ K) := by
  simp only [FixedCore512.LongShiftCount,Nat.add_comm 1]

section
variable (wf : WellFounded (fun q r : ℕ => r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧
  (q+1=2*r ∨ q+1=8*r ∨ q+1=32*r ∨ q+1=128*r)))

include wf in
example : _root_.OMA.R_Erdos1052_erdos_1052_R2.H2 ↔
    _root_.OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ _root_.FixedCore512.LongShiftCount :=
  _root_.FixedCore512.fixed_core_iff wf

include wf in
example : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    _root_.OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
    _root_.OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ _root_.FixedCore512.LongShiftCount :=
  _root_.FixedCore512.root_iff wf
end

#print axioms FixedCore512.odd_shift
#print axioms FixedCore512.exponent_finiteness
#print axioms FixedCore512.fixed_core_iff
#print axioms FixedCore512.root_iff
