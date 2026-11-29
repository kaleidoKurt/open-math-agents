import BinaryIndexBudget

/-!
# Finiteness in the two-modulo-four family

This criterion applies to the whole family and to any additional restriction
on its members, including any particular supplier of three. The passage from
bounded binary exponent to finiteness uses Subbarao and Warren's theorem,
as formalized in adammcarter's registered root reduction.
-/

namespace FiveRemainder
open TwoSeed
open OMA.R_Erdos1052_erdos_1052_R1 hiding H1 H2 main

/-- Finiteness in any chosen subfamily is equivalent to uniform bounds on its
binary five-unit counts and on the prime divisors of half its binary exponents. -/
theorem finite_iff_two_bounds (C : ℕ → Prop) :
    {n : ℕ | Family n ∧ C n}.Finite ↔
      ∃ S Q : ℕ, 0 < Q ∧ ∀ n, Family n → C n →
        (∀ F G, Budget n F G → units 5 F ≤ S) ∧
        (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 2 → p ≤ Q) := by
  classical
  constructor
  · intro finite
    let T := finite.toFinset
    refine ⟨T.sup (fun n => n.factorization 5), T.sup (padicValNat 2) + 1, by omega, ?_⟩
    intro n hn hc
    have mem : n ∈ T := finite.mem_toFinset.mpr ⟨hn,hc⟩
    constructor
    · intro F G b
      have bound := b.five_total
      exact (show units 5 F ≤ n.factorization 5 by omega).trans
        (Finset.le_sup (f := fun n : ℕ => n.factorization 5) mem)
    · intro p _ dv
      obtain ⟨perf,repeated,large,residue⟩ := hn
      have parity := EvenMarkedThirteen.all_two_mod_four perf repeated large residue
      have pos : 0 < padicValNat 2 n / 2 := by omega
      have h := Nat.le_of_dvd pos dv
      have a : padicValNat 2 n ≤ T.sup (padicValNat 2) := Finset.le_sup mem
      omega
  · rintro ⟨S,Q,qpos,bounds⟩
    let A := 2*Q^(2*S+2)
    refine ((Set.finite_Iic (A+2)).biUnion fun k _ => finite_card_primeFactors k).subset ?_
    rintro n ⟨hn,hc⟩
    obtain ⟨cost,primes⟩ := bounds n hn hc
    obtain ⟨perf,repeated,large,residue⟩ := hn
    obtain ⟨F,G,b⟩ := of_unitaryPerfect perf repeated large residue
    have bound : padicValNat 2 n ≤ A :=
      AurifPure.effective_bound_with_largest_prime perf repeated large residue b
        (cost F G b) qpos primes
    exact Set.mem_biUnion (x := n.primeFactors.card)
      (Set.mem_Iic.mpr ((card_primeFactors_le perf).trans (Nat.add_le_add_right bound 2)))
      ⟨perf,rfl⟩

end FiveRemainder

#print axioms FiveRemainder.finite_iff_two_bounds
