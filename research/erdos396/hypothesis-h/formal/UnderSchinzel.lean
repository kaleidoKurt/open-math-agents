import Certificate
import Originals
import FormalConjectures.Wikipedia.Schinzel

/-! The exact statement of Schinzel's Hypothesis H supplies simultaneous primes.
The arithmetic certificate and both transfers are proved unconditionally. -/
namespace Erdos396.SchinzelRoute

/-- One hypothesis gives both catalogue conjectures, with the original quantifiers. -/
theorem under_schinzel (h : type_of% @_root_.Schinzel.schinzel_conjecture) :
    (type_of% @_root_.Erdos396.erdos_396) ∧ (type_of% @_root_.Erdos727.erdos_727) :=
  both_originals h OMA.solution

/-- Infinitely far along the residue class -1 modulo any given positive modulus. -/
theorem aligned_under_schinzel (h : type_of% @_root_.Schinzel.schinzel_conjecture)
    (L q A : ℕ) (hq : 0<q) :
    ∃ n : ℕ, A≤n ∧ L≤n ∧ q∣n+1 ∧ n.descFactorial L ∣ n.centralBinom :=
  aligned_descending h OMA.solution L q A hq

example : (type_of% @_root_.Schinzel.schinzel_conjecture) →
    (∀ k : ℕ, ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) ∧
    (∀ k : ℕ, 2≤k → Set.Infinite {n : ℕ | (n+k).factorial^2 ∣ (2*n).factorial}) :=
  @under_schinzel

#print axioms OMA.solution
#print axioms under_schinzel
#print axioms aligned_under_schinzel
end Erdos396.SchinzelRoute
