import CubicMersenneWidth
import CubicCollision
import MersenneSquareBudget
import FourBinaryPratt

/-! Bounds for realized cores at the level of the original number. -/
namespace SourceTerminalAudit
open VariableCoreComponents SourceTerminalBalance ArithmeticFunction

/-- The exponent of two pays at least the square of the source count left
after all repeated-prime multiplicities are removed. -/
theorem source_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ((h (2^n.factorization 2) + ∑ x ∈ marked n, h x) -
      cardFactors (CorePair.core n))^2 ≤ n.factorization 2 := by
  have eq := SourceTerminalBalance.identity hn
  have le : (h (2^n.factorization 2) + ∑ x ∈ marked n, h x) -
      cardFactors (CorePair.core n) ≤ terminals n := by omega
  exact (Nat.pow_le_pow_left le 2).trans (MersenneSquareBudget.square_le hn)

theorem cubic_square {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (hc : CorePair.core n=p^3) :
    (cardFactors (ordCompl[2] (1+p^3))-2)^2≤n.factorization 2 := by
  have w := CubicMersenneWidth.cubic_omega hn pp hc
  have le : cardFactors (ordCompl[2] (1+p^3))-2≤terminals n := by omega
  exact (Nat.pow_le_pow_left le 2).trans (MersenneSquareBudget.square_le hn)

set_option maxRecDepth 4000 in
/-- This candidate meets five simultaneous local source conditions and
the global two-successor obstruction excludes it. -/
theorem concrete : Nat.Prime 666198679 ∧ 666198679%3=1 ∧
    (∀ q∈({7,23,31,47,71} : Finset ℕ), q∣666198679^3+1) ∧
    ∀ n, Erdos1052.IsUnitaryPerfect n → CorePair.core n≠666198679^3 := by
  have pr : Nat.Prime 666198679 := by
    apply FourBinaryPratt.prime (g:=3) (depth:=30)
      [⟨2,by decide⟩,⟨3,by decide⟩,⟨251,by decide⟩,⟨442363,by norm_num⟩] <;> decide +kernel
  refine ⟨pr,by decide,?_,fun n hn=>CubicCollision.no_1081 hn pr (by decide) (by decide)⟩
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end SourceTerminalAudit

#print axioms SourceTerminalAudit.source_square
#print axioms SourceTerminalAudit.cubic_square
#print axioms SourceTerminalAudit.concrete
#print axioms MersenneSquareBudget.square_le
#print axioms SourceTerminalBalance.product
#print axioms SourceTerminalBalance.identity
#print axioms SourceTerminalBalance.marked_le
#print axioms SourceTerminalBalance.binary_add_marked_le
#print axioms CubicCollision.two_shift_collision
#print axioms CubicCollision.no_1081
#print axioms CubicCollision.no_cube_two_mod_three
#print axioms CubicMersenneWidth.cubic_omega
#print axioms CubicMersenneWidth.oddpart_dvd_simple
#print axioms CubicMersenneWidth.seven_le
#print axioms CubicMersenneWidth.infinite_mersenne_of_unbounded
#print axioms CubicMersenneWidth.unary_rows
