import Progression727
import SeededEquivalence

namespace Erdos396.CongruenceSupply
open Erdos396.Progression

/-- Every short descending window inside a long factorial square is a full
ordinary witness, including all its small primes. -/
theorem consecutive (h : type_of% @Erdos727.erdos_727) (K H : ℕ) :
    ∃ a : ℕ, K ≤ a ∧ ∀ i < H, Descending K (a+i) := by
  obtain ⟨A,_,hs⟩ := Erdos727.Aligned.arbitrarily_long_square_blocks h K H 0
  refine ⟨A+K,by omega,?_⟩
  intro i hi
  have hh := (Erdos727.Aligned.factorial_iff_square_window (A+i) K).mp (hs i hi.le)
  have hd := Erdos396.Seeded.square_implies_descending (L:=K) (a:=A+i) hh
  refine ⟨by omega,?_⟩
  simpa only [Erdos396.Seeded.Descending, Nat.add_right_comm] using hd

theorem all_residues (h : type_of% @Erdos727.erdos_727) (K q r : ℕ) (hq : 0 < q) :
    ∃ n, Descending K n ∧ n ≡ r [MOD q] := by
  obtain ⟨a,_,hs⟩ := consecutive h K (q+r+2)
  obtain ⟨u,hu,hu',hd⟩ := OMA.R_Erdos396_erdos_396_R4_H2_R3.multiple_in_run a 0 q hq
  refine ⟨u+1+r,?_,?_⟩
  · have ht := hs (u+1+r-a) (by omega)
    rwa [show a+(u+1+r-a)=u+1+r by omega] at ht
  · simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right r

end Erdos396.CongruenceSupply
#print axioms Erdos396.CongruenceSupply.all_residues
