import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1
import FourUnits47Root

namespace LTSFourUnits

namespace OMA.ElevenFourUnitMinima
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound ElevenGuidedFullChunks
private abbrev forbidden : Finset ℕ := {3,5,7,11,17,19,37,43,67,83,257,331,661}
abbrev NoState (s : Node) := ∀ a S, 262 ≤ a → ¬Realizes true a s S

private theorem unitCounts {R : Finset ℕ} {b : ℕ} (total : ∑ r ∈ R,cost r=b)
    (small : ∀r∈R,cost r ≤ 1) (j : ℕ) (pos : 0<j) :
    (List.replicate b (1:ℕ)).count j=count R j := by
  have big (k : ℕ) (hk : 1<k) : count R k=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r mem
    obtain ⟨hr,eq⟩:=Finset.mem_filter.mp mem
    exact (Nat.not_lt_of_ge (small r hr)) (by simpa only [eq] using hk)
  have h:=(partition_value R (fun r hr=>(small r hr).trans (by decide))).trans total
  change count R 1+2*count R 2+3*count R 3+4*count R 4+5*count R 5=b at h
  rw [big 2 (by decide),big 3 (by decide),big 4 (by decide),big 5 (by decide)] at h
  by_cases one : j=1
  · subst j; simp only [Nat.mul_zero,Nat.add_zero] at h; simp [h]
  · rw [big j (by omega)]; simp [List.count_replicate,Ne.symm one]

private theorem allUnits {a m b D z : ℕ} {O : List ℕ} {S : Finset ℕ}
    (high : 5 ≤ m) (budget : b ≤ 5) (pre : ∀q∈O.toFinset,q.Prime ∧ 5 ≤ q ∧ q ≤ m)
    (nd : O.Nodup) (den : denominator b O.toFinset=D)
    (pr : ∀r∈S,m<r ∧ r.Prime ∧ r≠2 ∧ r∉forbidden)
    (bal : (2^a+1)*2^z*(∏r∈S,(r+1))=2^(a+1)*D*(∏r∈S,r))
    (locks : ∀r∈S,¬257∣r+1) (total : ∑r∈S,cost r=b) (small : ∀r∈S,cost r ≤ 1) :
    Realizes true a ⟨O,List.replicate b 1,D,z,m+1⟩ S := by
  have sum : (List.replicate b (1:ℕ)).sum=b := by simp
  have st : State a z b O.toFinset S := by
    refine ⟨fun q h=>⟨(pre q h).1,(pre q h).2.1⟩,fun q h=>⟨(pr q h).2.1,high.trans (pr q h).1.le⟩,
       Finset.disjoint_left.mpr (fun {q} ho hs=>((pr q hs).1.not_ge (pre q ho).2.2)),locks,total,?_⟩
    simpa only [den] using bal
  refine ⟨?_,?_,nd,?_,fun j h=>unitCounts total small j h,?_,fun q h=>(pr q h).1,?_,by dsimp;omega⟩
  · simpa only [sum] using st
  · simpa only [sum] using den.symm
  · simp
  · simpa only [sum] using budget
  · exact Finset.disjoint_left.mpr (fun {q} old h => (pr q h).2.2.2
      ((show (excluded true).toFinset ⊆ forbidden by decide) old))

theorem minimum2 (s47 : NoState (⟨[23,31,37,47],[1,1,1],8603714673,34,48⟩ : Node)) : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1.H2 := by
  refine ⟨261,?_⟩
  intro a S _ high _ pr bal locks total small _
  exfalso
  apply s47 a S high
  apply allUnits (m:=47) (b:=3) (O:=[23,31,37,47]) (by decide) (by decide) (by decide) (by decide) (by decide) pr
  · simpa using bal
  · exact fun q h=>(locks q h).2.2
  · exact total
  · exact small

end OMA.ElevenFourUnitMinima

theorem OMA.minimum47 : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.ElevenFourUnitMinima.minimum2 (OMA.ElevenGuidedFullChunks.close OMA.ElevenFourUnits.Minimum47.dead47)

example : _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1.H2 := OMA.minimum47
#print axioms OMA.minimum47

end LTSFourUnits
