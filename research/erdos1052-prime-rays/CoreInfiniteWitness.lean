import CoreInfiniteSeeds
import CoreCommonCharge

/-! A fixed-core infinite family at bounded binary scale forces one prime
to recur downstream of infinitely many pairwise coprime raw inputs. -/
namespace CoreInfiniteWitness
open CoreInfiniteSeeds CoreSizeCriterion CoreNormalForm

def repeated_prime (c : ℕ) : Prop :=
  ∃g>0,∃t n : ℕ→ℕ,∃p : ℕ,∃mode : Bool,∃start : ℕ,
    p.Prime ∧ StrictMono (fun i=>g*t i) ∧
    (∀i,Odd (t i) ∧ 1<t i ∧ CoreCommonCharge.At c (g*t i) (n i)) ∧
    Pairwise (fun i j=>(t i).Coprime (t j)) ∧
    Pairwise (fun i j=>(BinarySeedCoprime.quotient g (t i)).Coprime (BinarySeedCoprime.quotient g (t j))) ∧
    (mode=true ↔ ∃m,CoreCommonCharge.At c g m) ∧
    (∀i,p∣evaluate c mode (BinarySeedCoprime.quotient g (t i))) ∧
    (∀i≥start,¬p∣BinarySeedCoprime.quotient g (t i) ∧
      ∃r,r.Prime ∧ r∣evaluate c true (BinarySeedCoprime.quotient g (t i)) ∧ r∣n i ∧ r≠2 ∧ ¬r∣c ∧ p∣r+1)

theorem sources {c : ℕ} (family : separate c) : repeated_prime c := by
  classical
  obtain ⟨g,hg,t,mono,data,cop,qcop⟩ := family
  choose n hn he using fun i=>(data i).2.2
  have at_i (i : ℕ) : CoreCommonCharge.At c (g*t i) (n i) := ⟨(hn i).1,(hn i).2,he i⟩
  obtain ⟨mode,p,pp,iff_base,all⟩ := CoreCommonCharge.common_normalized_prime hg
    ⟨t 0,n 0,(data 0).2.1,(data 0).1,at_i 0⟩
  let Q (i : ℕ) := BinarySeedCoprime.quotient g (t i)
  have tail : ∃start : ℕ,∀i≥start,¬p∣Q i := by
    by_cases raw : ∃j,p∣Q j
    · obtain ⟨j,hj⟩ := raw
      refine ⟨j+1,fun i hi div=>pp.ne_one (Nat.eq_one_of_dvd_coprimes (qcop (show j≠i by omega)) hj div)⟩
    · exact ⟨0,fun i _ hi=>raw ⟨i,hi⟩⟩
  obtain ⟨start,miss⟩ := tail
  have each (i : ℕ) := all (t i) (n i) (data i).2.1 (data i).1 (at_i i)
  exact ⟨g,hg,t,n,p,mode,start,pp,mono,fun i=>⟨(data i).1,(data i).2.1,at_i i⟩,cop,qcop,
    iff_base,fun i=>(each i).1,fun i hi=>⟨miss i hi,(each i).2 (miss i hi)⟩⟩

theorem fixed_iff (c : ℕ) : (numbers c).Infinite ↔
    (∀H : ℕ,∃n∈numbers c,H<scale n) ∨ repeated_prime c := by
  rw [CoreInfiniteSeeds.fixed_iff]
  apply or_congr_right
  constructor
  · exact sources
  · rintro ⟨g,hg,t,n,p,mode,start,pp,mono,actual,cop,qcop,_⟩
    refine ⟨g,hg,t,mono,fun i=>?_,cop,qcop⟩
    obtain ⟨odd,big,hn,hc,he⟩ := actual i
    exact ⟨odd,big,n i,⟨hn,hc⟩,he⟩

/-- The literal original problem can fail only through unbounded cores,
unbounded 2-adic scales at a single core, or the recurring-prime family. -/
theorem root_failure : (¬(type_of% @_root_.Erdos1052.erdos_1052)) ↔
    (∀B : ℕ,∃n,Erdos1052.IsUnitaryPerfect n ∧ B<CorePair.core n) ∨
    (∃c : ℕ,(∀H : ℕ,∃n∈numbers c,H<scale n) ∨ repeated_prime c) := by
  classical
  suffices eq : (type_of% @_root_.Erdos1052.erdos_1052) ↔
      (∃B : ℕ,∀n,Erdos1052.IsUnitaryPerfect n → CorePair.core n≤B) ∧ (∀c,(numbers c).Finite) by
    rw [eq,not_and_or]
    push Not
    simp only [fixed_iff]
  rw [CoreAllExponents.root_iff]
  exact and_congr_right (fun _=>forall_congr' (fun c=>(CoreAllExponents.fixed_iff c).symm))

end CoreInfiniteWitness
#print axioms CoreInfiniteWitness.sources
#print axioms CoreInfiniteWitness.fixed_iff
#print axioms CoreInfiniteWitness.root_failure
