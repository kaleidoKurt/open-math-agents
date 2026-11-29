import FiniteEndpoints

/-! Counting single-site anchor congruences when the progression step
is a unit at the finitely many possible deficient primes. -/
namespace Erdos396.ShortWindow
open Finset Erdos396.TopWindow Erdos396.AnchorCrossing

def anchorPairs (L : ℕ) := ((oddBand L) ×ˢ range L).filter
  (fun z => z.2 < L-(z.1+1)/2)

def anchorModulus (M p : ℕ) := p^max 2 (M/p)

/-- Once the step is coprime to p, the odd linear anchor condition can hit
at most once within an interval no longer than its modulus. -/
private theorem anchor_hits_once {a d t H q : ℕ} (hc : q.Coprime (2*d))
    (ht : t<a) (hq : H≤q) :
    ((range H).filter (fun i => q ∣ 2*(a+d*i-t)-1)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi k hk
  obtain ⟨hir,hid⟩ := mem_filter.mp hi
  obtain ⟨hkr,hkd⟩ := mem_filter.mp hk
  have hcalc (z : ℕ) : 2*(a+d*z-t)-1=(2*(a-t)-1)+(2*d)*z := by
    rw [show (2*d)*z=2*(d*z) by ring]; omega
  rw [hcalc] at hid hkd
  have h := (Nat.modEq_zero_iff_dvd.mpr hid).trans (Nat.modEq_zero_iff_dvd.mpr hkd).symm
  have he := (Nat.ModEq.add_left_cancel' _ h).cancel_left_of_coprime hc
  have hiq := (mem_range.mp hir).trans_le hq
  have hkq := (mem_range.mp hkr).trans_le hq
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hiq,Nat.mod_eq_of_lt hkq] using he

theorem coprime_anchor_bound {L M H a d : ℕ} (hw : Width L M) (ha : M≤a)
    (cop : ∀ p ∈ oddBand L, ¬p∣d)
    (size : ∀ p ∈ oddBand L, H≤anchorModulus M p) :
    (failIndices L M H a d).card ≤ (anchorPairs L).card := by
  classical
  let row (z : ℕ×ℕ) := (range H).filter (fun i => anchorModulus M z.1 ∣ 2*(a+d*i-z.2)-1)
  have sub : failIndices L M H a d ⊆ (anchorPairs L).biUnion row := by
    intro i hi
    obtain ⟨hi,hwit,⟨j,hj⟩⟩ := mem_filter.mp hi
    obtain ⟨hjl,hnot⟩ := mem_filter.mp hj
    let n := a+d*i
    let x := n-j
    have hj' := mem_range.mp hjl
    have hLM := hw.1
    have hm : M≤n := by dsimp [n]; omega
    obtain ⟨p,_,hp,ho,hbad,_,_,_⟩ := failed_top_site hw hm hj' hwit hnot
    have hx : n-M<x := by dsimp [x]; omega
    have he : n-x=j := Nat.sub_sub_self (by omega)
    obtain ⟨y,hy,hyn,hb2,hb,hps,hpmax⟩ := all_deficiencies_anchor hp ho hm hx (Nat.sub_le ..) hwit hbad
    change p^(1+(M-1-(n-x)).factorial.factorization p+(n-x).factorial.factorization p)∣2*y-1 at hb2
    rw [he] at hpmax hb2
    have hpL : p≤2*L-3 := by omega
    have hmem : p∈oddBand L := mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨hpL,hp⟩⟩
    have hleft : p≤M-1-j := by have := hw.2.2 p hp ho hpL; omega
    have hone : 0<(M-1-j).factorial.factorization p := hp.factorization_pos_of_dvd
      (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hleft)
    have h2 : p^2∣2*y-1 := (Nat.pow_dvd_pow p (by omega)).trans hb2
    have hmod : anchorModulus M p ∣ 2*y-1 := by
      by_cases hE : 2≤M/p
      · simpa [anchorModulus,max_eq_right hE] using hb
      · simpa [anchorModulus,max_eq_left (by omega : M/p≤2)] using h2
    have hs : p≤2*(y-x)-1 := Nat.le_of_dvd (by omega) hps
    let t := n-y
    have hsmall : t<L-(p+1)/2 := by dsimp [t,x] at *; omega
    have ht : t<L := by omega
    have hz : (p,t)∈anchorPairs L := mem_filter.mpr ⟨mem_product.mpr ⟨hmem,mem_range.mpr ht⟩,hsmall⟩
    refine mem_biUnion.mpr ⟨(p,t),hz,mem_filter.mpr ⟨hi,?_⟩⟩
    change anchorModulus M p ∣ 2*(n-(n-y))-1
    rwa [Nat.sub_sub_self hyn]
  have hs (z : ℕ×ℕ) (hz : z∈anchorPairs L) : (row z).card≤1 := by
    obtain ⟨hP,ht⟩ := mem_product.mp (mem_filter.mp hz).1
    have hp := Nat.prime_of_mem_primesLE (mem_of_mem_erase hP)
    have ho := ne_of_mem_erase hP
    have h2 : ¬ z.1∣2 := fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hcop := (hp.coprime_iff_not_dvd.mpr (show ¬ z.1∣2*d from
      fun h => (hp.dvd_mul.mp h).elim h2 (cop _ hP))).pow_left (max 2 (M/z.1))
    exact anchor_hits_once hcop ((mem_range.mp ht).trans_le (hw.1.trans ha)) (size _ hP)
  exact ((card_le_card sub).trans card_biUnion_le).trans (by simpa using sum_le_sum hs)

theorem coprime_seven_of_14 {a d : ℕ} (ha : 18≤a)
    (cop : ∀ p ∈ oddBand 7, ¬p∣d)
    (h : ∀ i<14, (a+d*i).descFactorial 18 ∣ (a+d*i).centralBinom) :
    ∃ i<14, ∀ j<7, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  apply extract_of_count (M:=18) _ h
  apply (coprime_anchor_bound eighteen_seven ha cop (by decide +kernel)).trans_lt
  decide +kernel

theorem coprime_nineteen_of_107 {a d : ℕ} (ha : 50≤a)
    (cop : ∀ p ∈ oddBand 19, ¬p∣d)
    (h : ∀ i<107, (a+d*i).descFactorial 50 ∣ (a+d*i).centralBinom) :
    ∃ i<107, ∀ j<19, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  apply extract_of_count (M:=50) _ h
  apply (coprime_anchor_bound fifty_nineteen ha cop (by decide +kernel)).trans_lt
  decide +kernel

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.coprime_anchor_bound
#print axioms Erdos396.ShortWindow.coprime_seven_of_14
#print axioms Erdos396.ShortWindow.coprime_nineteen_of_107
