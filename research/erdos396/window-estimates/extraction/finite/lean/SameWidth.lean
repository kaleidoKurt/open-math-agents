import FiniteEndpoints

/-! Same-width transfer using the actual reduced period for high prime powers
and an arbitrary positive-step carry estimate for all other indices. -/
namespace Erdos396.ShortWindow
open Finset Erdos396.AnchorCrossing

def highSites (q H a d : ℕ) := (range H).filter (fun i => q∣a+d*i)

def highPeriod (q d : ℕ) := q/q.gcd d

/-- If the common gcd divides the translate, the reduced period is q/gcd(q,d).
Otherwise there are no high sites at all. -/
theorem high_site_count {q : ℕ} (hq : 0<q) (H a d : ℕ) :
    (highSites q H a d).card ≤ if q.gcd d ∣ a then H/highPeriod q d+1 else 0 := by
  classical
  split
  · rw [←card_range (H/highPeriod q d+1)]
    apply card_le_card_of_injOn (fun i => i/highPeriod q d)
    · intro i hi
      have h := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))
    · intro i hi j hj he
      have hd := (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
        (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).symm
      have hm : i%highPeriod q d=j%highPeriod q d :=
        (Nat.ModEq.add_left_cancel' a hd).cancel_left_div_gcd hq
      have hh := Nat.mod_add_div i (highPeriod q d)
      change i/highPeriod q d=j/highPeriod q d at he
      rw [hm,he,Nat.mod_add_div] at hh; exact hh.symm
  · rename_i hn
    suffices highSites q H a d = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h1 := (Nat.gcd_dvd_left q d).trans (mem_filter.mp hi).2
    have h2 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right q d) i
    exact hn (by simpa using Nat.dvd_sub h1 h2)

private theorem allprime_words {p : ℕ} (hp : p.Prime) (m b : ℕ) :
    6^m*(weakWords p m b).card ≤ 2^b*(5*p)^m := by
  by_cases h : p=2
  · subst p
    have hw : 2^m*(weakWords 2 m b).card ≤ 2^b*3^m := by
      calc
        _ = ∑ _ ∈ weakWords 2 m b, 2^m := by simp [mul_comm]
        _ ≤ ∑ x ∈ weakWords 2 m b, 2^b*weight 2 m x := by
          apply sum_le_sum; intro x hx; rw [←weight_identity 2 m x]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (mem_filter.mp hx).2.le)
        _ ≤ ∑ x ∈ range (2^m), 2^b*weight 2 m x :=
          sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; exact Nat.zero_le _)
        _ = _ := by rw [←mul_sum,word_sum (by decide)]
    calc
      _ = 3^m*(2^m*(weakWords 2 m b).card) := by rw [←mul_assoc,←mul_pow]; rfl
      _ ≤ 3^m*(2^b*3^m) := Nat.mul_le_mul_left _ hw
      _ = 2^b*(3*3)^m := by rw [mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  · exact weak_words_bound (by have := hp.two_le; omega) m b

private theorem low_sum {p : ℕ} (hp : p.Prime) (m b H a d : ℕ) (hd : 0<d) (hm : p^m≤H) :
    6^m*(sparse p b H a d).card ≤ 2*H*2^b*5^m := by
  let c := H/p^m+1
  have hc : c*p^m ≤ 2*H := by
    have hh := Nat.div_mul_le_self H (p^m); dsimp [c]; rw [Nat.add_mul,one_mul]; omega
  calc
    _ ≤ 6^m*(c*(weakWords p m b).card) := Nat.mul_le_mul_left _ (progression_fibers hp m b H a d hd)
    _ = c*(6^m*(weakWords p m b).card) := by ring
    _ ≤ c*(2^b*(5*p)^m) := Nat.mul_le_mul_left _ (allprime_words hp m b)
    _ = c*p^m*2^b*5^m := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

def sitePairs (L : ℕ) := (range L) ×ˢ Nat.primesLE (2*L)
def highRows (L H a d b : ℕ) := (sitePairs L).biUnion
  (fun z => highSites (z.2^b) H (a-z.1) d)
def lowRows (L H a d b : ℕ) := (sitePairs L).biUnion
  (fun z => sparse z.2 b H (a-z.1) d)

/-- Each actual failure has a prime at most 2L. Split at any prime power p^b.
No progression or slope hypotheses are needed here. -/
theorem same_width_cover {L a : ℕ} (ha : L≤a) (H d b : ℕ) :
    failIndices L L H a d ⊆ highRows L H a d b ∪ lowRows L H a d b := by
  intro i hi
  obtain ⟨hi,hw,⟨j,hj⟩⟩ := mem_filter.mp hi
  obtain ⟨hjl,hnot⟩ := mem_filter.mp hj
  have hj' := mem_range.mp hjl
  let n := a+d*i
  let x := n-j
  have hn : L≤n := by dsimp [n]; omega
  have hx : n-L<x := by dsimp [x]; omega
  have hx0 : x≠0 := by omega
  change ¬ x ∣ x.centralBinom at hnot
  rw [←Nat.factorization_prime_le_iff_dvd hx0 (Nat.centralBinom_ne_zero _)] at hnot
  push Not at hnot
  obtain ⟨p,hp,hbad⟩ := hnot
  have hpc : p≤2*L := by
    by_cases he : p=2
    · omega
    · obtain ⟨_,_,_,_,_,hlim⟩ := deficient_member_anchor hp he hn hx (Nat.sub_le ..) hw hbad
      dsimp [x] at hlim; omega
  have hpair : (j,p)∈sitePairs L := mem_product.mpr ⟨hjl,Nat.mem_primesLE.mpr ⟨hpc,hp⟩⟩
  have heq : a-j+d*i=x := by dsimp [x,n]; omega
  by_cases hh : b≤x.factorization p
  · apply mem_union_left
    exact mem_biUnion.mpr ⟨(j,p),hpair,mem_filter.mpr ⟨hi,heq ▸ (hp.pow_dvd_iff_le_factorization hx0).mpr hh⟩⟩
  · apply mem_union_right
    refine mem_biUnion.mpr ⟨(j,p),hpair,mem_filter.mpr ⟨hi,?_⟩⟩
    change (a-j+d*i).centralBinom.factorization p < b
    rw [heq]; omega

theorem low_rows_bound {L H a d m b : ℕ} (hd : 0<d) (hm : (2*L+1)^m≤H) :
    6^m*(lowRows L H a d b).card ≤ (sitePairs L).card*(2*H*2^b*5^m) := by
  let P := sitePairs L
  let R (z : ℕ×ℕ) := sparse z.2 b H (a-z.1) d
  have hrow (z : ℕ×ℕ) (hz : z∈P) : 6^m*(R z).card ≤ 2*H*2^b*5^m := by
    obtain ⟨hbound,hp⟩ := Nat.mem_primesLE.mp (mem_product.mp hz).2
    exact low_sum hp m b H (a-z.1) d hd ((Nat.pow_le_pow_left (by omega) _).trans hm)
  calc
    _ ≤ 6^m*(∑ z ∈ P, (R z).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ z ∈ P, 6^m*(R z).card := mul_sum ..
    _ ≤ ∑ _ ∈ P, 2*H*2^b*5^m := sum_le_sum hrow
    _ = _ := by simp [P]

/-- The local period assumption applies only when a high prime power could
actually hit the progression at the specified offset. -/
theorem high_rows_bound {L H a d b T : ℕ} (hT : T≤H)
    (hper : ∀ z∈sitePairs L, (z.2^b).gcd d ∣ a-z.1 → T≤highPeriod (z.2^b) d) :
    T*(highRows L H a d b).card ≤ (sitePairs L).card*(2*H) := by
  let P := sitePairs L
  let R (z : ℕ×ℕ) := highSites (z.2^b) H (a-z.1) d
  have rows (z : ℕ×ℕ) (hz : z∈P) : T*(R z).card≤2*H := by
    have hp := Nat.prime_of_mem_primesLE (mem_product.mp hz).2
    have he := high_site_count (pow_pos hp.pos b) H (a-z.1) d
    by_cases hg : (z.2^b).gcd d ∣ a-z.1
    · rw [if_pos hg] at he
      have hmin := hper z hz hg
      calc
        _ ≤ T*(H/highPeriod (z.2^b) d+1) := Nat.mul_le_mul_left _ he
        _ = T*(H/highPeriod (z.2^b) d)+T := by ring
        _ ≤ highPeriod (z.2^b) d*(H/highPeriod (z.2^b) d)+T := Nat.add_le_add_right (Nat.mul_le_mul_right _ hmin) _
        _ ≤ 2*H := by have := Nat.mul_div_le H (highPeriod (z.2^b) d); omega
    · rw [if_neg hg] at he
      change T*(highSites (z.2^b) H (a-z.1) d).card≤2*H
      rw [Nat.eq_zero_of_le_zero he,Nat.mul_zero]; exact Nat.zero_le _
  calc
    _ ≤ T*(∑ z ∈ P, (R z).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ z ∈ P, T*(R z).card := mul_sum ..
    _ ≤ ∑ _ ∈ P, 2*H := sum_le_sum rows
    _ = _ := by simp [P]

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.same_width_cover
#print axioms Erdos396.ShortWindow.high_rows_bound
#print axioms Erdos396.ShortWindow.low_rows_bound
