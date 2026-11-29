import ShortExtraction

namespace Erdos396.ShortWindow
open Finset Erdos396.TopWindow

/-- Number of words with fewer than b independently forcing digits. -/
def wordCount (p : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | 0,_+1 => 1
  | m+1,b+1 => (p+1)/2*wordCount p m (b+1)+(p-(p+1)/2)*wordCount p m b

private theorem digit_partition (p u v : ℕ) :
    (∑ j ∈ range p, if 2*j<p then u else v) = (p+1)/2*u+(p-(p+1)/2)*v := by
  classical
  rw [sum_ite]
  have hlow : (range p).filter (fun j => 2*j<p) = range ((p+1)/2) := by ext; simp; omega
  have hhigh : (range p).filter (fun j => p ≤ 2*j) = Ico ((p+1)/2) p := by ext; simp; omega
  simp [hlow,hhigh]

private theorem sumBlocks (f : ℕ → ℕ) (p t : ℕ) :
    ∑ x ∈ range (t*p), f x = ∑ i ∈ range t, ∑ j ∈ range p, f (i*p+j) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, sum_range_add, ih,sum_range_succ]

theorem wordCount_exact {p : ℕ} (hp : 0<p) (m b : ℕ) :
    (weakWords p m b).card = wordCount p m b := by
  have eqsum (i t : ℕ) : (weakWords p i t).card =
      ∑ x ∈ range (p^i), if strong p i x < t then 1 else 0 := by simp [weakWords]
  rw [eqsum]
  induction m generalizing b with
  | zero => cases b <;> simp [strong,wordCount]
  | succ m ih =>
    cases b with
    | zero => simp [wordCount]
    | succ b =>
      rw [pow_succ,sumBlocks]
      have row (i : ℕ) : (∑ j ∈ range p, if strong p (m+1) (i*p+j)<b+1 then 1 else 0) =
          (p+1)/2*(if strong p m i<b+1 then 1 else 0)+(p-(p+1)/2)*(if strong p m i<b then 1 else 0) := by
        rw [←digit_partition]
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have hdiv : (i*p+j)/p=i := by rw [mul_comm i p,Nat.mul_add_div hp,Nat.div_eq_of_lt hj',Nat.add_zero]
        simp only [strong,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj',hdiv]
        by_cases h : 2*j<p
        · simp [h,show ¬p≤2*j by omega]
        · simp [h,show p≤2*j by omega,show (1+strong p m i≤b) ↔ strong p m i<b by omega]
      simp_rw [row]
      rw [sum_add_distrib,←mul_sum,←mul_sum,ih,ih]; rfl

/-- Positive-base floors choose the longest complete p-adic block available at H.
The sum retains the exact cutoff for every j and p separately. -/
def finiteBound (L H : ℕ) := ∑ z ∈ (range L) ×ˢ (oddBand L),
  let p := z.2
  let m := Nat.log p H
  (H/p^m+1)*wordCount p m (Nat.log p (2*z.1-1))

theorem finite_bound {L M H a d : ℕ} (hwidth : Width L M) (ha : M≤a) (hd : 0<d) :
    (failIndices L M H a d).card ≤ finiteBound L H := by
  classical
  let P := (range L) ×ˢ (oddBand L)
  let row (z : ℕ×ℕ) := sparse z.2 (Nat.log z.2 (2*z.1-1)) H (a-z.1) d
  have sub : failIndices L M H a d ⊆ P.biUnion row := by
    intro i hi
    obtain ⟨hi,hw,⟨j,hj⟩⟩ := mem_filter.mp hi
    obtain ⟨hjl,hnot⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hjl
    obtain ⟨p,s,hp,ho,hdef,hs,hjs,hpow⟩ := failed_top_site hwidth (n:=a+d*i) (by omega) hj' hw hnot
    have hv : 0<(a+d*i-j).factorization p := by omega
    have hpos : 0<2*s-1 := by omega
    have hcap := Nat.le_of_dvd hpos hpow
    have hpmax := Nat.le_of_dvd hpos ((dvd_pow_self p hv.ne').trans hpow)
    have hmem : p∈oddBand L := mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
    have he : a-j+d*i=a+d*i-j := by have := hwidth.1; omega
    apply mem_biUnion.mpr
    refine ⟨(j,p),mem_product.mpr ⟨hjl,hmem⟩,mem_filter.mpr ⟨hi,?_⟩⟩
    change (a-j+d*i).centralBinom.factorization p < Nat.log p (2*j-1)
    rw [he]
    exact hdef.trans_le (Nat.le_log_of_pow_le hp.one_lt (hcap.trans (by omega)))
  apply ((card_le_card sub).trans card_biUnion_le).trans
  apply sum_le_sum
  intro z hz
  have hpr := Nat.prime_of_mem_primesLE (mem_of_mem_erase (mem_product.mp hz).2)
  have hf := progression_fibers hpr (Nat.log z.2 H) (Nat.log z.2 (2*z.1-1)) H (a-z.1) d hd
  rw [wordCount_exact hpr.pos] at hf
  exact hf

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.wordCount_exact
#print axioms Erdos396.ShortWindow.finite_bound
