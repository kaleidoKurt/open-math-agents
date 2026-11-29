import SameWidth

/-! A valuation on one affine form and Kummer carries on an independently chosen
affine form. The bounds are uniform in both translations and in the positive
slope of the carry form. No coprimality hypothesis on either slope is used. -/
namespace Erdos396.MixedAffine
open Finset Erdos396.ShortWindow

def failures (p e A B C D H : ℕ) := (range H).filter fun n =>
  (C+D*n).centralBinom.factorization p < e*(A+B*n).factorization p

theorem finite_split {p : ℕ} (hp : p.Prime) (e A B C D H t : ℕ) :
    failures p e A B C D H ⊆ highSites (p^t) H A B ∪ sparse p (e*t) H C D := by
  intro i hi
  obtain ⟨hir,hfail⟩ := mem_filter.mp hi
  by_cases hval : t≤(A+B*i).factorization p
  · apply mem_union_left
    by_cases hz : A+B*i=0
    · exact mem_filter.mpr ⟨hir,by simp [hz]⟩
    exact mem_filter.mpr ⟨hir,(hp.pow_dvd_iff_le_factorization hz).mpr hval⟩
  · apply mem_union_right
    exact mem_filter.mpr ⟨hir,hfail.trans_le (Nat.mul_le_mul_left e (by omega))⟩

private theorem sparse_all {p : ℕ} (hp : p.Prime) (b m H a d : ℕ) (hd : 0<d)
    (hm : (max 3 p)^m≤H) : 6^m*(sparse p b H a d).card ≤ 2*H*2^b*5^m := by
  by_cases he : p=2
  · subst p
    have hs := low_rows_bound (L:=1) (b:=b) (a:=a) hd (show 3^m≤H from hm)
    have hpairs : sitePairs 1 = {(0,2)} := by decide +kernel
    simpa [lowRows,hpairs] using hs
  · exact short_site_bound hp he m b H a d hd ((Nat.pow_le_pow_left (le_max_right 3 p) m).trans hm)

/-- Prescribing a denominator K sets fully explicit cutoffs. The divisor slope B
is the only affine coefficient entering this threshold. -/
def valuationDepth (p B K : ℕ) := Nat.log p (4*(K+1)*B)+1
def carryDepth (p e B K : ℕ) := 4*(e*valuationDepth p B K + (Nat.log 2 (4*(K+1))+1))
def threshold (p e B K : ℕ) := max (4*(K+1)) ((max 3 p)^carryDepth p e B K)

theorem uniform_bound {p B : ℕ} (hp : p.Prime) (hB : 0<B) (e K : ℕ)
    (H : ℕ) (hH : threshold p e B K≤H) (A C D : ℕ) (hD : 0<D) :
    K*(failures p e A B C D H).card ≤ H := by
  let T := 4*(K+1)
  let t := valuationDepth p B K
  let m := carryDepth p e B K
  let v := highSites (p^t) H A B
  let s := sparse p (e*t) H C D
  have hT : 0<T := by dsimp [T]; omega
  have hTH : T≤H := (le_max_left ..).trans hH
  have hmH : (max 3 p)^m≤H := (le_max_right ..).trans hH
  have high : T*v.card≤2*H := by
    have hh := high_site_count (pow_pos hp.pos t) H A B
    by_cases hG : (p^t).gcd B ∣ A
    · rw [if_pos hG] at hh
      have hgb : (p^t).gcd B ≤ B := Nat.le_of_dvd hB (Nat.gcd_dvd_right ..)
      have hq : T*B ≤ p^t := (Nat.lt_pow_succ_log_self hp.one_lt (T*B)).le
      have hTq : T ≤ highPeriod (p^t) B := (Nat.le_div_iff_mul_le
        (Nat.gcd_pos_of_pos_left B (pow_pos hp.pos t))).mpr ((Nat.mul_le_mul_left T hgb).trans hq)
      calc
        _ ≤ T*(H/highPeriod (p^t) B+1) := Nat.mul_le_mul_left T hh
        _ = T*(H/highPeriod (p^t) B)+T := by ring
        _ ≤ highPeriod (p^t) B*(H/highPeriod (p^t) B)+T := Nat.add_le_add_right (Nat.mul_le_mul_right _ hTq) T
        _ ≤ 2*H := by have := Nat.mul_div_le H (highPeriod (p^t) B); omega
    · rw [if_neg hG] at hh
      change T*(highSites (p^t) H A B).card≤2*H
      rw [Nat.eq_zero_of_le_zero hh,Nat.mul_zero]; exact Nat.zero_le _
  have high' : 2*K*v.card≤H := by
    have hK : 4*K≤T := by dsimp [T]; omega
    have hh := (Nat.mul_le_mul_right v.card hK).trans high
    rw [show 4*K*v.card=2*(2*K*v.card) by ring] at hh
    omega
  have he : 4*K*2^(e*t)*5^m≤6^m := by
    let u := Nat.log 2 T+1
    have hu : 4*K≤2^u := (show 4*K≤T by dsimp [T]; omega).trans (Nat.lt_pow_succ_log_self (by decide) T).le
    have hbound : 4*K*2^(e*t) ≤ 2^(e*t+u) := by
      rw [pow_add,mul_comm]; exact Nat.mul_le_mul_left _ hu
    apply (Nat.mul_le_mul_right (5^m) hbound).trans
    change 2^(e*t+u)*5^(4*(e*t+u)) ≤ 6^(4*(e*t+u))
    rw [pow_mul 5 4 _,pow_mul 6 4 _,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have low := sparse_all hp (e*t) m H C D hD hmH
  have low' : 2*K*s.card ≤ H := by
    apply Nat.le_of_mul_le_mul_left (c:=6^m) _ (by positivity)
    calc
      _ = 2*K*(6^m*s.card) := by ring
      _ ≤ 2*K*(2*H*2^(e*t)*5^m) := Nat.mul_le_mul_left _ low
      _ = (4*K*2^(e*t)*5^m)*H := by ring
      _ ≤ _ := Nat.mul_le_mul_right H he
  have hs : (failures p e A B C D H).card≤v.card+s.card :=
    (card_le_card (finite_split hp e A B C D H t)).trans (card_union_le ..)
  apply (Nat.mul_le_mul_left K hs).trans
  rw [Nat.mul_add]
  rw [mul_assoc] at high' low'
  omega

end Erdos396.MixedAffine
#print axioms Erdos396.MixedAffine.uniform_bound
