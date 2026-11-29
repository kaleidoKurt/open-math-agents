import SameWidth
import QuadraticCoprime

/-! When the high-valuation residue classes have large reduced period, one can
keep the entire descending width. All exceptions, including the prime two, are counted. -/
namespace Erdos396.ShortWindow
open Finset

theorem same_width_extract {L a d H T b m : ℕ} (ha : L≤a) (hd : 0<d)
    (hm : (2*L+1)^m≤H) (hT : 0<T) (hTH : T≤H)
    (hper : ∀ z∈sitePairs L, (z.2^b).gcd d ∣ a-z.1 → T≤highPeriod (z.2^b) d)
    (largeBudget : 4*(sitePairs L).card ≤ T)
    (smallBudget : 4*(sitePairs L).card*2^b*5^m < 6^m)
    (h : ∀ i<H, (a+d*i).descFactorial L ∣ (a+d*i).centralBinom) :
    ∃ i<H, ∀ j<L, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  have high := high_rows_bound hTH hper
  have low := low_rows_bound (a:=a) (b:=b) hd hm
  have hH := hT.trans_le hTH
  have hh : 2*(highRows L H a d b).card ≤ H := by
    apply Nat.le_of_mul_le_mul_left (c:=T) _ hT
    calc
      _ = 2*(T*(highRows L H a d b).card) := by ring
      _ ≤ 2*((sitePairs L).card*(2*H)) := Nat.mul_le_mul_left 2 high
      _ = (4*(sitePairs L).card)*H := by ring
      _ ≤ _ := Nat.mul_le_mul_right H largeBudget
  have hl : 2*(lowRows L H a d b).card < H := by
    apply Nat.lt_of_mul_lt_mul_left (a:=6^m)
    calc
      _ = 2*(6^m*(lowRows L H a d b).card) := by ring
      _ ≤ 2*((sitePairs L).card*(2*H*2^b*5^m)) := Nat.mul_le_mul_left 2 low
      _ = (4*(sitePairs L).card*2^b*5^m)*H := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right smallBudget hH
  apply extract_of_count (M:=L) _ h
  have hs := (card_le_card (same_width_cover ha H d b)).trans (card_union_le ..)
  omega

def fullBits (L : ℕ) := Nat.log 2 (2*L+1)+1
def fullDepth (L : ℕ) := 4*(5*fullBits L+2)
def fullLength (L : ℕ) := (2*L+1)^fullDepth L

private theorem pair_count (L : ℕ) : (sitePairs L).card ≤ L*(2*L+1) := by
  have hp : (Nat.primesLE (2*L)).card ≤ 2*L+1 := by
    apply (card_le_card (show Nat.primesLE (2*L) ⊆ range (2*L+1) from ?_)).trans (by simp)
    intro p h
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp h).1)
  simpa [sitePairs] using Nat.mul_le_mul_left L hp

/-- Full-width extraction also permits a nonunit step wherever the translated
class is absent, or its reduced period still exceeds (2L+1)^3. -/
theorem same_width_reduced_period {L a d H : ℕ} (ha : L≤a) (hd : 0<d) (hH : fullLength L≤H)
    (hper : ∀ z∈sitePairs L, (z.2^(3*fullBits L)).gcd d ∣ a-z.1 →
      (2*L+1)^3 ≤ highPeriod (z.2^(3*fullBits L)) d)
    (h : ∀ i<H, (a+d*i).descFactorial L ∣ (a+d*i).centralBinom) :
    ∃ i<H, ∀ j<L, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  let q := 2*L+1
  let s := fullBits L
  have hq : 0<q := by dsimp [q]; omega
  have hqs : q<2^s := Nat.lt_pow_succ_log_self (by decide) _
  have hpairs := pair_count L
  have hcount : (sitePairs L).card < (2^s)^2 := by
    apply lt_of_le_of_lt (hpairs.trans (Nat.mul_le_mul_right q (show L≤q by dsimp [q]; omega)))
    simpa only [←pow_two] using (Nat.pow_lt_pow_left hqs (by decide : 2≠0))
  have hmax : 4*(sitePairs L).card ≤ q^3 := by
    apply (Nat.mul_le_mul_left 4 hpairs).trans
    dsimp [q]; nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)]
  have hs : 4*(sitePairs L).card*2^(3*s) < 2^(5*s+2) := by
    calc
      _ < 4*(2^s)^2*2^(3*s) := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_left hcount (by decide)) (by positivity)
      _ = _ := by rw [←pow_mul,show 5*s+2=2+s*2+3*s by omega,pow_add,pow_add]; ring
  have hg : 2^(5*s+2)*5^(fullDepth L) ≤ 6^(fullDepth L) := by
    change 2^(5*s+2)*5^(4*(5*s+2)) ≤ 6^(4*(5*s+2))
    rw [pow_mul 5 4 _,pow_mul 6 4 _,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hTH : q^3 ≤ H := (Nat.pow_le_pow_right hq (show 3≤fullDepth L by dsimp [fullDepth]; omega)).trans hH
  exact same_width_extract ha hd hH (pow_pos hq 3) hTH hper hmax
    ((Nat.mul_lt_mul_of_pos_right hs (by positivity)).trans_le hg) h

theorem same_width_coprime {L a d H : ℕ} (ha : L≤a) (hd : 0<d) (hH : fullLength L≤H)
    (cop : ∀ p∈Nat.primesLE (2*L), ¬p∣d)
    (h : ∀ i<H, (a+d*i).descFactorial L ∣ (a+d*i).centralBinom) :
    ∃ i<H, ∀ j<L, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  apply same_width_reduced_period ha hd hH _ h
  intro z hz _
  have hmem := (mem_product.mp hz).2
  have hp := Nat.prime_of_mem_primesLE hmem
  have hc := (hp.coprime_iff_not_dvd.mpr (cop _ hmem)).pow_left (3*fullBits L)
  rw [highPeriod,hc.gcd_eq_one,Nat.div_one]
  have hlog : 2*L+1 ≤ 2^fullBits L := (Nat.lt_pow_succ_log_self (by decide) _).le
  calc
    _ ≤ (2^fullBits L)^3 := Nat.pow_le_pow_left hlog _
    _ = 2^(3*fullBits L) := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hp.two_le _

/-- Exact catalogue equivalence at the same width, with a single supplied progression
of the indicated length. Step-one progressions supply the forward implication. -/
theorem erdos727_iff_same_width_coprime :
    (type_of% @Erdos727.erdos_727) ↔ ∀ L : ℕ, ∃ a d : ℕ, L≤a ∧ 0<d ∧
      (∀ p∈Nat.primesLE (2*L), ¬p∣d) ∧ ∀ i<fullLength L,
      (a+d*i).descFactorial L ∣ (a+d*i).centralBinom := by
  constructor
  · intro h L
    obtain ⟨a,ha,hP⟩ := Erdos396.CongruenceSupply.consecutive h L (fullLength L)
    refine ⟨a,1,ha,by decide,fun p hp => (Nat.prime_of_mem_primesLE hp).not_dvd_one,?_⟩
    intro i hi
    simpa only [one_mul] using (hP i hi).2
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro L
    obtain ⟨a,d,ha,hd,hc,hP⟩ := h L
    obtain ⟨i,_,hg⟩ := same_width_coprime ha hd le_rfl hc hP
    let n := a+d*i
    have hn : L≤n := by dsimp [n]; omega
    refine ⟨n-L,?_⟩
    intro j hj
    have he : n-(L-1-j)=n-L+j+1 := by omega
    simpa only [←he] using hg (L-1-j) (by omega)

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.same_width_reduced_period
#print axioms Erdos396.ShortWindow.erdos727_iff_same_width_coprime
