import ShortProgression

namespace Erdos396.ShortWindow
open Finset Erdos396.TopWindow

def failIndices (L M H a d : ℕ) := (range H).filter (fun i =>
  (a+d*i).descFactorial M ∣ (a+d*i).centralBinom ∧
  ((range L).filter (fun j => ¬ a+d*i-j ∣ (a+d*i-j).centralBinom)).Nonempty)

/-- Count only genuine descending endpoints with at least one failed top site.
Each pair of offset and prime contributes a finite progression bound. -/
theorem window_bound {L M H a d m : ℕ} (hwidth : Width L M) (ha : M≤a) (hd : 0<d)
    (hm : (2*L+1)^m≤H) :
    6^m*(failIndices L M H a d).card ≤
      (L*(oddBand L).card)*(2*H*2^(Nat.log 2 (2*L+1))*5^m) := by
  classical
  let b := Nat.log 2 (2*L+1)
  let P := (range L) ×ˢ (oddBand L)
  let row (z : ℕ×ℕ) := sparse z.2 b H (a-z.1) d
  have hsub : failIndices L M H a d ⊆ P.biUnion row := by
    intro i hi
    obtain ⟨hi,hw,⟨j,hj⟩⟩ := mem_filter.mp hi
    obtain ⟨hjl,hnot⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hjl
    obtain ⟨p,s,hp,ho,hdef,hs,hjs,hpow⟩ :=
      failed_top_site hwidth (n:=a+d*i) (by omega) hj' hw hnot
    have hv : 0<(a+d*i-j).factorization p := by omega
    have hpos : 0<2*s-1 := by omega
    have hcap := Nat.le_of_dvd hpos hpow
    have hpmax := Nat.le_of_dvd hpos ((dvd_pow_self p hv.ne').trans hpow)
    have hmem : p∈oddBand L := mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
    have hvb : (a+d*i-j).factorization p ≤ b :=
      Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left hp.two_le _).trans
        (hcap.trans (by omega)))
    have he : a-j+d*i=a+d*i-j := by have := hwidth.1; omega
    apply mem_biUnion.mpr
    refine ⟨(j,p),mem_product.mpr ⟨hjl,hmem⟩,mem_filter.mpr ⟨hi,?_⟩⟩
    change (a-j+d*i).centralBinom.factorization p < b
    rw [he]; exact hdef.trans_le hvb
  have rows (z : ℕ×ℕ) (hz : z∈P) : 6^m*(row z).card ≤ 2*H*2^b*5^m := by
    obtain ⟨ho,hp⟩ := mem_erase.mp (mem_product.mp hz).2
    obtain ⟨hpc,hpr⟩ := Nat.mem_primesLE.mp hp
    exact short_site_bound hpr ho m b H (a-z.1) d hd ((Nat.pow_le_pow_left (by omega) _).trans hm)
  calc
    _ ≤ 6^m*(∑ z ∈ P, (row z).card) :=
      Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ z ∈ P, 6^m*(row z).card := mul_sum ..
    _ ≤ ∑ _ ∈ P, 2*H*2^b*5^m := sum_le_sum rows
    _ = _ := by simp [P,b]

/-- Any natural-number check of the strict union-bound inequality suffices. -/
theorem extract {L M a d H m : ℕ} (hwidth : Width L M) (hd : 0<d)
    (hm : (2*L+1)^m≤H)
    (budget : 2*(L*(oddBand L).card)*2^(Nat.log 2 (2*L+1))*5^m < 6^m)
    (h : ∀ i<H, M≤a+d*i ∧ (a+d*i).descFactorial M ∣ (a+d*i).centralBinom) :
    ∃ i<H, ∀ j<L, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  classical
  have hpos : 0<H := (pow_pos (by omega : 0<2*L+1) _).trans_le hm
  have ha : M≤a := by simpa using (h 0 hpos).1
  have hb := window_bound hwidth ha hd hm
  by_contra! hn
  have he : failIndices L M H a d = range H := by
    ext i; constructor
    · exact fun hi => (mem_filter.mp hi).1
    · intro hi
      obtain ⟨j,hj,hno⟩ := hn i (mem_range.mp hi)
      exact mem_filter.mpr ⟨hi,(h i (mem_range.mp hi)).2,⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hno⟩⟩⟩
  rw [he,card_range] at hb
  have hlt := Nat.mul_lt_mul_of_pos_right budget hpos
  apply (not_lt_of_ge hb)
  calc
    _ = (2*(L*(oddBand L).card)*2^(Nat.log 2 (2*L+1))*5^m)*H := by ring
    _ < _ := hlt

def depth (L : ℕ) := 12*(Nat.log 2 (2*L+1)+1)
def sufficientLength (L : ℕ) := (2*L+1)^(depth L)

theorem sufficient_budget (L : ℕ) :
    2*(L*(oddBand L).card)*2^(Nat.log 2 (2*L+1))*5^(depth L) < 6^(depth L) := by
  let q := 2*L+1
  let s := Nat.log 2 q+1
  have hq : 0<q := by dsimp [q]; omega
  have ho : (oddBand L).card ≤ q := by
    apply (card_le_card (show oddBand L ⊆ range q from ?_)).trans (by simp)
    intro p hp
    have := (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).1
    exact mem_range.mpr (by dsimp [q]; omega)
  have hpair : 2*(L*(oddBand L).card) ≤ q*q := by
    calc
      _ = (2*L)*(oddBand L).card := by ring
      _ ≤ q*q := Nat.mul_le_mul (by dsimp [q]; omega) ho
  have hpow := Nat.pow_log_le_self 2 hq.ne'
  have hsize : 2*(L*(oddBand L).card)*2^(Nat.log 2 q) < 2^(3*s) := by
    calc
      _ ≤ (q*q)*q := Nat.mul_le_mul hpair hpow
      _ = q^3 := by ring
      _ < (2^s)^3 := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) q) (by decide)
      _ = _ := by rw [←pow_mul]; congr 1; omega
  have hg : 2^(3*s)*5^(depth L) ≤ 6^(depth L) := by
    have he : depth L = 4*(3*s) := by dsimp [depth,s,q]; omega
    rw [he,pow_mul 5 4 (3*s),pow_mul 6 4 (3*s),←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.mul_lt_mul_of_pos_right hsize (by positivity)).trans_le hg

/-- A progression length exp(O((log L)^2)) suffices for the actual top L sites. -/
theorem extract_quasipolynomial {L M a d H : ℕ} (hwidth : Width L M) (hd : 0<d)
    (hH : sufficientLength L≤H)
    (h : ∀ i<H, M≤a+d*i ∧ (a+d*i).descFactorial M ∣ (a+d*i).centralBinom) :
    ∃ i<H, ∀ j<L, a+d*i-j ∣ (a+d*i-j).centralBinom :=
  extract hwidth hd hH (sufficient_budget L) h

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.window_bound
#print axioms Erdos396.ShortWindow.extract_quasipolynomial
