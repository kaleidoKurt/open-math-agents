import ReflectedSelf
import IntervalDeficiency

/-! A finite residue-table certificate for finding three actual self-dividing sites
in every ordinary descending witness of a sufficiently large width. -/
namespace Erdos396.ReflectedSelf
open Finset Erdos396.AnchorCrossing Erdos396.TopWindow

/-- The anchor carry count is certified using only its first h base-p digits.
At h=0 this is the test from the residue and the small integer b alone. -/
def WordPass (h n j : ℕ) : Prop := ∀ b ∈ range j, ∀ p ∈ (2*b+1).primeFactors,
  p^(Nat.log p (2*j-1)+1) ∣ 2*(n-j+b)+1 →
  (2*b+1).factorization p ≤ carries p ((n-j+b)%p^h)+carries p b

theorem site_of_word {T M n j h : ℕ} (hT : Width T M) (hn : M≤n) (hj : j<T)
    (hw : n.descFactorial M ∣ n.centralBinom) (ht : WordPass h n j) :
    n-j ∣ (n-j).centralBinom := by
  apply (site_iff_fixed_test hT hn hj hw).mpr
  intro b hb p hp hd
  exact (ht b hb p hp hd).trans (Nat.add_le_add_right
    (Erdos396.IntervalDeficiency.carries_low_word (Nat.prime_of_mem_primeFactors hp) _ h) _)

/-- One modulus simultaneously records every congruence and every tested
low word at the top T sites. -/
def tablePeriod (T h : ℕ) := ∏ p ∈ Nat.primesLE (2*T-3), p^max (Nat.log p (2*T-3)+1) h

theorem tablePeriod_pos (T h : ℕ) : 0 < tablePeriod T h :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem word_periodic {T h n j : ℕ} (hj : j<T) (hn : j≤n) (s : ℕ) :
    WordPass h (n+tablePeriod T h*s) j ↔ WordPass h n j := by
  let Q := tablePeriod T h
  have common (b : ℕ) (hb : b ∈ range j) (p : ℕ) (hp : p ∈ (2*b+1).primeFactors) :
      (p^(Nat.log p (2*j-1)+1) ∣ 2*(n+Q*s-j+b)+1 ↔
       p^(Nat.log p (2*j-1)+1) ∣ 2*(n-j+b)+1) ∧
      (n+Q*s-j+b)%p^h = (n-j+b)%p^h := by
    obtain ⟨prime,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    have hbj := mem_range.mp hb
    have hmax := Nat.le_of_dvd (by omega : 0<2*b+1) hpd
    have hmem : p ∈ Nat.primesLE (2*T-3) := Nat.mem_primesLE.mpr ⟨by omega,prime⟩
    have hdiv : p^max (Nat.log p (2*T-3)+1) h ∣ Q := dvd_prod_of_mem _ hmem
    have hq : p^(Nat.log p (2*j-1)+1) ∣ Q := by
      apply Dvd.dvd.trans _ hdiv
      apply Nat.pow_dvd_pow
      exact (Nat.succ_le_succ (Nat.log_mono_right (b:=p) (show 2*j-1 ≤ 2*T-3 by omega))).trans (le_max_left ..)
    have hd : p^h ∣ Q := (Nat.pow_dvd_pow p (le_max_right ..)).trans hdiv
    have hm : n+Q*s-j+b = n-j+b+Q*s := by omega
    rw [hm,show 2*(n-j+b+Q*s)+1=2*(n-j+b)+1+2*(Q*s) by ring]
    constructor
    · have hds : p^(Nat.log p (2*j-1)+1) ∣ 2*(Q*s) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hq s) 2
      exact ⟨fun ht => by simpa using Nat.dvd_sub ht hds,fun ht => dvd_add ht hds⟩
    · exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd s)).add_left (n-j+b)).trans (by simpa only [Nat.add_zero] using (Nat.ModEq.refl (n-j+b) : n-j+b ≡ n-j+b [MOD p^h]))
  constructor
  · intro ht b hb p hp hd
    have hh := common b hb p hp
    have hu := ht b hb p hp (hh.1.mpr hd)
    rwa [hh.2] at hu
  · intro ht b hb p hp hd
    have hh := common b hb p hp
    rw [hh.2]
    exact ht b hb p hp (hh.1.mp hd)

/-- A proof of the displayed completely finite table is sufficient for
unconditional extraction. The offset choice may vary by residue row. -/
theorem three_of_finite_table (T h : ℕ)
    (table : ∀ r ∈ range (tablePeriod T h), ∃ j : ℕ, j+3 ≤ T ∧ ∀ i < 3, WordPass h (T+r) (j+i))
    {M n : ℕ} (hT : Width T M) (hn : M ≤ n) (hw : n.descFactorial M ∣ n.centralBinom) :
    ∃ j : ℕ, j+3 ≤ T ∧ ∀ i < 3, n-(j+i) ∣ (n-(j+i)).centralBinom := by
  let Q := tablePeriod T h
  let r := (n-T)%Q
  let s := (n-T)/Q
  have hr : r < Q := Nat.mod_lt _ (tablePeriod_pos T h)
  have he := Nat.mod_add_div (n-T) Q
  have hen : T+r+Q*s=n := by have := hT.1; dsimp [r,s]; omega
  obtain ⟨j,hj,hrow⟩ := table r (mem_range.mpr hr)
  refine ⟨j,hj,?_⟩
  intro i hi
  apply site_of_word hT hn (by omega : j+i<T) hw (h:=h)
  rw [←hen]
  exact (word_periodic (T:=T) (h:=h) (n:=T+r) (by omega : j+i<T) (by omega) s).mpr (hrow i hi)

end Erdos396.ReflectedSelf
#print axioms Erdos396.ReflectedSelf.word_periodic
#print axioms Erdos396.ReflectedSelf.three_of_finite_table
