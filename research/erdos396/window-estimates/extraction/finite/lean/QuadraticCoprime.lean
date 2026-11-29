import CoprimeAnchors
import Short727
import ConsecutiveSupply

/-! A quadratic progression criterion for the exact Erdős 727 proposition. -/

namespace Erdos396.ShortWindow
open Finset Erdos396.TopWindow Erdos396.Progression

private theorem growth (p k : ℕ) (hp : 3≤p) :
    (k+5)^2 ≤ 9*p^(k+1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [pow_succ p (k+1)]
    have hg : (k+1+5)^2 ≤ 3*(k+5)^2 := by
      rw [show 3*(k+5)^2=(k+1+5)^2+(2*k^2+18*k+39) by ring]; omega
    calc
      _ ≤ 3*(k+5)^2 := hg
      _ ≤ 3*(9*p^(k+1)) := Nat.mul_le_mul_left _ ih
      _ ≤ 9*(p^(k+1)*p) := by nlinarith [Nat.mul_le_mul_left (9*p^(k+1)) hp]

/-- At the universal width 3L−2, each usable anchor modulus is at least L². -/
theorem anchor_covers_quadratic (L p : ℕ) (hp : 3≤p) : L^2 ≤ anchorModulus (3*L-2) p := by
  by_cases h : L≤p
  · exact (Nat.pow_le_pow_left h 2).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  let k := (3*L-2)/p
  have hpos : 0<p := by omega
  have hfloor : 3 ≤ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  let z := k-3
  have he : k=z+3 := by dsimp [z]; omega
  have hrem := Nat.mod_lt (3*L-2) hpos
  have hsplit := Nat.mod_add_div (3*L-2) p
  change (3*L-2)%p+p*k=3*L-2 at hsplit
  have hl : 3*L ≤ (z+5)*p := by rw [he] at hsplit; nlinarith [Nat.sub_add_cancel (show 2≤3*L by omega)]
  have hs := Nat.pow_le_pow_left hl 2
  have hg := Nat.mul_le_mul_right (p^2) (growth p z hp)
  rw [mul_pow] at hs
  have hfinal : L^2 ≤ p^(z+3) := by
    rw [show z+3=(z+1)+2 by omega,pow_add]
    nlinarith
  change L^2 ≤ p^max 2 k
  rwa [max_eq_right (by omega : 2≤k),he]

theorem fewer_than_quadratic (L : ℕ) (hL : 0<L) : (anchorPairs L).card < L^2 := by
  have hcard : (anchorPairs L).card ≤ ((range (L-1)) ×ˢ (range L)).card := by
    apply card_le_card_of_injOn (fun z : ℕ×ℕ => (z.1/2,z.2))
    · intro z hz
      obtain ⟨hP,ht⟩ := mem_product.mp (mem_filter.mp hz).1
      have hh := (Nat.mem_primesLE.mp (mem_of_mem_erase hP)).1
      exact mem_product.mpr ⟨mem_range.mpr (by
        change z.1/2<L-1
        have := (Nat.prime_of_mem_primesLE (mem_of_mem_erase hP)).two_le
        omega),ht⟩
    · intro z hz y hy he
      have hpz := (mem_product.mp (mem_filter.mp hz).1).1
      have hpy := (mem_product.mp (mem_filter.mp hy).1).1
      have hoz := ((Nat.prime_of_mem_primesLE (mem_of_mem_erase hpz)).eq_two_or_odd).resolve_left (ne_of_mem_erase hpz)
      have hoy := ((Nat.prime_of_mem_primesLE (mem_of_mem_erase hpy)).eq_two_or_odd).resolve_left (ne_of_mem_erase hpy)
      have hq : z.1/2=y.1/2 := congrArg Prod.fst he
      have hy2 : (z.1/2,z.2).2=(y.1/2,y.2).2 := congrArg Prod.snd he
      exact Prod.ext (by omega) hy2
  rw [card_product,card_range,card_range] at hcard
  rw [pow_two]; exact hcard.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hL)

/-- With a step coprime to the finitely many possible odd primes, a quadratic
length suffices at the ordinary linear width. -/
theorem extract_quadratic_coprime {L a d : ℕ} (hL : 0<L) (ha : 3*L-2≤a)
    (cop : ∀ p∈oddBand L, ¬p∣d)
    (h : ∀ i<L^2, (a+d*i).descFactorial (3*L-2) ∣ (a+d*i).centralBinom) :
    ∃ i<L^2, ∀ j<L, a+d*i-j ∣ (a+d*i-j).centralBinom := by
  apply extract_of_count (M:=3*L-2) _ h
  apply (coprime_anchor_bound (triple_width L _ le_rfl) ha cop ?_).trans_lt (fewer_than_quadratic L hL)
  intro p hp
  have he := ne_of_mem_erase hp
  have := (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).two_le
  exact anchor_covers_quadratic L p (by omega)

/-- Exact Erdős 727 requires just one quadratic-length progression per width
whose step avoids the indicated odd primes. The forward direction uses step one. -/
theorem erdos727_iff_quadratic_coprime :
    (type_of% @Erdos727.erdos_727) ↔ ∀ L : ℕ, 0<L → ∃ a d : ℕ,
      3*L-2≤a ∧ 0<d ∧ (∀ p∈oddBand L, ¬p∣d) ∧
      ∀ i<L^2, (a+d*i).descFactorial (3*L-2) ∣ (a+d*i).centralBinom := by
  constructor
  · intro h L hL
    let M := 3*L-2
    obtain ⟨a,ha,hP⟩ := Erdos396.CongruenceSupply.consecutive h M (L^2)
    refine ⟨a,1,ha,by decide,fun p hp => (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).not_dvd_one,?_⟩
    intro i hi
    simpa only [one_mul] using (hP i hi).2
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro L
    by_cases hL : L=0
    · subst L; exact ⟨0,by omega⟩
    obtain ⟨a,d,ha,_,hc,hP⟩ := h L (by omega)
    obtain ⟨i,_,hgood⟩ := extract_quadratic_coprime (by omega) ha hc hP
    let n := a+d*i
    have hn : L≤n := by dsimp [n]; omega
    refine ⟨n-L,?_⟩
    intro j hj
    have he : n-(L-1-j)=n-L+j+1 := by omega
    simpa only [←he] using hgood (L-1-j) (by omega)

end Erdos396.ShortWindow
#print axioms Erdos396.ShortWindow.extract_quadratic_coprime

#print axioms Erdos396.ShortWindow.erdos727_iff_quadratic_coprime
