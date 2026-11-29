import Mathlib

/-! The second base-p carry at the irreducible fourth site of the
(1,5,7), center-two quartic. All terms and indices are natural numbers. -/
namespace Erdos396.QuarticFour
open Finset

def parameter (t : ℕ) := 384*t + 19
def start (t : ℕ) := 56623104*t^4 + 11206656*t^3 + 772608*t^2 + 21584*t + 207
def plusFactor (t : ℕ) := 36864*t^2 + 4032*t + 92
def minusFactor (t : ℕ) := 36864*t^2 + 3264*t + 54

theorem factor_pair (t : ℕ) :
    24 * start t = plusFactor t * minusFactor t ∧
      plusFactor t = minusFactor t + 2 * parameter t := by
  constructor <;> simp only [start, plusFactor, minusFactor, parameter] <;> ring

private theorem interval_carry {k P n : ℕ}
    (hL : (24*k+12)*P ≤ 24*n) (hU : 24*n < (24*k+24)*P) :
    P ≤ 2*(n%P) := by
  have hdiv := Nat.div_eq_of_lt_le (show k*P ≤ n by nlinarith) (show n < (k+1)*P by nlinarith)
  have hm := Nat.mod_add_div n P
  rw [hdiv] at hm
  nlinarith

private theorem unit_square {p : ℕ} (hp : p.Prime) (hl : 3 < p) : p^2 ≡ 1 [MOD 24] := by
  have h2 : ¬2∣p := fun h => (hp.eq_one_or_self_of_dvd _ h).elim (by omega) (by omega)
  have h3 : ¬3∣p := fun h => (hp.eq_one_or_self_of_dvd _ h).elim (by omega) (by omega)
  have ht : ∀ x ∈ range 24, ¬ 2 ∣ x → ¬ 3 ∣ x → x^2%24=1 := by decide
  have ht' := ht (p%24) (mem_range.mpr (Nat.mod_lt _ (by decide)))
    (by omega) (by omega)
  change p^2%24=1
  simpa [Nat.pow_mod] using ht'

private theorem hit_residue {p b f r : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hf : p*b=f) (hr : f^2 ≡ r [MOD 24]) : b^2 ≡ r [MOD 24] := by
  have h := (unit_square hp hl).mul_right (b^2)
  rw [one_mul,←mul_pow,hf] at h
  exact h.symm.trans hr

private theorem plus_residue (t : ℕ) : (plusFactor t)^2 ≡ 16 [MOD 24] := by
  have h : plusFactor t ≡ 20 [MOD 24] := by unfold Nat.ModEq plusFactor; omega
  exact (h.pow 2).trans (by decide)
private theorem minus_residue (t : ℕ) : (minusFactor t)^2 ≡ 12 [MOD 24] := by
  have h : minusFactor t ≡ 6 [MOD 24] := by unfold Nat.ModEq minusFactor; omega
  exact (h.pow 2).trans (by decide)

theorem second_carry {t p : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hsize : (parameter t)^3 ≤ p^2) (hd : p ∣ start t) :
    p^2 ≤ 2 * (start t % p^2) := by
  obtain ⟨hfac,hdiff⟩ := factor_pair t
  have hprod : p ∣ plusFactor t * minusFactor t := hfac ▸ (hd.mul_left 24)
  have hmax : 2 * parameter t * plusFactor t < (parameter t)^3 := by
    unfold parameter plusFactor
    ring_nf
    omega
  rcases hp.dvd_mul.mp hprod with h | h
  · obtain ⟨b,hb⟩ := h
    have hrem := hit_residue hp hl hb.symm (plus_residue t)
    change b^2 % 24 = 16 at hrem
    have he := Nat.mod_add_div (b^2) 24
    rw [hrem] at he
    have hsm : 2 * parameter t * b < p := by
      apply Nat.lt_of_mul_lt_mul_left (a:=p)
      rw [hb] at hmax
      nlinarith
    have heq : 24 * start t + (2*parameter t*b)*p = b^2*p^2 := by
      rw [hb] at hdiff hfac
      nlinarith [congrArg (fun z => p*b*z) hdiff]
    apply interval_carry (k:=b^2/24)
    · nlinarith [Nat.mul_le_mul_right p hsm.le,congrArg (fun z => z*p^2) he]
    · nlinarith [sq_pos_of_pos hp.pos,congrArg (fun z => z*p^2) he]
  · obtain ⟨b,hb⟩ := h
    have hrem := hit_residue hp hl hb.symm (minus_residue t)
    change b^2 % 24 = 12 at hrem
    have he := Nat.mod_add_div (b^2) 24
    rw [hrem] at he
    have hsm : 2 * parameter t * b < p := by
      apply Nat.lt_of_mul_lt_mul_left (a:=p)
      rw [hdiff,hb] at hmax
      nlinarith
    have heq : 24 * start t = b^2*p^2 + (2*parameter t*b)*p := by
      rw [hdiff,hb] at hfac
      nlinarith
    apply interval_carry (k:=b^2/24)
    · nlinarith [congrArg (fun z => z*p^2) he]
    · nlinarith [Nat.mul_le_mul_right p hsm.le,sq_pos_of_pos hp.pos,congrArg (fun z => z*p^2) he]

theorem fourth_site_prime {t p : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hsize : (parameter t)^3 ≤ p^2) (hd : p ∣ start t) :
    p ∣ (start t).centralBinom := by
  have hc := second_carry hp hl hsize hd
  apply hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _ ) |>.mpr
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply Finset.card_pos.mpr
  refine ⟨2,mem_filter.mpr ⟨mem_Ico.mpr ⟨by decide,?_⟩,?_⟩⟩
  · apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le hp.one_lt
    have := Nat.mod_le (start t) (p^2)
    omega
  · omega

/-- Every prime above the indicated threshold meets the full local demand
of the additional site, including its complete exponent. -/
theorem fourth_site_valuation {t p : ℕ} (hp : p.Prime) (hl : 3 < p)
    (hs : (parameter t)^3 ≤ p^2) :
    (start t).factorization p ≤ (start t).centralBinom.factorization p := by
  by_cases hd : p ∣ start t
  · have hpass := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mp
      (fourth_site_prime hp hl hs hd)
    apply le_trans _ hpass
    have hpos : 0 < start t := by unfold start; positivity
    by_contra! hh
    have hsq := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr (show 2 ≤ (start t).factorization p by omega)
    obtain ⟨hf,he⟩ := factor_pair t
    have hprod : p^2 ∣ plusFactor t * minusFactor t := hf ▸ hsq.mul_left 24
    have hfacsize : plusFactor t < p^2 := lt_of_lt_of_le (by
      unfold parameter plusFactor
      ring_nf
      omega) hs
    have hsmall : 2*parameter t < p := by
      by_contra! h
      have hsqle := Nat.pow_le_pow_left h 2
      have hineq : (2*parameter t)^2 < (parameter t)^3 := by
        unfold parameter
        ring_nf
        omega
      omega
    have hpos1 : 0 < plusFactor t := by unfold plusFactor; positivity
    have hpos2 : 0 < minusFactor t := by unfold minusFactor; positivity
    by_cases hplus : p ∣ plusFactor t
    · have hn : ¬p ∣ minusFactor t := by
        intro hm
        have hpdelta : p ∣ 2 * parameter t := (Nat.dvd_add_iff_right hm).mpr (he ▸ hplus)
        exact (Nat.not_dvd_of_pos_of_lt (by unfold parameter; positivity) hsmall) hpdelta
      have hc := (hp.coprime_iff_not_dvd.mpr hn).pow_left 2
      exact (Nat.not_dvd_of_pos_of_lt hpos1 hfacsize) (hc.dvd_of_dvd_mul_right hprod)
    · have hc := (hp.coprime_iff_not_dvd.mpr hplus).pow_left 2
      exact (Nat.not_dvd_of_pos_of_lt hpos2 (by omega)) (hc.dvd_of_dvd_mul_left hprod)
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end Erdos396.QuarticFour
#print axioms Erdos396.QuarticFour.fourth_site_prime

example (t p : ℕ) (hp : p.Prime) (hl : 3 < p) (hs : (384*t+19)^3 ≤ p^2) :
    (56623104*t^4+11206656*t^3+772608*t^2+21584*t+207).factorization p ≤
      (56623104*t^4+11206656*t^3+772608*t^2+21584*t+207).centralBinom.factorization p :=
  _root_.Erdos396.QuarticFour.fourth_site_valuation hp hl hs
#print axioms Erdos396.QuarticFour.fourth_site_valuation
