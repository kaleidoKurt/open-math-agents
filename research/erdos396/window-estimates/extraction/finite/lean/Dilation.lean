import Mathlib

/-! The nineteen consecutive indices from 46 to 64 fail their own-site tests,
while their common multiples by the specified dilation all pass. The scaled
integer certificate uses Kummer's formula and a short complete list of possible
prime factors. This follows the prime-product method used by Genbox and Salofe
for the explicit consecutive-window certificates. -/
namespace Erdos396.Dilation
open Finset

def dilation : ℕ := 121995026983983

private def primes : Finset ℕ :=
  {2,3,5,7,11,13,17,19,23,29,31,37,47,53,59,61,1000003,1099051}

private def carries (p n : ℕ) :=
  ((Ico 1 (Nat.log p (n+n)+1)).filter fun j=>p^j≤n%p^j+n%p^j).card

private theorem valuation {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.centralBinom.factorization p=carries p n := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  rfl

private abbrev certified (x : ℕ) := x=(∏ p∈primes,p^(padicValNat p x)) ∧
  ∀ p∈primes,padicValNat p x≤carries p x

set_option maxRecDepth 6000

private theorem primes_ok : ∀ p∈primes,p.Prime := by norm_num [primes]

private theorem from_certificate (x : ℕ) (h : certified x) : x∣x.centralBinom := by
  conv_lhs => rw [h.1]
  rw [←Finset.lcm_eq_prod (f:=fun p=>p^(padicValNat p x))]
  · apply Finset.lcm_dvd
    intro p hp
    apply ((primes_ok p hp).pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mpr
    rw [valuation (primes_ok p hp)]
    exact h.2 p hp
  · intro p hp q hq hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (primes_ok p hp) (primes_ok q hq)).mpr hne)

private theorem scaled_table : ∀ s∈Icc 46 64,certified (s*dilation) := by decide +kernel

private def central (s : ℕ) := (2*s).factorial/(s.factorial^2)

private theorem central_eq (s : ℕ) : central s=s.centralBinom := by
  change (2*s).factorial/(s.factorial^2)=_
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,pow_two]
  simpa only [mul_assoc] using (Nat.add_choose_mul_factorial_mul_factorial s s).symm

private theorem normalized_table : ∀ s∈Icc 46 64,¬s∣central s := by decide +kernel

theorem nineteen_sites (s : ℕ) (hl : 46 ≤ s) (hu : s ≤ 64) :
    s*dilation ∣ (s*dilation).centralBinom ∧ ¬s∣s.centralBinom := by
  have hm := mem_Icc.mpr ⟨hl,hu⟩
  exact ⟨from_certificate _ (scaled_table s hm),by
    rw [←central_eq]; exact normalized_table s hm⟩

/-- The ordinary descending product at the normalized endpoint also fails.
At 2 its demand is 22 copies, and the central binomial coefficient has one. -/
theorem normalized_window :
    ((64:ℕ).descFactorial 19).factorization 2 = 22 ∧
      (64:ℕ).centralBinom.factorization 2=1 ∧ ¬(64:ℕ).descFactorial 19∣(64:ℕ).centralBinom := by
  refine ⟨?_,?_,?_⟩
  · rw [Nat.factorization_def _ Nat.prime_two]; decide +kernel
  · rw [valuation Nat.prime_two]; decide +kernel
  · rw [←central_eq]; decide +kernel

/-- Each normalized endpoint fails its own ordinary width-19 window. -/
theorem normalized_windows (s : ℕ) (hl : 46 ≤ s) (hu : s ≤ 64) :
    ¬s.descFactorial 19 ∣ s.centralBinom := by
  intro hw
  apply (nineteen_sites s hl hu).2
  refine Dvd.dvd.trans ?_ hw
  rw [Nat.descFactorial_eq_prod_range]
  simpa using (Finset.dvd_prod_of_mem (fun i : ℕ => s-i)
    (show 0 ∈ range 19 from mem_range.mpr (by decide)))

end Erdos396.Dilation

example : (∀ s : ℕ,46 ≤ s → s ≤ 64 →
    s*121995026983983∣(s*121995026983983).centralBinom ∧ ¬s∣s.centralBinom) ∧
    ¬(64:ℕ).descFactorial 19∣(64:ℕ).centralBinom :=
  ⟨@_root_.Erdos396.Dilation.nineteen_sites,_root_.Erdos396.Dilation.normalized_window.2.2⟩

#print axioms Erdos396.Dilation.nineteen_sites
#print axioms Erdos396.Dilation.normalized_window
#print axioms Erdos396.Dilation.normalized_windows
