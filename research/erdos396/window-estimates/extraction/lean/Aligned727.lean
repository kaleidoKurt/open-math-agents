import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3
import Mathlib
import FormalConjectures.ErdosProblems.«727»

/-! # Erdős 727 and long runs of self-dividing indices

The full Erdős 727 infinitude statement is equivalent to each of the registered
R4.H2 and R4.H2.R3.H2 conditions for Erdős 396, and to arbitrarily long runs
of positive integers `t` dividing `t.centralBinom`. It implies Erdős 396.
The factorial-square starts occur in arbitrarily long blocks and in every
residue class under these equivalent conditions.

GlobalARB's merged reduction proves the equivalences among the aligned endpoint,
long true runs, and long runs after omitting a fixed initial set of primes.
https://github.com/lefttosolve2/open-math-agents/pull/52970
We import and invoke those theorems. The finite large-prime sum argument below
is from mattdorman's registered R4 reduction. Plasma AI's fixed-width
density comparison L23 also gives the large-prime valuation identity. The new equivalence with Erdős 727 uses the
retained aligned endpoint, the reflected factorial valuation and a shifted block
of Kummer carries. The reverse inclusion uses nesting of factorial divisors. -/
namespace Erdos727.Aligned
open Finset

abbrev AlignedEndpoints := OMA.R_Erdos396_erdos_396_R4.H2
abbrev LargePrimeRuns := OMA.R_Erdos396_erdos_396_R4_H2_R3.H2
abbrev Original727 := type_of% @Erdos727.erdos_727
abbrev Original396 := type_of% @Erdos396.erdos_396
def Runs := ∀ L : ℕ, ∃ a : ℕ, ∀ j : ℕ, j < L → a+j+1 ∣ (a+j+1).centralBinom

/-- The odd factors in the central-binomial recurrence over `h` successive steps. -/
def oddProduct (n h : ℕ) := ∏ i ∈ Finset.range h, (2 * (n + i) + 1)

/-- The product of the `h` new window factors. -/
def newFactors (n h : ℕ) := (n + h).descFactorial h

private theorem newFactors_succ (n h : ℕ) :
    newFactors n (h + 1) = (n+h+1)*newFactors n h := by
  exact Nat.succ_descFactorial_succ (n+h) h

private theorem advance_central (n h : ℕ) :
    newFactors n h * (n+h).centralBinom = 2^h * oddProduct n h * n.centralBinom := by
  induction h with
  | zero => simp [newFactors, oddProduct]
  | succ h ih =>
    rw [newFactors_succ]
    change ((n+h+1)*newFactors n h)*(n+h+1).centralBinom = _
    rw [show ((n+h+1)*newFactors n h)*(n+h+1).centralBinom =
      newFactors n h * ((n+h+1)*(n+h+1).centralBinom) by ring, Nat.succ_mul_centralBinom_succ,
      show newFactors n h * (2 * (2*(n+h)+1) * (n+h).centralBinom) =
        2*(2*(n+h)+1) * (newFactors n h * (n+h).centralBinom) by ring, ih]
    simp only [oddProduct, Finset.prod_range_succ, pow_succ]
    ring

private theorem hit_new_factor {p n h : ℕ} (hp : p.Prime) (hd : p ∣ newFactors n h) :
    ∃ j < h, p ∣ n+j+1 := by
  induction h with
  | zero => simp [newFactors, hp.not_dvd_one] at hd
  | succ h ih =>
    rw [newFactors_succ, hp.dvd_mul] at hd
    rcases hd with h0 | h0
    · exact ⟨h, by omega, h0⟩
    · obtain ⟨j,hj,hj'⟩ := ih h0
      exact ⟨j, by omega, hj'⟩

/-- Any prime common to the new window and its odd numerator is at most `2*h-1`. -/
theorem common_prime_small {p n h : ℕ} (hp : p.Prime)
    (hd : p ∣ newFactors n h) (ho : p ∣ oddProduct n h) : p < 2*h := by
  obtain ⟨j,hj,hpj⟩ := hit_new_factor hp hd
  obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => 2*(n+i)+1)).mp ho
  have hi' : i < h := Finset.mem_range.mp hi
  have hdbl : p ∣ 2*(n+j+1) := dvd_mul_of_dvd_right hpj _
  have he : 2*(n+j+1) ≠ 2*(n+i)+1 := by omega
  rcases lt_or_gt_of_ne he with hl | hl
  · have hz := Nat.le_of_dvd (show 0 < (2*(n+i)+1) - 2*(n+j+1) by omega)
      (Nat.dvd_sub hpi hdbl)
    omega
  · have hz := Nat.le_of_dvd (show 0 < 2*(n+j+1) - (2*(n+i)+1) by omega)
      (Nat.dvd_sub hdbl hpi)
    omega

/-- Large primes dividing the descending window cannot divide any of the odd
numerator terms in the central-binomial recurrence. -/
private theorem square_check_of_large {p a L : ℕ} (hp : p.Prime) (hL : 0 < L)
    (hcut : 2*L < p) (h : newFactors a L ∣ (a+L).centralBinom) :
    2*(newFactors a L).factorization p ≤ a.centralBinom.factorization p := by
  by_cases hw : p ∣ newFactors a L
  · have hodd : ¬p ∣ oddProduct a L := fun hu => (common_prime_small hp hw hu).not_ge hcut.le
    have htwo : ¬p ∣ 2 := fun hu => by have := Nat.le_of_dvd (by decide : 0 < 2) hu; omega
    have hn : ¬p ∣ 2^L*oddProduct a L := fun hu =>
      (hp.dvd_mul.mp hu).elim (fun h => htwo (hp.dvd_of_dvd_pow h)) hodd
    have hsq : (newFactors a L)^2 ∣ 2^L*oddProduct a L*a.centralBinom := by
      rw [← advance_central,pow_two]
      exact Nat.mul_dvd_mul_left _ h
    have hpos : newFactors a L ≠ 0 := (Nat.descFactorial_pos.mpr (show L ≤ a+L by omega)).ne'
    have hv := (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hpos)).mpr
      (show 2*(newFactors a L).factorization p ≤ ((newFactors a L)^2).factorization p by
        simp [Nat.factorization_pow])
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
      ((hp.coprime_pow_of_not_dvd (m:=2*(newFactors a L).factorization p) hn).symm.dvd_mul_left.mp
        (hv.trans hsq))
  · simp [Nat.factorization_eq_zero_of_not_dvd hw]

/-- Any consecutive block of e forced Kummer inequalities contributes at least e. -/
theorem valuation_of_carry_interval {p m t e : ℕ} (hp : p.Prime)
    (h : ∀ k, 1 ≤ k → k ≤ e → p^(t+k) ≤ 2*(m % p^(t+k))) :
    e ≤ m.centralBinom.factorization p := by
  let b := max (t+e+1) (Nat.log p (m+m)+1)
  have hlog : Nat.log p (m+m) < b := by dsimp [b]; omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hs : Ico (t+1) (t+e+1) ⊆
      (Ico 1 b).filter (fun i => p^i ≤ m%p^i + m%p^i) := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    simpa only [show t+(i-t)=i by omega, two_mul] using h (i-t) (by omega) (by omega)
  simpa using Finset.card_le_card hs

theorem factorial_iff_square_window (a k : ℕ) :
    (a+k).factorial ^ 2 ∣ (2*a).factorial ↔ ((a+k).descFactorial k)^2 ∣ a.centralBinom := by
  have hw : a.factorial * (a+k).descFactorial k = (a+k).factorial := by
    simpa using (Nat.factorial_mul_descFactorial (by omega : k ≤ a+k))
  have hc : a.factorial^2 * a.centralBinom = (2*a).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    simpa only [pow_two, mul_comm, mul_left_comm, mul_assoc] using
      (Nat.add_choose_mul_factorial_mul_factorial a a)
  rw [← hw, ← hc, mul_pow, Nat.mul_dvd_mul_iff_left (by positivity)]

/-- A congruence `p^s ≥ 2c` followed by `e` valid powers in `p^(s+e) ∣ a+c`
forces at least `e` carries in the base-p addition `a+a`. -/
theorem shifted_carries {p a c s e : ℕ} (hp : p.Prime) (hc : 0<c)
    (hsize : 2*c ≤ p^s) (h : p^(s+e) ∣ a+c) : e ≤ a.centralBinom.factorization p := by
  apply valuation_of_carry_interval (t:=s) hp
  intro j hj hje
  let q := p^(s+j)
  have hq : 2*c ≤ q := hsize.trans (Nat.pow_le_pow_right hp.pos (by omega))
  have hd : q ∣ a+c := (Nat.pow_dvd_pow p (by omega : s + j ≤ s + e)).trans h
  have hm : a+c ≡ (q-c)+c [MOD q] := by
    rw [Nat.sub_add_cancel (by omega : c≤q)]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
  have hr₀ : a%q = (q-c)%q := Nat.ModEq.add_right_cancel' c hm
  have hr : a%q = q-c := hr₀.trans (Nat.mod_eq_of_lt (by omega))
  change q ≤ 2*(a%q)
  omega

/-- Reflection across a multiple of p^e preserves the p-valuation of each
nonzero offset smaller than p^e. -/
theorem reflected_valuation {p e m j : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hd : p^e ∣ m) (hj : 0<j) (hlt : j<p^e) :
    (m-j).factorization p = j.factorization p := by
  have hpow := Nat.le_of_dvd hm hd
  have hjm : j ≤ m := by omega
  have hpos : m-j ≠ 0 := by omega
  have equiv (k : ℕ) (hk : k≤e) : p^k ∣ m-j ↔ p^k ∣ j := by
    have hd' := (Nat.pow_dvd_pow p hk).trans hd
    exact ⟨fun h => (show m-(m-j)=j by omega) ▸ Nat.dvd_sub hd' h, fun h => Nat.dvd_sub hd' h⟩
  have hnj : ¬p^e ∣ j := fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hj h)
  have hnj' : ¬p^e ∣ m-j := fun h => hnj ((equiv e le_rfl).mp h)
  have hx : (m-j).factorization p < e := lt_of_not_ge (fun h => hnj' ((hp.pow_dvd_iff_le_factorization hpos).mpr h))
  have hy : j.factorization p < e := lt_of_not_ge (fun h => hnj ((hp.pow_dvd_iff_le_factorization hj.ne').mpr h))
  apply Nat.le_antisymm
  · exact (hp.pow_dvd_iff_le_factorization hj.ne').mp ((equiv _ hx.le).mp
      ((hp.pow_dvd_iff_le_factorization hpos).mpr le_rfl))
  · exact (hp.pow_dvd_iff_le_factorization hpos).mp ((equiv _ hy.le).mpr
      ((hp.pow_dvd_iff_le_factorization hj.ne').mpr le_rfl))

/-- Every prime valuation of the descending window equals that of L! when
the window starts immediately below a multiple of p^e and L<p^e. -/
theorem descending_valuation {p n e L : ℕ} (hp : p.Prime) (he : p^e ∣ n+1) (hL : L<p^e) :
    (n.descFactorial L).factorization p = L.factorial.factorization p := by
  have hpow := Nat.le_of_dvd (Nat.succ_pos n) he
  induction L with
  | zero => simp
  | succ L ih =>
    have eq := reflected_valuation hp (Nat.succ_pos n) he (Nat.succ_pos L) hL
    have hx : n+1-(L+1)=n-L := by omega
    rw [hx] at eq
    rw [Nat.descFactorial_succ,Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.descFactorial_pos.mpr (by omega)).ne',
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),Finsupp.add_apply,Finsupp.add_apply,
      ih (by omega),eq]

private lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) :
    n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

private lemma descFactorial_factorization_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.sum_range_succ, ← ih (by omega),
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

private lemma large_prime_sum_le {p k n B : ℕ} (hp : p.Prime)
    (hpk : k + 1 < p) (hkn : k < n)
    (hB : ∀ i : ℕ, i ≤ k → (n - i).factorization p ≤ B) :
    (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) ≤ B := by
  by_cases hex : ∃ i ∈ Finset.range (k + 1), (n - i).factorization p ≠ 0
  · rcases hex with ⟨i0, hi0_mem, hi0_ne⟩
    have hi0_lt : i0 < k + 1 := Finset.mem_range.mp hi0_mem
    have hsingle : (∑ i ∈ Finset.range (k + 1), (n - i).factorization p) =
        (n - i0).factorization p := by
      refine Finset.sum_eq_single i0 ?_ ?_
      · intro j hj_mem hj_ne
        have hj_lt : j < k + 1 := Finset.mem_range.mp hj_mem
        by_contra hj_nz
        have hd_i0 : p ^ 1 ∣ n - i0 :=
          (hp.pow_dvd_iff_le_factorization (show n - i0 ≠ 0 by omega)).mpr (by omega)
        rw [pow_one] at hd_i0
        have hd_j : p ^ 1 ∣ n - j :=
          (hp.pow_dvd_iff_le_factorization (show n - j ≠ 0 by omega)).mpr (by omega)
        rw [pow_one] at hd_j
        by_cases hlt : i0 < j
        · have hdiff : (n - j) + (j - i0) = n - i0 := by omega
          rw [← hdiff] at hd_i0
          have hd_sub : p ∣ j - i0 := (Nat.dvd_add_iff_right hd_j).mpr hd_i0
          have hple : p ≤ j - i0 := Nat.le_of_dvd (by omega) hd_sub
          omega
        · have hdiff : (n - i0) + (i0 - j) = n - j := by omega
          rw [← hdiff] at hd_j
          have hd_sub : p ∣ i0 - j := (Nat.dvd_add_iff_right hd_i0).mpr hd_j
          have hple : p ≤ i0 - j := Nat.le_of_dvd (by omega) hd_sub
          omega
      · intro hnot
        exact absurd hi0_mem hnot
    rw [hsingle]
    exact hB i0 (by omega)
  · have hzero : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p = 0 := by
      intro i hi
      by_contra hnz
      exact hex ⟨i, hi, hnz⟩
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le B

/-- R4's endpoint assembly retains its concrete endpoint. -/
private theorem endpoint_descending {n k : ℕ} (hn : k<n)
    (hs : ∀ p : ℕ, p.Prime → p ≤ k+1 → p^(k+1) ∣ n+1)
    (hb : ∀ p : ℕ, p.Prime → k+1 < p → ∀ i : ℕ, i ≤ k →
      (n-i).factorization p ≤ n.centralBinom.factorization p) : n.descFactorial (k+1) ∣ n.centralBinom := by
  apply (Nat.factorization_prime_le_iff_dvd (descFactorial_ne_zero_of_le (by omega)) (Nat.centralBinom_ne_zero _)).mp
  intro p hp
  by_cases hsmall : p ≤ k+1
  · have hpow := hs p hp hsmall
    have hsize : k+1 < p^(k+1) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)
    rw [descending_valuation hp hpow hsize]
    exact ((Nat.factorization_factorial_le_div_pred hp _).trans (Nat.div_le_self _ _)).trans
      ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp (hpow.trans (Nat.succ_dvd_centralBinom n)))
  · rw [descFactorial_factorization_eq_sum (by omega)]
    exact large_prime_sum_le hp (by omega) hn (hb p hp (by omega))

/-- An aligned endpoint for a sufficiently long width yields a factorial-square
witness for the prescribed shorter width, beyond any prescribed lower bound. -/
theorem aligned_implies_727 (h : AlignedEndpoints) : Original727 := by
  intro L hL
  apply Set.infinite_of_forall_exists_gt
  intro A
  let k := A+4*L+3
  obtain ⟨n,hn,hs,hb⟩ := h k
  let a := n-L
  have hLn : a+L=n := by dsimp [a,k] at *; omega
  have hLK : L≤k+1 := by dsimp [k]; omega
  have hdesc : newFactors a L ∣ (a+L).centralBinom := by
    change (a+L).descFactorial L ∣ (a+L).centralBinom
    rw [hLn]
    exact (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hLK)).trans (endpoint_descending hn hs hb)
  refine ⟨a,(factorial_iff_square_window a L).mpr ?_,by dsimp [a,k] at *; omega⟩
  rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ (Nat.descFactorial_pos.mpr (by omega)).ne') (Nat.centralBinom_ne_zero _)]
  intro p hp
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  by_cases hlarge : 2*L<p
  · exact square_check_of_large hp (by omega) hlarge hdesc
  have hsucc := hs p hp (by dsimp [k]; omega)
  have hsize : L < p^(k+1) := lt_of_lt_of_le (by dsimp [k]; omega : L < k+1)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le _))
  rw [hLn, descending_valuation hp hsucc hsize]
  have hdemand := (Nat.factorization_factorial_le_div_pred hp L).trans (Nat.div_le_self _ _)
  let s := 2*(L+1)
  have hbound : 2*(L+1) ≤ p^s := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le _)
  apply shifted_carries (c:=L+1) (s:=s) hp (by omega) hbound
  rw [← Nat.add_assoc,hLn]
  exact (Nat.pow_dvd_pow p (by dsimp [s,k]; omega)).trans hsucc

/-- Every subwindow of a factorial-square window satisfies the corresponding
factorial-square divisibility at its own left endpoint. -/
theorem subwindow {a b L K : ℕ} (hab : a≤b) (hend : b+L≤a+K)
    (h : (a+K).factorial^2 ∣ (2*a).factorial) : (b+L).factorial^2 ∣ (2*b).factorial :=
  ((pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial hend) 2).trans h).trans
    (Nat.factorial_dvd_factorial (Nat.mul_le_mul_left 2 hab))

/-- Width one at u yields the self-dividing index u+1. -/
private theorem one_implies_governor (u : ℕ) (h : (u+1).factorial^2 ∣ (2*u).factorial) :
    u+1 ∣ (u+1).centralBinom := by
  have hs : (u+1)^2 ∣ u.centralBinom := by simpa using (factorial_iff_square_window u 1).mp h
  have hm : u.centralBinom ∣ (u+1)*(u+1).centralBinom := by
    rw [Nat.succ_mul_centralBinom_succ]; exact dvd_mul_left _ _
  rw [pow_two] at hs
  exact (Nat.mul_dvd_mul_iff_left (Nat.succ_pos u)).mp (hs.trans hm)

theorem square_implies_governor_run {a K : ℕ} (h : (a+K).factorial^2 ∣ (2*a).factorial)
    (j : ℕ) (hj : j<K) : a+j+1 ∣ (a+j+1).centralBinom :=
  one_implies_governor (a+j) (subwindow (by omega) (by omega) h)

theorem runs_of_727 (h : Original727) : Runs := by
  intro L
  obtain ⟨a,ha⟩ := (h (L+2) (by omega)).nonempty
  exact ⟨a,fun j hj => square_implies_governor_run ha j (by omega)⟩

/-- Infinitude at each width is equivalent to mere existence at each width:
a single long witness contains many shorter square-factorial subwindows. -/
theorem erdos727_iff_one_each_width : Original727 ↔ ∀ L : ℕ, ∃ a : ℕ,
    (a+L).factorial^2 ∣ (2*a).factorial := by
  constructor
  · intro h L
    obtain ⟨a,ha⟩ := (h (L+2) (by omega)).nonempty
    exact ⟨a,subwindow (le_refl a) (by omega) ha⟩
  · intro h L _
    apply Set.infinite_of_forall_exists_gt
    intro A
    obtain ⟨a,ha⟩ := h (A+L+1)
    exact ⟨a+A+1,subwindow (by omega) (by omega) ha,by omega⟩

theorem erdos727_iff_aligned : Original727 ↔ AlignedEndpoints :=
  ⟨fun h => OMA.R_Erdos396_erdos_396_R4_H2_R3.aligned_iff_self_dividing_runs.mpr (runs_of_727 h),
    aligned_implies_727⟩

theorem erdos727_iff_governor_runs : Original727 ↔ Runs :=
  erdos727_iff_aligned.trans OMA.R_Erdos396_erdos_396_R4_H2_R3.aligned_iff_self_dividing_runs

theorem erdos727_iff_large_prime_runs : Original727 ↔ LargePrimeRuns :=
  erdos727_iff_aligned.trans OMA.R_Erdos396_erdos_396_R4_H2_R3.aligned_iff_large_prime_runs

theorem erdos727_implies_396 (h : Original727) : Original396 :=
  OMA.R_Erdos396_erdos_396_R4.main (fun _ _ n hp hd =>
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp (hd.trans (Nat.succ_dvd_centralBinom n)))
    (erdos727_iff_aligned.mp h)

/-- The witnesses for each shorter width fill arbitrarily long consecutive
blocks, starting beyond any prescribed bound. -/
theorem arbitrarily_long_square_blocks (h : Original727) (L H A : ℕ) :
    ∃ b > A, ∀ j ≤ H, (b+j+L).factorial^2 ∣ (2*(b+j)).factorial := by
  obtain ⟨b,hb,hA⟩ := (h (L+H+2) (by omega)).exists_gt A
  refine ⟨b,hA,fun j hj => ?_⟩
  exact subwindow (by omega) (by omega) hb

theorem infinite_squares_each_residue (h : Original727) (L Q r : ℕ) (hQ : 0<Q) :
    Set.Infinite {a : ℕ | a ≡ r [MOD Q] ∧ (a+L).factorial^2 ∣ (2*a).factorial} := by
  apply Set.infinite_of_forall_exists_gt
  intro A
  obtain ⟨b,hA,hall⟩ := arbitrarily_long_square_blocks h L (Q+r+1) A
  obtain ⟨n,hn,hbn,hd⟩ := OMA.R_Erdos396_erdos_396_R4_H2_R3.multiple_in_run b 0 Q hQ
  have hm : n+1+r ≡ r [MOD Q] := by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right r
  have hj : n+1+r-b ≤ Q+r+1 := by omega
  refine ⟨n+1+r,⟨hm,?_⟩,by omega⟩
  simpa only [show b+(n+1+r-b)=n+1+r by omega] using hall _ hj

end Erdos727.Aligned

example : (type_of% @Erdos727.erdos_727) ↔ OMA.R_Erdos396_erdos_396_R4.H2 := Erdos727.Aligned.erdos727_iff_aligned
example : (type_of% @Erdos727.erdos_727) ↔ OMA.R_Erdos396_erdos_396_R4_H2_R3.H2 := Erdos727.Aligned.erdos727_iff_large_prime_runs
example : (type_of% @Erdos727.erdos_727) → (type_of% @Erdos396.erdos_396) := Erdos727.Aligned.erdos727_implies_396
#print axioms Erdos727.Aligned.erdos727_iff_one_each_width
#print axioms Erdos727.Aligned.erdos727_iff_aligned
#print axioms Erdos727.Aligned.erdos727_iff_large_prime_runs
#print axioms Erdos727.Aligned.erdos727_iff_governor_runs
#print axioms Erdos727.Aligned.erdos727_implies_396
#print axioms Erdos727.Aligned.arbitrarily_long_square_blocks
#print axioms Erdos727.Aligned.infinite_squares_each_residue
