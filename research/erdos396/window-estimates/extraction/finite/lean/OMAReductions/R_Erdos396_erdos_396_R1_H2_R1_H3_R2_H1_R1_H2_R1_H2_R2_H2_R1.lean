import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @kaleidoKurt
/-!
# A single endpoint criterion for progression supply

The first step detects a failed self-dividing site by an odd prime power
dividing a later odd integer. The second asks for individual descending
witnesses outside the resulting periodic exceptional classes. At input width
3(M−1) the excluded fraction is at most π(2M)/(M−1). A single good witness
then contains an entire progression of shorter ordinary witnesses.

The progression target is from lefttosolve2/open-math-agents PR 75047.
The large-prime transport is due to GlobalARB (PR 52970), and the single-factor
decomposition to DPS0340 (PR 46366). The small-prime calculation follows the
aligned endpoint arguments of mattdorman, futurum-dev and Hankyone.
-/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2_H2_R1
open Finset Filter

def H1 : Prop :=
  ∀ H M n : ℕ, 6 ≤ H → M ≤ H → H ≤ n → n.descFactorial H ∣ n.centralBinom →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 2*M-3 → ∀ u < M-1,
      ¬p^(max (H/p) (1+(H-M)/p)) ∣ 2*(n-u)-1) →
    ∀ j < M, n-j ∣ (n-j).centralBinom

def H2 : Prop :=
  ∀ K : ℕ, ∃ M ≥ K, ∃ n : ℕ,
    let H := 3*(M-1)
    H ≤ n ∧ n.descFactorial H ∣ n.centralBinom ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 2*M-3 → ∀ u < M-1,
      ¬p^(max (H/p) (1+(H-M)/p)) ∣ 2*(n-u)-1

/-- At some width the number of possible prime labels is smaller than the
number of disjoint blocks of the prescribed positive length. -/
theorem exists_width (L : ℕ) (hL : 0 < L) :
    ∃ M : ℕ, L ≤ M ∧ 6 ≤ M ∧ (2*M).primeCounting < M / L := by
  obtain ⟨x, hx⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨y, hy⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop
      (2 * (L : ℝ) * (Real.log 4 + 1) + 1))
  obtain ⟨N, hN⟩ := exists_nat_ge (max x y)
  let q := N + 6
  let M := L * q
  have hq : 6 ≤ q := by dsimp [q]; omega
  have hqM : q ≤ M := Nat.le_mul_of_pos_left q hL
  have hLM : L ≤ M := Nat.le_mul_of_pos_right L (by omega : 0 < q)
  have hNM : N ≤ 2*M := by dsimp [q] at hqM; omega
  have hbig : max x y ≤ ((2*M : ℕ) : ℝ) := hN.trans (by exact_mod_cast hNM)
  have hpc := hx (↑(2*M : ℕ)) ((le_max_left _ _).trans hbig)
  have hlog := hy (↑(2*M : ℕ)) ((le_max_right _ _).trans hbig)
  rw [Nat.floor_natCast] at hpc
  have hlog' : 2 * (L : ℝ) * (Real.log 4 + 1) < Real.log (↑(2*M : ℕ)) := by
    linarith only [hlog]
  have hpos : 0 < Real.log (↑(2*M : ℕ)) :=
    lt_of_le_of_lt (by positivity) hlog'
  have hcount : (((2*M).primeCounting : ℕ) : ℝ) < (q : ℝ) := by
    refine hpc.trans_lt ((div_lt_iff₀ hpos).mpr ?_)
    calc
      (Real.log 4 + 1) * (↑(2*M : ℕ) : ℝ)
          = (q : ℝ) * (2 * (L : ℝ) * (Real.log 4 + 1)) := by
              dsimp only [M]
              push_cast
              ring
      _ < _ := mul_lt_mul_of_pos_left hlog'
        (by exact_mod_cast (show 0 < q by omega) : (0 : ℝ) < q)
  refine ⟨M, hLM, hq.trans hqM, ?_⟩
  have hdiv : M / L = q := Nat.mul_div_cancel_left q hL
  rw [hdiv]
  exact_mod_cast hcount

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

private lemma desc_hit {n L p : ℕ} (hp : p.Prime)
    (h : p ∣ n.descFactorial L) : ∃ i < L, p ∣ n - i := by
  induction L with
  | zero => simp [hp.not_dvd_one] at h
  | succ L ih =>
    rw [Nat.descFactorial_succ] at h
    obtain hd | hd := hp.dvd_mul.mp h
    · exact ⟨L, by omega, hd⟩
    · obtain ⟨i, hi, hdi⟩ := ih hd
      exact ⟨i, by omega, hdi⟩

theorem large_prime_valuation : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1.H1 := by
  intro n L p hLn hp hLp hcond
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.add_apply]
    by_cases hdiv : p ∣ n - L
    · have hnot : ¬ p ∣ n.descFactorial L := by
        intro hhit
        obtain ⟨i, hi, hdi⟩ := desc_hit hp hhit
        have hsub : p ∣ (n - i) - (n - L) := Nat.dvd_sub hdi hdiv
        have hpos : 0 < (n - i) - (n - L) := by omega
        have hle := Nat.le_of_dvd hpos hsub
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnot, Nat.add_zero]
      exact hcond L (by omega) hdiv
    · rw [Nat.factorization_eq_zero_of_not_dvd hdiv, Nat.zero_add]
      exact ih (by omega) (by omega) (fun i hi hd => hcond i (by omega) hd)

/-- Moving the common right endpoint less than p steps preserves the p-part
of the divisibility test originating at a multiple of p. -/
theorem transport {p m : ℕ} (hm : p ∣ m) :
    ∀ i : ℕ, i < p → m.centralBinom.factorization p ≤ (m+i).centralBinom.factorization p := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have hn : ¬ p ∣ m+i+1 := by
      intro h
      have ht : p ∣ i+1 := (Nat.dvd_add_iff_right hm).mpr (by simpa [Nat.add_assoc] using h)
      exact (by omega : ¬ p ≤ i+1) (Nat.le_of_dvd (by omega) ht)
    have hv : (m+i).centralBinom ∣ (m+i+1) * (m+i+1).centralBinom := by
      rw [Nat.succ_mul_centralBinom_succ]
      exact dvd_mul_left _ _
    have he := (Nat.factorization_le_iff_dvd (Nat.centralBinom_ne_zero _) (mul_ne_zero
      (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _))).mpr hv p
    refine (ih (by omega)).trans ?_
    rw [Nat.factorization_mul (by omega : m+i+1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hn, Nat.zero_add] at he
    simpa only [Nat.add_assoc] using he



/-- At a factorial-power aligned endpoint, individual self-divisibility at
every shifted site suffices for ordinary descending divisibility. -/
theorem endpoint_of_run {m n : ℕ} (hm : m≤n) (hd : m.factorial^m ∣ n+1)
    (hrun : ∀ j < m,n-j∣(n-j).centralBinom) : n.descFactorial m∣n.centralBinom := by
  apply (Nat.factorization_prime_le_iff_dvd (Nat.descFactorial_pos.mpr hm).ne'
    (Nat.centralBinom_ne_zero n)).mp
  intro p hp
  by_cases hs : p ≤ m
  · have he : p^m∣n+1 := (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hs) m).trans hd
    have ht : m<p^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
    rw [descending_valuation hp he ht]
    exact ((Nat.factorization_factorial_le_div_pred hp _).trans (Nat.div_le_self _ _)).trans
      ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
        (he.trans (Nat.succ_dvd_centralBinom n)))
  · apply large_prime_valuation n m p hm hp (by omega)
    intro i hi hpx
    have hv := (Nat.factorization_le_iff_dvd (by omega : n-i≠0)
      (Nat.centralBinom_ne_zero _)).mpr (hrun i hi) p
    have ht := transport hpx i (by omega)
    exact hv.trans (by simpa only [Nat.sub_add_cancel (show i≤n by omega)] using ht)

/-- An entire fixed progression of ordinary width m witnesses lies in one
long enough self-dividing interval. Its positive common difference is explicit. -/
theorem progression_inside_run (m Q M n : ℕ) (hn : M≤n)
    (hlen : m+m.factorial^m*(Q+1)≤M) (hrun : ∀ i<M,n-i∣(n-i).centralBinom) :
    ∃ a d : ℕ, 0<d ∧ ∀ i<Q,
      m≤a+d*i ∧ (a+d*i).descFactorial m∣(a+d*i).centralBinom := by
  let d := m.factorial^m
  let b := n-M+m
  let a := d*(b/d)+d-1
  have hd : 0<d := pow_pos (Nat.factorial_pos _) _
  have hq := Nat.mod_add_div b d
  have hrem := Nat.mod_lt b hd
  have ha : b≤a := by dsimp only [a]; omega
  have hab : a<b+d := by dsimp only [a]; omega
  have halign : d∣a+1 := by
    refine ⟨b/d+1,?_⟩
    dsimp only [a]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  change m+d*(Q+1)≤M at hlen
  rw [Nat.mul_add,Nat.mul_one] at hlen
  refine ⟨a,d,hd,?_⟩
  intro i hi
  let z := a+d*i
  have hi' := Nat.mul_le_mul_left d hi.le
  have hz : z≤n := by dsimp [z]; dsimp [b] at hab; omega
  have hbz : b≤z := ha.trans (Nat.le_add_right ..)
  have hmz : m≤z := (Nat.le_add_left m (n-M)).trans hbz
  refine ⟨hmz,endpoint_of_run hmz ?_ ?_⟩
  · change d∣a+d*i+1
    rw [show a+d*i+1=(a+1)+d*i by omega]
    exact dvd_add halign (dvd_mul_right ..)
  · intro j hj
    have hx : n-(z-j)<M := by dsimp [b] at hbz; omega
    simpa only [Nat.sub_sub_self (show z-j≤n by omega)] using hrun (n-(z-j)) hx

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro extract supply k _ _
  let L := k+2
  let D := L.factorial * ∏ p ∈ (Ioc (L/2) L).filter Nat.Prime,p
  obtain ⟨m,_,_,hπ⟩ := exists_width (D+L) (by dsimp [L]; omega)
  let Q := ∏ p ∈ Nat.primesLE (m-1), p^(2*Nat.log p (m-1)+1)
  obtain ⟨M,hM,n,hn,hw,ha⟩ := supply (max 6 (m+m.factorial^m*(Q+1)))
  have h6 : 6≤M := (le_max_left ..).trans hM
  have hlen := (le_max_right ..).trans hM
  have hs := extract (3*(M-1)) M n (by omega) (by omega) hn hw ha
  obtain ⟨a,d,hd,hall⟩ := progression_inside_run m Q M n (by omega) hlen hs
  exact ⟨m,a,d,hπ,hd,hall⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2_H2_R1
