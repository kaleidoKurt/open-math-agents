import Mathlib

/-! Carries for the last site of the iterated degree-sixteen family. The
division is exact for every m congruent to 11 modulo 24. -/
namespace Erdos396.IteratedRange
open Finset

def site (m : ℕ) : ℕ := (m^2-1)/24

private theorem site_eq {m : ℕ} (hm : m%24=11) : 24*site m+1=m^2 := by
  have hh : m^2%24=1 := by
    change m ≡ 11 [MOD 24] at hm
    exact (hm.pow 2).trans (by decide : 11^2 ≡ 1 [MOD 24])
  unfold site
  omega

private theorem unit_square {p : ℕ} (hp : p.Prime) (hl : 3 < p) : p^2 ≡ 1 [MOD 24] := by
  have h2 : ¬2 ∣ p := fun h => (hp.eq_one_or_self_of_dvd _ h).elim (by omega) (by omega)
  have h3 : ¬3 ∣ p := fun h => (hp.eq_one_or_self_of_dvd _ h).elim (by omega) (by omega)
  have table : ∀ x ∈ range 24, ¬2 ∣ x → ¬3 ∣ x → x^2%24=1 := by decide
  have ok := table (p%24) (mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega) (by omega)
  change p^2%24=1
  simpa [Nat.pow_mod] using ok

private theorem half_interval {s P j : ℕ}
    (hL : (2*j+1)*P ≤ 2*s) (hU : s < (j+1)*P) : P ≤ 2*(s%P) := by
  have hd := Nat.div_eq_of_lt_le (show j*P ≤ s by nlinarith) hU
  have hr := Nat.mod_add_div s P
  rw [hd] at hr
  nlinarith

/-- An integral ratio (m+1)/p² would be 12 modulo 24. -/
theorem no_second_power {m p : ℕ} (hm : m%24=11) (hp : p.Prime) (hl : 3 < p)
    (hs : (m+1)^2 < 48*p^4) : ¬p^2 ∣ m+1 := by
  rintro ⟨w,hw⟩
  have hc := (unit_square hp hl).mul_right w
  rw [←hw,one_mul] at hc
  have hr : w%24=12 := by
    change (m+1)%24=w%24 at hc
    omega
  have hg : 12*p^2 ≤ m+1 := by
    rw [hw,mul_comm 12]
    exact Nat.mul_le_mul_left _ (show 12 ≤ w by omega)
  have hsq := Nat.pow_le_pow_left hg 2
  nlinarith [pow_pos hp.pos 4]

/-- The carry level is explicit on both sides of m+1=6p². -/
theorem carries {m p : ℕ} (hm : m%24=11) (hp : p.Prime) (hl : 3 < p)
    (hd : p ∣ m+1) (hs : (m+1)^2 < 48*p^4) :
    (m+1 < 6*p^2 ∧ p^2 ≤ 2*(site m%p^2)) ∨
    (6*p^2 < m+1 ∧ p^4 ≤ 2*(site m%p^4)) := by
  have hsite := site_eq hm
  have hne : m+1 ≠ 6*p^2 := fun he => no_second_power hm hp hl hs ⟨6,he.trans (mul_comm ..)⟩
  by_cases hlow : m+1 < 6*p^2
  · obtain ⟨l,hprod⟩ := hd
    have hsq : (m+1)^2 ≡ 0 [MOD 24] := by
      have hh : m+1 ≡ 12 [MOD 24] := by unfold Nat.ModEq; omega
      exact (hh.pow 2).trans (by decide)
    have hc := (unit_square hp hl).mul_right (l^2)
    rw [←mul_pow,←hprod,one_mul] at hc
    have hz := hc.symm.trans hsq
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (show l^2%24=0 from hz)
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
      simp [hk] at hprod
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have eq : 24*site m+2*(m+1) = p^2*(24*(j+1)) := by
      calc
        _ = (m+1)^2 := by nlinarith
        _ = _ := by rw [hprod,mul_pow,hk]
    exact Or.inl ⟨hlow,half_interval (j:=j) (by nlinarith) (by nlinarith)⟩
  · have high : 6*p^2 < m+1 := by omega
    have evenGap : 6*p^2+1 ≤ m := by omega
    have lb := Nat.pow_le_pow_left evenGap 2
    exact Or.inr ⟨high,half_interval (j:=1) (by nlinarith) (by nlinarith)⟩

private theorem supplies_one {s p e : ℕ} (hp : p.Prime) (he : 0 < e) (hc : p^e ≤ 2*(s%p^e)) :
    1 ≤ s.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  apply Finset.card_pos.mpr
  refine ⟨e,mem_filter.mpr ⟨mem_Ico.mpr ⟨he,?_⟩,?_⟩⟩
  · apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le hp.one_lt
    have := Nat.mod_le s (p^e)
    omega
  · omega

theorem full_valuation {m p : ℕ} (hm : m%24=11) (hp : p.Prime) (hl : 3 < p)
    (hd : p ∣ m+1) (hs : (m+1)^2 < 48*p^4) :
    (m+1).factorization p=1 ∧ (site m).factorization p=1 ∧
    (site m).factorization p ≤ (site m).centralBinom.factorization p := by
  have hno := no_second_power hm hp hl hs
  have hsp : 0 < site m := by
    have h0 := site_eq hm
    have h1 : 11 ≤ m := by omega
    have h2 := Nat.pow_le_pow_left h1 2
    nlinarith
  have hmp : 2 ≤ m := by omega
  have he : 24*site m=(m-1)*(m+1) := by
    have := site_eq hm
    have hb : m-1+1=m := by omega
    nlinarith [congrArg (fun t : ℕ => t*(m+1)) hb]
  have hn : ¬p ∣ m-1 := by
    intro hx
    have hh : m+1=m-1+2 := by omega
    have pp : p ∣ 2 := (Nat.dvd_add_iff_right hx).mpr (hh ▸ hd)
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) pp
  have hp24 : ¬p ∣ 24 := by
    intro hh
    have hh' := Nat.le_of_dvd (by decide) hh
    interval_cases p <;> norm_num at *
  have val := congrArg (fun t : ℕ => t.factorization p) he
  simp only [Nat.factorization_mul (by decide : 24 ≠ 0) hsp.ne',
    Nat.factorization_mul (show m-1 ≠ 0 by omega) (by omega : m+1 ≠ 0),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
    Nat.factorization_eq_zero_of_not_dvd hp24,zero_add] at val
  have h1 := (hp.dvd_iff_one_le_factorization (by omega : m+1 ≠ 0)).mp hd
  have h2 : ¬2 ≤ (m+1).factorization p :=
    fun hh => hno ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hh)
  have passing : 1 ≤ (site m).centralBinom.factorization p := by
    rcases carries hm hp hl hd hs with h | h
    · exact supplies_one hp (by decide : 0 < 2) h.2
    · exact supplies_one hp (by decide : 0 < 4) h.2
  exact ⟨by omega,by omega,by omega⟩

example : ∀ m p : ℕ, m%24=11 → p.Prime → 3 < p → p ∣ m+1 →
    (m+1)^2 < 48*p^4 →
    ((m^2-1)/24).factorization p ≤ ((m^2-1)/24).centralBinom.factorization p :=
  fun _ _ hm hp hl hd hs => (full_valuation hm hp hl hd hs).2.2

#print axioms no_second_power
#print axioms carries
#print axioms full_valuation
end Erdos396.IteratedRange
