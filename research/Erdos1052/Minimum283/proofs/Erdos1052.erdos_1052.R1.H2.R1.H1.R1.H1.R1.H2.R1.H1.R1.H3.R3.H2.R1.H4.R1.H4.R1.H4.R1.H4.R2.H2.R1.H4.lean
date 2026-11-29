import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2_H2_R1

/-! Exclude the normalized tail above 6143. The prime forests use the balance in PR 109296 and the checked dyadic rows of PR 67114. -/
/-!
# Forest bounds for the exponent-eleven census of Erdős problem 1052

The census through `below_two` comes from `Erdos1052ElevenCensus.lean`.
The remaining forest bounds come from `RapidFourRemaining.lean` through
`coverage_bound`. Their state records whether 37 is present and the unused
factors of three. Both choices of side are covered.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

The source census targets Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

/-- A proper gcd is a certificate of compositeness. Values without a detected factor
in the smaller interval may be retained as candidates. Larger values use the Fermat tests. -/
private def wheel : Nat := 0x4fe43c99ab1d4b82fb62181608cdf254da35e2509ca1ed2c61a2bc632b4ab01e7665bdc31494e92728925dd7211e8f94b33cf972e2da39b982cb3198b48b74f444d48c40a4286b87bea0b342dd5b00cfd3fe713196fe1a8ef91bfdb256567e83d0f5e4ef8f6f9ff93a21acff3cb617353bc083f1ab635e8507d26ee4308e43ea5d24dde0b1c0b54c1ae384925f2bc1b4283dd5a1d6818e43ed2055fb92d7615f7aeeeb20453336aede273f9dbc43147355bed9561b3167d47f61365a5992721e1c3cd5e6b1b79446b05bc870771d736d4107df5b51059b9a3bff8319130832b54f6820037de9ea7b9cf653b6d1c0d9a37e82d299f2b2116364710c914889f6c5c434731116567cef6d762085c1ce7e7f208db9f843b93d4478594a76af1793d223c27d0702cd452d627568648bad61b1ef7ec587d8ee97c3ad83eef04dd264c0ea1dad1adea22ae802a68734da7e4a1312de6e133630b46620919769a561060cc0caedfd396a9ade2550c1603d29840d68d64c2926fe0d7d245f1819f8ec09ed98e718eb0c68415bd6dbcceb2ae3a354611db9601f72512100a679c9baadc7e2ef50684dae00f67df611174a37f0e0d4ab9828a78c8e5d7a07fd94fd92813231964f0475240b9a774bf08d679d0ff0f27ba0923366a8e3d56f04134f2f87b6acb0e79f4806136de2f7443a0a3d2f3a4716ec861f62dcfc63f58a181987d26ec1c05015a9223b822688cd18e8934197b55f94bd3fbbf956d93c74cb54193fa4235492be0371bac7c60c03b2d3ab16fac739a8b664739ac4334684779568f7ba8358664e5012ef9447d20db63182edebe75ec48aa62444146a198b25836d74d954225debb8bde3fd1fc702db92d856c497cf39a316cdb72d61f205a8eeffbbf4e1c08e4fdc500a6931ff93603bdb5302749b6faa6674a337c963c027a1af07146ea2a7db8fb555d5fc9a6c63def4697757c11e623c79733d1a9e1ed585af2fe3667580230c2bfdb9bb81938dbf0a7cbf93ef619c08baa76
def excludesComposite (p : ℕ) : Bool :=
  let g := Nat.gcd p wheel
  if 1<g ∧ g<p then true else
  if g=1 ∧ p<16752649 then false else
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  unfold excludesComposite at h
  dsimp only at h
  split at h
  · rename_i proper
    intro prime
    rcases (Nat.dvd_prime prime).mp (Nat.gcd_dvd_left p wheel) with one|whole <;> omega
  · split at h
    · contradiction
    · simp only [Bool.or_eq_true] at h
      rcases h with (ha|hb)|hc
      · exact Core243Event.trialReject_sound ha
      · exact Core243Event.fermatReject_sound hb
      · exact Core243Event.fermatReject_sound hc

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method of @studer and MatriX- in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

end OMA.ElevenReplaySound

/-! A faster rational upper bound for each of the four remaining distributions. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
private theorem rapid_smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem rapid_smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := rapid_smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

end OMA.ElevenRemainingWeight
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem rapid_tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem rapid_smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem rapid_cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem rapid_smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact rapid_inc_val a (eq ▸ fl))]
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact rapid_inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,rapid_cap_take]

end OMA.ElevenReplayCap

/- Adapted from the 23-and-47 estimate. Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies @studer's Graham path bound to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor p) else p

private theorem factors_ok : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors ∨
    ∃c : Fin 23, 3  ≤  c.val ∧ c.val.Prime ∧ c.val ∣ k.val := by decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (p : Nat) : 1 ≤ multFloor p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := default_hi _
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨⟨zero,lower⟩,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max r).trans kbig
    rcases factors_ok ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenParentRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes side a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos x
      have h : 2  ≤  2*multFloor x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes side a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW p) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (effect s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (effect_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (effect_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := (Finset.prod_le_prod (fun p hp=>effnonneg (e3sub hp)) (fun p hp=>effle (e3sub hp))).trans bound3
    have leM := (Finset.prod_le_prod (fun p hp=>effnonneg (emsub hp)) (fun p hp=>effle (emsub hp))).trans boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ effect s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ effect s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := path_effect st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenParentRapid

namespace OMA.ElevenParentRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,effect s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ effect s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (mersenneTail first)
  [1,2,3,4,5].foldl (smoothCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (side : Bool) (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices side s (floor s) C)).all (fun p=>run side scale k (after s p))

end OMA.ElevenParentRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenParentRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(Core243Large.mtDynamic (x-1)).val) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (smoothCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [rapid_smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (rapid_tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [rapid_fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ effect s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ effect s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=effect_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact ElevenRemainingWeight.rapid_smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

end OMA.ElevenParentRapid

/-! Checked dyadic rows used in the 71, 73 and 127 branch.
The row algorithm and the range and completeness proofs are taken from the
credited 23-and-31 certificate. The 2,000 row witnesses are specific to this branch. -/
namespace OMA.Rows283
open ElevenCensusReplay Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  simp only [baseline,ElevenCensusReplay.choices,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

/-- Bit j marks a surviving dyadic candidate 2*d*2^j-1. -/
private def survivors : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, z, m =>
    if m == 0 then [] else
    let xs := survivors n (2*z) (m/2)
    if m%2 == 1 then (z-1)::xs else xs
private def r (d v : Nat) (left right : Cache) : Cache :=
  .node d (((2*d) <<< (v%128))-2) (survivors (v%128) (2*d) (v/128)) left right
private def l (d v : Nat) : Cache := r d v .nil .nil

def rr32 : Cache := (r 3967 8423599 (r 761 68987912229 (r 141 17592186773932 (r 47 1049652 (r 3 2306424650881710008 (l 1 147573952727157844931) (l 31 11545409628332)) (r 93 9716180514 (l 73 33693749) (l 127 2147483706))) (r 383 17592190517549 (r 283 131125 (l 219 8227) (l 381 8732713391)) (r 743 268453150 (l 563 89130277) (l 751 35321945784882)))) (r 2251 2073 (r 1457 66846 (r 991 9007199254872623 (l 849 138412708) (l 1149 2684356766)) (r 1531 2281842862 (l 1523 1074790686) (l 1697 4296032292))) (r 2973 536891417 (r 2263 37 (l 2253 68803633441) (l 2971 2107930)) (r 3431 294 (l 3061 549755814051) (l 3937 524447))))) (r 9271 8933534073515 (r 7873 131614 (r 6091 34930296870 (r 5969 4415226380331 (l 4593 4329586972) (l 6007 34360262700)) (r 6143 299067164082486 (l 6121 11544905785516) (l 6791 268435486))) (r 8773 542 (r 7933 8750 (l 7927 2281701416) (l 8191 149533581387950)) (r 9011 16781348 (l 9007 524435) (l 9183 20505)))) (r 16381 9570149208293424 (r 11901 537002141 (r 11811 268472345 (l 9343 2097196) (l 11887 2196)) (r 13301 65572 (l 12241 8796135500459) (l 13723 27))) (r 18021 8618252829 (r 17907 524305 (l 17453 21) (l 18013 537)) (r 18363 33824805 (l 18047 4567663643) .nil)))))
def rr33 : Cache := (r 49143 1610613283 (r 28029 2147493917 (r 23799 526874 (r 23591 65563 (r 20659 8796227797031 (l 18541 8839590617131) (l 23281 538976794)) (r 23773 139291 (l 23767 134217883) (l 23781 4133))) (r 24573 1077936665 (r 24481 2654245 (l 23801 1048857) (l 24571 2199560128680)) (r 27813 2097176 (l 26319 132111) (l 27959 16419)))) (r 46577 1049634 (r 35941 2199571144878 (r 34921 178259992 (l 28031 68720594981) (l 35767 31)) (r 39903 4194837 (l 36723 67174677) (l 41099 1054))) (r 48641 34 (r 47461 131101 (l 47237 1131541) (l 47533 40)) (r 48991 35184506339368 (l 48767 4294971426) (l 49141 2717919272))))) (r 73483 2097687 (r 69843 4115 (r 61977 2151743643 (r 55553 27 (l 54823 37) (l 55623 4294975514)) (r 63463 43 (l 62983 43) (l 63487 34))) (r 71881 2147516451 (r 71501 1052702 (l 70183 8215) (l 71581 141328)) (r 72343 2228263 (l 71957 1073762332) (l 73443 135196)))) (r 95377 162 (r 94891 33687580 (r 83877 4196626 (l 74167 134742050) (l 94361 23)) (r 95203 131615 (l 95071 8421913) (l 95231 24))) (r 108389 17246994460 (r 98047 37 (l 97927 549890064422) (l 107823 16777756)) (r 111763 38 (l 111179 21) .nil)))))
def rr16 : Cache := (r 18371 286265634 rr32 rr33)
def rr34 : Cache := (r 215519 67108890 (r 188949 12715028 (r 145923 17426 (r 143867 278552 (r 126943 2236453 (l 125857 8388648) (l 131071 2251800384145453)) (r 144167 4199447 (l 144103 139287) (l 144383 82196))) (r 159329 18 (r 146973 536887577 (l 146891 1052951) (l 149503 536870958)) (r 186217 28 (l 164469 536887319) (l 186247 8912917)))) (r 190753 536870943 (r 190389 2511079604392 (r 190207 34846 (l 189751 134775450) (l 190271 4118)) (r 190433 1048852 (l 190391 16777239) (l 190461 16846870))) (r 195967 39 (r 194911 2147491873 (l 194437 32807) (l 195071 268439577)) (r 212533 8224 (l 196583 1074005021) (l 215363 68158492))))) (r 289591 2201170747430 (r 286131 8552725 (r 253921 536870940 (r 222501 134777754 (l 215643 5100298527) (l 223453 8589942811)) (r 262111 137573171367 (l 253951 2759524886697) (l 280453 547))) (r 288383 1140850968 (r 287633 67125527 (l 286277 68737319200) (l 287687 22)) (r 288751 30 (l 288721 2078) (l 288767 268697623)))) (r 379501 10387 (r 372569 33 (r 293781 277 (l 289633 31) (l 294141 537528346)) (r 377571 172045 (l 372851 1048846) (l 379471 655507))) (r 380777 1073746200 (r 380287 28 (l 379553 16411) (l 380383 2236950)) (r 384977 1078214682 (l 380829 8212) .nil)))))
def rr35 : Cache := (r 587711 17 (r 507811 33556504 (r 439121 16777498 (r 433273 537002016 (r 393143 22 (l 391711 8804691476645) (l 393213 50397213)) (r 435737 268436763 (l 434431 34359738404) (l 438511 2147483681))) (r 448439 4456480 (r 445001 4376 (l 444643 21) (l 446833 2097173)) (r 495743 18 (l 448509 49173) (l 503809 2085)))) (r 575327 67125276 (r 569253 16908307 (r 524221 8623489063 (l 507901 33554472) (l 524287 34359740587)) (r 574729 42467479 (l 572259 9240) (l 574801 8388757))) (r 579109 33426 (r 576703 536870937 (l 576671 4294967322) (l 578671 8347)) (r 587563 22 (l 579583 8590066214) .nil)))) (r 762889 537405476 (r 745231 134252573 (r 597943 37 (r 587891 24 (l 587863 530) (l 587901 8430358)) (r 657803 19 (l 637599 16915) (l 744241 150))) (r 761087 67178773 (r 759001 524435 (l 755791 10266) (l 760567 8390802)) (r 761701 2147483674 (l 761623 8221) (l 761853 67118359)))) (r 786271 2156003365 (r 780161 68719481121 (r 770047 142606377 (l 769907 72630553) (l 777367 32923)) (r 783421 2181038629 (l 780287 16793626) (l 783487 28))) (r 862571 16777494 (r 786431 36 (l 786333 270540826) (l 862457 4194327)) (r 862899 2621967 (l 862583 1043) .nil)))))
def rr17 : Cache := (r 388747 22 rr34 rr35)
def rr8 : Cache := (r 123881 25 rr16 rr17)
def rr36 : Cache := (r 1175743 25 (r 1117707 16793631 (r 1007491 134225943 (r 893593 28 (r 871427 16793621 (l 868899 311315) (l 890003 70676)) (r 970973 28 (l 896927 67109142) (l 1006729 2290131098))) (r 1048573 537002024 (r 1040257 8388645 (l 1015423 537) (l 1048447 8913061)) (r 1114171 149 (l 1108777 32788) (l 1117049 4195349)))) (r 1150607 1342439449 (r 1145107 8388759 (r 1144397 1049 (l 1122661 137975826463) (l 1144523 65553)) (r 1149781 549757913122 (l 1149601 131609) (l 1150531 2067))) (r 1155071 280 (r 1153531 33554459 (l 1153343 4126) (l 1154837 17039379)) (r 1175123 1048851 (l 1157341 26) (l 1175133 34684947))))) (r 1554733 8216 (r 1491403 531 (r 1299819 20 (r 1186561 2693267485 (l 1175807 20) (l 1195813 536879143)) (r 1341083 262169 (l 1317363 37753366) (l 1488481 34359738401))) (r 1521983 5244178 (r 1518721 2067 (l 1518007 2075) (l 1521133 20)) (r 1523703 337424 (l 1523107 26) (l 1554607 154)))) (r 1699981 2283800740 (r 1572607 524324 (r 1568767 8390683 (l 1566847 33) (l 1572511 8796093032488)) (r 1572861 139620155551 (l 1572663 335544342) (l 1689227 4194330))) (r 1738749 2115095 (r 1736013 4330769 (l 1732243 2097177) (l 1738469 274877908000)) (r 1756483 536870938 (l 1742947 134217753) .nil)))))
def rr37 : Cache := (r 2350263 5139 (r 2243623 33 (r 2080387 526376 (r 1793983 538 (r 1793683 131613 (l 1787113 131607) (l 1793829 4194962)) (r 2029567 2085 (l 2013457 557079) (l 2031103 548))) (r 2228341 8212 (r 2228059 8210 (l 2096893 39) (l 2228311 17)) (r 2234051 35 (l 2232723 8461) (l 2243341 524445)))) (r 2309627 16410 (r 2298811 536 (r 2290213 21 (l 2245039 133139) (l 2291969 16404)) (r 2302577 1310740 (l 2300681 16777235) (l 2306671 16))) (r 2329421 4116 (r 2310141 268437656 (l 2309721 8341) (l 2318053 33)) (r 2333117 268452886 (l 2332101 65554) .nil)))) (r 3042943 20 (r 2956687 32909 (r 2550113 1327125 (r 2351603 17452498980 (l 2350463 67109916) (l 2373247 157)) (r 2623693 2097179 (l 2610991 526867) (l 2644069 8388635))) (r 3018409 8338 (r 2979967 34368159776 (l 2979217 34359738400) (l 2982761 1048599)) (r 3036041 1114134 (l 3020187 1171) (l 3036511 657)))) (r 3120771 1704466 (r 3109087 22 (r 3047411 268435481 (l 3046269 17) (l 3079627 30)) (r 3120517 160 (l 3109213 28) (l 3120643 28))) (r 3145327 32787 (r 3135487 2087 (l 3121087 28) (l 3137153 1141968921)) (r 3145719 655513 (l 3145341 151003285) .nil)))))
def rr18 : Cache := (r 1780003 8211 rr36 rr37)
def rr38 : Cache := (r 4620281 23 (r 3578369 21 (r 3469909 33554585 (r 3400121 25 (r 3378407 16777238 (l 3367983 69647) (l 3399961 131232)) (r 3450283 21 (l 3445807 20) (l 3464203 33554459))) (r 3559683 33554451 (r 3485849 17 (l 3472023 66069) (l 3550793 284)) (r 3559991 65559 (l 3559937 67110166) (l 3576343 33554466)))) (r 4486681 133656 (r 3587711 22 (r 3587439 2097169 (l 3587293 28) (l 3587707 8390678)) (r 4194271 2097698 (l 4063201 150) (l 4468337 17))) (r 4600447 2082 (r 4596871 526480 (l 4576063 25) (l 4597759 41104)) (r 4605247 16 (l 4602569 4195347) (l 4613393 67109915))))) (r 5247103 27 (r 4700541 197134 (r 4634593 21 (r 4632799 27 (l 4620283 25) (l 4634551 41977875)) (r 4636663 8230 (l 4635823 8589934631) (l 4658081 1048599))) (r 5099943 4202514 (r 4706301 11018262 (l 4703207 18) (l 4746493 8227)) (r 5196729 148 (l 5107301 274) (l 5198993 327699)))) (r 6040373 272 (r 5953177 146 (r 5913373 131611 (l 5247313 24) (l 5915279 67126296)) (r 6036691 161 (l 5957683 8589934628) (l 6040371 139281))) (r 6087931 134217749 (r 6074977 8388632 (l 6073477 134217755) (l 6087713 17180131357)) (r 6093309 9052178 (l 6088701 8986770) .nil)))))
def rr39 : Cache := (r 7932773 1039 (r 6799921 2181071001 (r 6267367 2079 (r 6233351 16842771 (r 6160337 16408 (l 6152191 9135327778) (l 6221857 2290614305)) (r 6241033 31 (l 6240907 8388638) (l 6241161 33424))) (r 6290681 4294967327 (r 6290047 163 (l 6273923 263185) (l 6290679 163989)) (r 6730023 66577 (l 6291437 16846872) (l 6730869 2368655)))) (r 7110023 16402 (r 6962521 141338 (r 6949819 153 (l 6928123 2236441) (l 6953593 27)) (r 7016593 24 (l 6971791 2071) (l 7026641 25))) (r 7148671 142606871 (r 7119743 4194576 (l 7119741 528406) (l 7120031 15)) (r 7932207 4245651 (l 7157503 526) .nil)))) (r 9228287 20971540 (r 9160817 66579 (r 8123383 37 (r 8062849 8421910 (l 8059801 34) (l 8117281 8388642)) (r 8126431 182580152991 (l 8126401 150) (l 8983423 8214))) (r 9195517 32787 (r 9192991 2138127 (l 9187561 540) (l 9193741 32791)) (r 9210449 16 (l 9196717 8390678) (l 9224191 32793)))) (r 9411459 133263 (r 9266839 570433562 (r 9258913 35659796 (l 9239071 32788) (l 9265741 524813)) (r 9404933 1303 (l 9327261 8466) (l 9406461 8397205))) (r 10122061 149 (r 9492991 538968093 (l 9412511 16777495) (l 9568183 36)) (r 10199883 1049615 (l 10135221 168211) .nil)))))
def rr19 : Cache := (r 6151441 546 rr38 rr39)
def rr9 : Cache := (r 3145721 4120 rr18 rr19)
def rr4 : Cache := (r 866263 25 rr8 rr9)
def rr40 : Cache := (r 13864453 536870939 (r 12465941 17 (r 12145423 20 (r 12092671 2097168 (r 10735107 540942 (l 10729029 13124113) (l 11906353 2097172)) (r 12142987 150 (l 12130831 8589934622) (l 12144031 163859))) (r 12302131 35 (r 12177401 19 (l 12177343 23) (l 12189647 1049621)) (r 12436729 2097174 (l 12319217 16407) (l 12451969 545784350)))) (r 12582813 8606736411 (r 12535807 32797 (r 12484543 18 (l 12474367 8388632) (l 12534271 2156396573)) (r 12580093 30 (l 12540421 2621976) (l 12581357 67108889))) (r 13620223 537002015 (r 13460043 14 (l 13181291 1048598) (l 13599841 2097181)) (r 13801327 2066 (l 13801061 65813) (l 13801341 272))))) (r 15514909 21 (r 14239479 19 (r 13909991 4124 (r 13906903 33554456 (l 13898397 32912) (l 13909989 263317)) (r 13924969 557593 (l 13924291 8521751) (l 14193901 33685529))) (r 14304133 539099159 (r 14240047 32791 (l 14239747 18) (l 14296903 131603)) (r 14349463 25 (l 14305591 136847383) (l 14351863 27)))) (r 16249951 8552472 (r 16123903 18 (r 16121761 32794 (l 15721499 19) (l 16121887 134774937)) (r 16248703 8589942815 (l 16233571 8589934619) (l 16248823 34))) (r 16252897 152 (r 16252801 8388629 (l 16250851 8388627) (l 16252861 29)) (r 16777183 39 (l 16646017 32925) .nil)))))
def rr41 : Cache := (r 24349861 17 (r 18812921 16 (r 18420991 33556500 (r 18310351 2097679 (r 17966821 8217 (l 17960029 662) (l 17967073 8213)) (r 18390487 19 (l 18374131 2097687) (l 18410417 16407))) (r 18480127 23 (r 18454323 525 (l 18452821 22) (l 18456573 33554453)) (r 18665571 2062 (l 18538423 537010203) (l 18801403 2097179)))) (r 21154813 8218 (r 20473069 657560 (r 19134103 8221 (l 18986881 35184372089383) (l 20399763 69649)) (r 20989261 134217754 (l 20784369 20) (l 21049779 146))) (r 24157183 8213 (r 23847391 131222 (l 23829769 32792) (l 24098377 32787)) (r 24288097 526351 (l 24179403 268436767) .nil)))) (r 26991691 524313 (r 24641489 28 (r 24370149 131090 (r 24369281 269549592 (l 24351727 2067) (l 24369727 17)) (r 24412447 32792 (l 24373247 272) (l 24638387 20))) (r 25079311 537395230 (r 24948607 2074 (l 24887809 2097693) (l 25072651 657)) (r 25100287 159 (l 25083391 2083) (l 25161727 28)))) (r 27747301 33554452 (r 27581933 68157461 (r 27240401 16777244 (l 27204223 131617) (l 27530423 262416)) (r 27602303 67108887 (l 27590151 524302) (l 27713341 26))) (r 27815503 2097687 (r 27796793 70673 (l 27747583 14) (l 27803647 21)) (r 27819983 266265 (l 27819977 4259861) .nil)))))
def rr20 : Cache := (r 17824189 536870937 rr40 rr41)
def rr42 : Cache := (r 36783391 2194 (r 32505763 33554453 (r 28703743 537002008 (r 28480063 14 (r 28478971 145 (l 28386271 131092) (l 28478973 1310734)) (r 28598923 18 (l 28594903 131096) (l 28601983 526))) (r 32251777 2148007964 (r 31628929 142606360 (l 28704549 2099215) (l 32243773 2105372)) (r 32493697 549755846690 (l 32251903 26) (l 32505727 26)))) (r 35893447 24 (r 33548287 33 (r 33288097 29 (l 32505793 22) (l 33292033 536870937)) (r 35617531 8431639 (l 33554167 2083) (l 35746637 16778258))) (r 36624017 13 (r 35924869 2071 (l 35920057 17) (l 35925151 526487)) (r 36671377 2062 (l 36667567 134219799) (l 36778057 159))))) (r 37076773 13 (r 36896767 20 (r 36816991 665748 (r 36792991 2097174 (l 36792241 8388636) (l 36803071 27)) (r 36823889 16401 (l 36820787 4120) (l 36829951 10487828))) (r 36957651 40980 (r 36904891 8341 (l 36901001 1048847) (l 36954737 1048591)) (r 37063681 19 (l 36962257 18) (l 37067647 524444)))) (r 37625087 262419 (r 37602813 33554964 (r 37329871 2107407 (l 37093093 26) (l 37355907 1040)) (r 37618201 32789 (l 37607421 33554963) (l 37619731 524308))) (r 38272951 10873743390 (r 37650043 19 (l 37625843 1043) (l 38268133 22)) (r 40799523 4194832 (l 38273023 570425377) .nil)))))
def rr43 : Cache := (r 50200193 16658 (r 48892079 16400 (r 47678737 2065 (r 47300233 131093 (r 42309349 134742557 (l 41998871 16777237) (l 42309559 8590491676)) (r 47653531 8205 (l 47316263 65552) (l 47660713 33554453))) (r 48698731 32799 (r 48521167 15 (l 47694781 139287) (l 48676351 10658327)) (r 48746469 17 (l 48709567 32784) (l 48758691 8206)))) (r 49929287 4113 (r 49217527 165 (r 49209343 28 (l 49203337 24) (l 49211527 28)) (r 49282931 16777248 (l 49277009 20) (l 49747297 524310))) (r 50138623 30 (r 49938051 4110 (l 49930303 27) (l 49938431 25)) (r 50145301 33295 (l 50142241 2097167) .nil)))) (r 56123401 20 (r 54399391 2228249 (r 50320351 8590100514 (r 50200573 21 (l 50200543 23) (l 50317313 24)) (r 53982631 565265 (l 50331549 3225419936) (l 53983099 13))) (r 55458661 131095 (r 55025671 2068 (l 54401863 131094) (l 55204607 278)) (r 55690897 20 (l 55640063 1114130) (l 55699417 8421397)))) (r 57188503 570433567 (r 56957941 142 (r 56213431 131225 (l 56203211 17) (l 56951753 1299)) (r 56960191 15 (l 56958991 2621587) (l 56960951 4111))) (r 57394049 15 (r 57189733 139291 (l 57189367 34834) (l 57260023 15)) (r 57409463 278801 (l 57397783 538) .nil)))))
def rr21 : Cache := (r 40946137 19 rr42 rr43)
def rr10 : Cache := (r 28103321 65556 rr20 rr21)
def rr44 : Cache := (r 73813951 8390673 (r 73066529 20 (r 66576067 2072 (r 64946143 2097187 (r 64503427 524431 (l 64502791 2097175) (l 64930057 2194)) (r 65011447 34840 (l 64983427 524315) (l 66572383 30))) (r 71489307 1038 (r 67108351 2097698 (l 66584449 536870941) (l 71234071 2228242)) (r 71850301 10485791 (l 71841247 524304) (l 71868133 8219)))) (r 73566781 8388756 (r 73543177 20 (r 73491217 17 (l 73241281 532494) (l 73500487 21)) (r 73556113 18 (l 73552147 32785) (l 73557439 131089))) (r 73634047 21 (r 73633297 16 (l 73607041 8388634) (l 73633981 8336)) (r 73641809 21 (l 73641103 20) (l 73809781 524307))))) (r 76528513 33554966 (r 74125879 8719 (r 73924511 4114 (r 73908017 23 (l 73814287 145) (l 73912529 17)) (r 74069887 2070 (l 74061961 10264) (l 74118019 32781))) (r 75250173 8209 (r 74177413 28 (l 74135293 131095) (l 75234871 2198)) (r 75300861 33299 (l 75251711 14) (l 75938761 2147516445)))) (r 94644463 529 (r 83934013 25 (r 76545829 35652124 (l 76536631 32798) (l 81954253 2097176)) (r 84189773 277 (l 84170189 262157) (l 94644337 2068))) (r 96717611 17 (r 95389649 24 (l 95334193 533) (l 96426973 19)) (r 97045657 19 (l 96741247 2196) .nil)))))
def rr45 : Cache := (r 100663097 278561 (r 99615751 531 (r 97795969 2105496 (r 97487743 19 (r 97198597 524303 (l 97164577 524306) (l 97473157 152)) (r 97649791 34896609309 (l 97517181 18) (l 97778189 15))) (r 98553971 269484058 (r 98434321 8214 (l 98400667 27) (l 98435053 32)) (r 99494467 30 (l 98554111 34966) (l 99551743 31)))) (r 100323367 134217755 (r 99876737 17 (r 99856417 24 (l 99745031 17) (l 99876099 655378)) (r 100268101 8215 (l 100266031 17) (l 100278271 2181070874))) (r 100646911 137438961695 (r 100628483 4379901980 (l 100335583 131101) (l 100644861 4117)) (r 100662501 153092757 (l 100650623 16782360) .nil)))) (r 113549677 32785 (r 110409213 1057040 (r 108948491 14 (r 105450281 276 (l 105437027 1114135) (l 107680341 66061)) (r 110121691 133134 (l 110049811 2129937) (l 110354597 1038))) (r 111542609 16 (r 111279279 147980 (l 110854213 21) (l 111375787 2072)) (r 112426861 2198 (l 112276753 33) (l 113486311 144)))) (r 114519991 528 (r 113917981 528 (r 113897363 278548 (l 113771783 19) (l 113909729 15)) (r 114375223 2097173 (l 114367663 2097167) (l 114379831 167903253))) (r 114818303 17428 (r 114800311 41943194 (l 114793303 26) (l 114806623 131103)) (r 114819069 137447866399 (l 114818853 4620) .nil)))))
def rr22 : Cache := (r 97152511 2063 rr44 rr45)
def rr46 : Cache := (r 147848793 67118356 (r 143573791 2069 (r 129860113 131090 (r 128861311 8519701 (r 126908237 21 (l 124271243 20492) (l 126928677 1036)) (r 128958847 2062 (l 128958721 526477) (l 129852187 18))) (r 133152769 2684487706 (r 129950473 8589935136 (l 129891361 8912920) (l 130022401 10258)) (r 142577947 21 (l 133168771 131100) (l 142982139 2574)))) (r 147171217 23 (r 146133011 15 (r 143736553 19 (l 143735983 22) (l 146022187 32920)) (r 146982307 8388755 (l 146974507 2067) (l 146982361 524429))) (r 147597997 2067 (r 147283711 139280 (l 147214303 33) (l 147587071 524436)) (r 147628573 17 (l 147628029 4489233) (l 147652581 145))))) (r 153064063 2236951 (r 150469741 557205 (r 148270519 24 (r 148158391 131095 (l 148157473 22) (l 148158463 19)) (r 148354543 22 (l 148305631 131089) (l 148373221 27))) (r 151869331 19 (r 150601719 525838 (l 150478927 134217752) (l 151868251 23)) (r 151895047 20 (l 151887871 33554587) (l 153047683 29)))) (r 190717201 142 (r 169217869 22 (r 163763893 16 (l 153073189 2684356633) (l 163784479 2579)) (r 171565509 15 (l 169238527 8388765) (l 171640253 4195348))) (r 194336767 20 (r 192790963 17 (l 190717921 33297) (l 194060887 32784)) (r 194349733 530 (l 194347297 134250524) .nil)))))
def rr47 : Cache := (r 210874007 15 (r 199717149 262286 (r 197108221 16 (r 195591937 153 (r 194946313 2097178 (l 194942347 2068) (l 194975743 536)) (r 196870111 2129950 (l 196845361 32789) (l 197096191 2129941))) (r 199102471 8519832 (r 198989569 40981 (l 197130737 24) (l 199005823 16)) (r 199466471 65548 (l 199233409 12) (l 199708897 524309)))) (r 200777791 532 (r 200519821 2228247 (r 199753347 8388881 (l 199721089 2077) (l 199753471 34078743)) (r 200555743 533 (l 200548351 33554458) (l 200669701 536870939))) (r 201325001 275 (r 201261061 41943062 (l 200801921 17825811) (l 201281407 2075)) (r 201326143 18 (l 201325053 262417) .nil)))) (r 222524023 22 (r 217923301 524311 (r 217482841 2129937 (r 215897587 134774810 (l 210900373 2228244) (l 216221009 12)) (r 217883681 65809 (l 217633783 18) (l 217923161 65558))) (r 221708143 35782678 (r 220821123 14 (l 220785563 25) (l 220821221 15)) (r 221980289 16 (l 221726821 148) (l 222514693 25)))) (r 226972549 131086 (r 222800671 654 (r 222559823 4194586 (l 222532239 15) (l 222559973 4194323)) (r 224812771 19 (l 223097311 2097297) (l 224853721 144))) (r 227839351 32912 (r 227806939 2061 (l 227797741 35350) (l 227835841 19)) (r 228890551 151 (l 228889093 19) .nil)))))
def rr23 : Cache := (r 194838429 2392080 rr46 rr47)
def rr11 : Cache := (r 124098613 24 rr22 rr23)
def rr5 : Cache := (r 64487743 16 rr10 rr11)
def rr2 : Cache := (r 10577407 159 rr4 rr5)
def rr48 : Cache := (r 300939481 2147483674 (r 292042843 131085 (r 259752001 2097171 (r 248197153 19 (r 229600621 2099346 (l 229585539 2187) (l 229637851 145)) (r 257755009 2147483675 (l 253848733 24) (l 257950081 8388630))) (r 266305411 41943192 (r 260045791 8554518 (l 259979263 33562656) (l 260046847 34359738398)) (r 284940121 24 (l 284904307 524303) (l 287364709 524813)))) (r 295174141 136323607 (r 294294943 15 (r 293322629 262157 (l 292044373 14) (l 294288937 20)) (r 294428671 2076 (l 294392731 21) (l 294566249 4194323))) (r 295305159 532 (r 295256063 15 (l 295189987 2067) (l 295302963 12)) (r 296710501 154 (l 295632209 15) (l 296746159 2097178))))) (r 378360559 144 (r 325388023 16 (r 303775741 8528412 (r 301006749 1039 (l 300990463 131094) (l 303720121 11)) (r 306151423 30 (l 303792127 28) (l 306181783 28))) (r 338415079 8853 (r 335832631 545783960 (l 335796763 18) (l 337280583 70924)) (r 338476399 2148007963 (l 338474791 2068) (l 338477053 32)))) (r 388645603 23 (r 381558271 25 (r 381366409 530 (l 378455809 2099223) (l 381512207 13)) (r 386870447 67109141 (l 386356351 34834) (l 388185601 33554588))) (r 391183873 25 (r 389916671 21 (l 389410807 32911) (l 391112629 36184083)) (r 393739537 2147483675 (l 393689971 134250523) .nil)))))
def rr49 : Cache := (r 449704601 266 (r 439983601 148 (r 401603459 4194320 (r 401208331 8521746 (r 398206849 8592031899 (l 398204941 545259545) (l 398982407 1310994)) (r 401291941 17 (l 401285281 8218) (l 401555201 1118223))) (r 431789167 12 (r 402650111 65556 (l 402513931 2147483673) (l 402651967 32787)) (r 435266833 22 (l 431795047 524308) (l 439953781 8388626)))) (r 445020613 20 (r 443417701 167772181 (r 441636851 270 (l 441062663 4365) (l 443363821 142)) (r 443961061 524305 (l 443453641 41943064) (l 444403049 16395))) (r 446194621 41103 (r 445119743 5133 (l 445047781 524309) (l 445601341 524306)) (r 449109943 8216 (l 449055193 16) .nil)))) (r 519503011 2105362 (r 457781101 22 (r 455595409 34830 (r 454195561 2147483675 (l 449707441 2196) (l 455586211 557077)) (r 457517791 8210 (l 455678701 14) (l 457628683 16))) (r 459259903 21 (r 459182263 13 (l 459173431 22) (l 459201241 20)) (r 515445247 524307 (l 459275701 2578) (l 515893753 131093)))) (r 569800687 21 (r 520092673 2097682 (r 519958657 151 (l 519568417 27) (l 519962623 2199023387172)) (r 532672417 27 (l 532610821 8914971) (l 536866807 8388642))) (r 574802149 532 (r 574366753 2105879 (l 569808487 12) (l 574367461 33554452)) (r 588365473 2097167 (l 586005767 269) .nil)))))
def rr24 : Cache := (r 398011903 22 rr48 rr49)
def rr50 : Cache := (r 671628901 2064 (r 592561513 8730 (r 590348287 14 (r 588856201 8221 (r 588749521 33440 (l 588450169 19) (l 588777271 8389140)) (r 589182929 262159 (l 589110737 21) (l 589279231 524308))) (r 590610431 270 (r 590609681 17 (l 590489521 8730) (l 590610333 271)) (r 591264511 2097683 (l 591264371 279) (l 591392211 137238)))) (r 601645053 18 (r 593421001 20 (r 593229463 8214 (l 593078401 2097172) (l 593420719 131607)) (r 597277951 32783 (l 593492863 32) (l 601534981 18))) (r 607576063 8589935132 (r 607551103 8222 (l 607501897 19) (l 607551487 26)) (r 612366631 23 (l 612228103 20) (l 671584183 532))))) (r 779353087 15 (r 763117567 557207 (r 757155703 20 (r 676830157 16 (l 671665261 133142) (l 756721117 30)) (r 762673543 2097167 (l 762546601 32781) (l 763116577 8912917))) (r 776371201 8388632 (r 773139551 13 (l 771331579 131091) (l 776370211 8390683)) (r 777401089 32791 (l 777324161 14) (l 778821613 131605)))) (r 788527601 277 (r 782362799 16399 (r 781233007 143 (l 779810849 14) (l 781328257 27)) (r 787383697 134742165 (l 787343497 8421402) (l 787478323 538))) (r 797964053 1114126 (r 796413697 524307 (l 795955609 17) (l 796926007 14)) (r 798835969 33556506 (l 798355423 533) .nil)))))
def rr51 : Cache := (r 911363071 131596 (r 805300211 13 (r 802668511 2080 (r 802224127 23 (r 802120057 15 (l 799014911 65556) (l 802193407 26)) (r 802521571 536871449 (l 802285591 34111515) (l 802582351 529))) (r 804978721 17 (r 803102977 11 (l 802683397 524312) (l 803110019 20)) (r 805300003 2097170 (l 805169153 278) (l 805300007 65551)))) (r 887343103 537 (r 883106311 532 (r 843118411 524429 (l 805304831 16781334) (l 863589967 32784)) (r 887341573 22 (l 886799743 131595) (l 887342821 10264))) (r 898064521 2068 (r 891107311 11 (l 890239291 17) (l 898055563 22)) (r 908342131 17 (l 899414881 655378) .nil)))) (r 1039135843 22 (r 994276211 17 (r 918346789 536872983 (r 915450733 17 (l 915001783 131601) (l 916053121 131091)) (r 918454269 8390678 (l 918396929 1042) (l 992788393 22))) (r 1030894687 27 (r 1015203919 33296 (l 1012105069 526482) (l 1030889983 18)) (r 1038999817 16 (l 1032056737 149) (l 1039010977 20)))) (r 1040179177 524307 (r 1039790113 18 (r 1039603783 12 (l 1039587403 19) (l 1039786243 14)) (r 1039917313 22 (l 1039794337 19) (l 1039980547 2060))) (r 1149595807 2067 (r 1073733343 2097178 (l 1073602561 148) (l 1139760991 15)) (r 1176897751 8209 (l 1149604831 134218262) .nil)))))
def rr25 : Cache := (r 799013387 17 rr50 rr51)
def rr12 : Cache := (r 588366811 20 rr24 rr25)
def rr52 : Cache := (r 1525358353 536870936 (r 1186985983 8225 (r 1182728191 23 (r 1180955761 19 (r 1177499041 143 (l 1177482661 131093) (l 1177714687 25)) (r 1181218611 138 (l 1181027857 32791) (l 1182601169 14))) (r 1186155391 16 (r 1185140863 131084 (l 1185050683 8206) (l 1186155319 14)) (r 1186458853 2097683 (l 1186164079 33554581) (l 1186978693 24)))) (r 1224579073 531 (r 1203825281 1114128 (r 1203757861 8388627 (l 1194426491 11) (l 1203780901 8209)) (r 1215159241 32785 (l 1214929627 14) (l 1224512503 24))) (r 1343257519 19 (r 1224734359 23 (l 1224596353 22) (l 1224734431 23)) (r 1514311423 8720 (l 1343330689 33685528) (l 1524204817 32786))))) (r 1577046271 10389 (r 1564725551 20 (r 1554797863 14 (r 1526235133 8208 (l 1525483657 25) (l 1552745377 2067)) (r 1558453537 15 (l 1558358401 16) (l 1562370637 557073))) (r 1574961151 137438961696 (r 1574766643 529 (l 1574500777 20) (l 1574767393 131601)) (r 1576865791 2063 (l 1576769489 27) (l 1577045849 16)))) (r 1604842507 14 (r 1597671811 131095 (r 1592047489 134250517 (l 1591852417 15) (l 1592633467 14)) (r 1604445943 33554455 (l 1604440111 148) (l 1604452351 8388633))) (r 1606222327 15 (r 1605172357 34837 (l 1605165697 32915) (l 1605365263 18)) (r 1610283007 25 (l 1610251231 2083) .nil)))))
def rr53 : Cache := (r 2030531719 12 (r 1780478589 142 (r 1760785531 19 (r 1729744337 1048590 (r 1718793991 11 (l 1610600421 8205) (l 1727179807 524309)) (r 1740857803 529 (l 1729768321 14) (l 1741070053 20))) (r 1766212339 13 (r 1766176681 34960 (l 1760821471 147) (l 1766188051 131091)) (r 1774103563 12 (l 1773664861 8388626) (l 1780083301 23)))) (r 1830919681 14 (r 1798828697 1048592 (r 1780482047 1048594 (l 1780478911 2065) (l 1782108631 2097169)) (r 1816810057 14 (l 1798832081 1052948) (l 1830789703 24))) (r 1836806143 20 (r 1831115647 8388625 (l 1831087543 21) (l 1836806071 20)) (r 2024210137 13 (l 1988549273 266256) .nil)))) (r 2147205121 8214 (r 2078020963 20 (r 2064113347 18 (r 2063585281 144 (l 2061663517 13) (l 2063600521 17)) (r 2064117919 12 (l 2064113473 2097168) (l 2077753897 17))) (r 2080366303 8209 (r 2079833983 131094 (l 2079584707 16) (l 2079846529 18)) (r 2130702241 134217754 (l 2130434143 21) (l 2147074051 2147483807)))) (r 2356530367 557073 (r 2353795429 15 (r 2147483647 36 (l 2147477503 2097180) (l 2299205761 2097169)) (r 2354998081 32790 (l 2354750737 18) (l 2356515281 266))) (r 2365056497 275 (r 2362441271 24 (l 2362179583 18) (l 2362441331 65804)) (r 2370535423 131095 (l 2369982751 15) .nil)))))
def rr26 : Cache := (r 1610600063 20 rr52 rr53)
def rr54 : Cache := (r 3129469103 17039381 (r 2449008643 15 (r 2407661317 26 (r 2406280673 16395 (r 2372664193 12 (l 2372328157 32791) (l 2372918143 22)) (r 2407514341 131088 (l 2407466731 13) (l 2407515871 8388628))) (r 2430205927 23 (r 2430031081 150 (l 2408005533 327696) (l 2430187411 20)) (r 2430318409 16 (l 2430205951 151) (l 2448903073 16)))) (r 2707795789 33300 (r 2685888343 16 (r 2449454191 34078872 (l 2449024951 149) (l 2622536023 15)) (r 2686661251 17 (l 2686516453 17) (l 2707320631 24))) (r 3109115833 16 (r 3051910357 524436 (l 2707816063 27) (l 3052468721 1048597)) (r 3119116453 8211 (l 3109618693 17) (l 3119137057 2065))))) (r 3208880221 143 (r 3154110403 8210 (r 3153539071 526 (r 3149392009 148 (l 3148995547 17) (l 3149897521 21)) (r 3154092497 16403 (l 3153719551 17) (l 3154092541 33300))) (r 3195539329 16 (r 3185590657 20 (l 3185072497 2060) (l 3191865343 27)) (r 3208504801 33554454 (l 3208500751 8207) (l 3208749151 131216)))) (r 3220289603 5259281 (r 3210135427 14 (r 3209166847 2203 (l 3209160727 25) (l 3209681953 522)) (r 3210343183 8207 (l 3210331393 526) (l 3210739711 2586))) (r 3220827647 1036 (r 3220676611 32914 (l 3220545541 2063) (l 3220695041 23)) (r 3221200127 262156 (l 3221200029 132109) .nil)))))
def rr55 : Cache := (r 4159668223 24 (r 3592441471 530 (r 3547633381 527 (r 3481555081 18 (r 3459530927 262165 (l 3454935697 34839) (l 3479232049 8202)) (r 3482133913 17 (l 3481559551 2065) (l 3532353361 169904663))) (r 3560957177 1039 (r 3560166319 21 (l 3548939143 14) (l 3560378369 18)) (r 3564616243 18 (l 3560957949 132115) (l 3592282039 524817)))) (r 4126699519 2060 (r 3633424147 16 (r 3597653963 65554 (l 3592879471 8211) (l 3597659551 8388626)) (r 3673385623 33562643 (l 3633441157 2062) (l 3673438213 16))) (r 4156522561 530 (r 4128227329 32786 (l 4127202943 15) (l 4156023049 144)) (r 4159189249 22 (l 4159168771 8717) .nil)))) (r 4594934023 33685524 (r 4294148101 526354 (r 4260632449 23 (r 4159700983 26 (l 4159689091 536872984) (l 4159971331 40984)) (r 4261379209 131220 (l 4260888607 21) (l 4261412863 30))) (r 4562494021 15 (r 4558467769 532497 (l 4294434817 23) (l 4559042977 526351)) (r 4594354441 2060 (l 4562494177 13) (l 4594933033 17)))) (r 4710858751 19 (r 4598417191 8421393 (r 4598382949 8388627 (l 4597831939 131085) (l 4598416909 8720)) (r 4709996167 15 (l 4707591169 21) (l 4710822811 144))) (r 4730116087 21 (r 4723825297 22 (l 4713078737 1048590) (l 4724883453 527)) (r 4730404817 271 (l 4730398721 4366) .nil)))))
def rr27 : Cache := (r 3221219327 4367 rr54 rr55)
def rr13 : Cache := (r 2372039881 2065 rr26 rr27)
def rr6 : Cache := (r 1177173769 134217749 rr12 rr13)
def rr56 : Cache := (r 6234038537 17419 (r 4898342047 19 (r 4859800051 2070 (r 4747942789 24 (r 4747364353 20 (l 4743790171 16) (l 4747365751 18)) (r 4815105157 14 (l 4812555203 18) (l 4859783959 20))) (r 4860664777 8388631 (r 4860411901 18 (l 4860052891 15) (l 4860608503 17)) (r 4897796803 525 (l 4860673921 163865) (l 4898049901 147)))) (r 5373287323 16 (r 4898937727 19 (r 4898908381 2068 (l 4898413441 142606357) (l 4898909623 20)) (r 5246373709 8912913 (l 5245071973 131092) (l 5372673463 2097168))) (r 6102973441 16 (r 5375852057 4109 (l 5373313993 17) (l 5415043969 139283)) (r 6184738837 15 (l 6104162569 12) (l 6233436577 14))))) (r 6417001411 24 (r 6298778011 524309 (r 6249586687 20 (r 6238531969 529 (l 6238155103 2097680) (l 6249586561 524302)) (r 6250625929 2147491998 (l 6249863929 657426) (l 6298021129 2062))) (r 6390684577 18 (r 6299826583 19 (l 6298784017 8390801) (l 6307454977 144)) (r 6392106723 4119 (l 6391074847 524310) (l 6416617891 14)))) (r 6421428901 524434 (r 6418333693 8210 (r 6417809407 20 (l 6417797167 19) (l 6418333183 18)) (r 6420658807 524305 (l 6420172567 20) (l 6421299361 146))) (r 6441005023 536870936 (r 6440345761 657430 (l 6440329381 524303) (l 6440960011 16)) (r 6441353221 33587735 (l 6441271103 65551) .nil)))))
def rr57 : Cache := (r 8318329609 22 (r 7185758869 524948 (r 7097445013 18 (r 6908722657 12 (r 6442432511 273 (l 6442432509 32782) (l 6442450941 8423443)) (r 7043284357 11 (l 6963120127 8388627) (l 7094675503 23))) (r 7120768741 8210 (r 7098731053 19 (l 7098599653 21) (l 7098744823 8207)) (r 7183248691 17 (l 7139105737 2063) (l 7185705433 14)))) (r 7347224503 530 (r 7320313783 529 (r 7262939881 524301 (l 7194439883 1039) (l 7267277239 8336)) (r 7324497559 20 (l 7324301473 131087) (l 7345879259 15))) (r 8311039369 2097169 (r 8254406143 528 (l 8248160161 131092) (l 8256453769 14)) (r 8318158873 16 (l 8312038171 529) .nil)))) (r 9421514551 8519698 (r 8588861443 20 (r 8522758417 20 (r 8321304577 9 (l 8318374531 2132112) (l 8321465311 2097807)) (r 8522760703 29 (l 8522760577 20) (l 8588345347 21))) (r 9196838647 2068 (r 9124988227 32786 (l 8588877823 29) (l 9127252891 2068)) (r 9419004421 133144 (l 9199121023 18) (l 9420531451 21)))) (r 9494149123 131087 (r 9426145327 16 (r 9421645621 14 (l 9421645339 17) (l 9421717471 149)) (r 9490694113 525 (l 9446073577 14) (l 9491496961 17))) (r 9630061957 524306 (r 9495829261 32786 (l 9494165221 23) (l 9554828617 15)) (r 9720152137 18 (l 9719581561 14) .nil)))))
def rr28 : Cache := (r 6441383939 17 rr56 rr57)
def rr58 : Cache := (r 12614156287 2064 (r 12438476929 17 (r 10746425143 13 (r 9795640321 2097168 (r 9721142857 12 (l 9720805267 2065) (l 9721320283 131088)) (r 9796817539 2068 (l 9796099801 2097688) (l 10746048403 21))) (r 10831265509 147 (r 10831193311 8206 (l 10746644119 145) (l 10831245133 528)) (r 12200835721 17 (l 10984291093 15) (l 12202866073 534)))) (r 12516354317 19 (r 12499172863 8209 (r 12466872163 17 (l 12441313441 32781) (l 12496884709 20)) (r 12501251731 25 (l 12501158767 15) (l 12501251857 2063))) (r 12599593087 21 (r 12596036251 15 (l 12517884031 40981) (l 12597568033 8212)) (r 12599687167 23 (l 12599664433 33554452) (l 12614139907 15))))) (r 12882796543 131093 (r 12835582093 16 (r 12782157697 524309 (r 12742619041 145 (l 12735340417 19) (l 12779817341 11)) (r 12834039727 16 (l 12784238589 16399) (l 12834043777 32783))) (r 12880396651 2063 (r 12842857801 13 (l 12842598721 131089) (l 12851118337 15)) (r 12880634191 13 (l 12880437601 2063) (l 12882255877 8388628)))) (r 14389116881 16842776 (r 14240659333 24 (r 13926244069 40976 (l 12882804607 2068) (l 13928560141 17)) (r 14371517737 14 (l 14278211347 13) (l 14371518103 18))) (r 15887264563 14 (r 14579639497 32784 (l 14390543801 13) (l 14693542711 131090)) (r 16624123903 23 (l 16496328703 14) .nil)))))
def rr59 : Cache := (r 21662469607 524305 (r 18843434941 149 (r 17176674313 131093 (r 16638673057 32790 (r 16636764673 20 (l 16626188353 8723) (l 16636772863 16)) (r 17042530303 22 (l 16642930621 18) (l 17043546271 524315))) (r 18834870409 16 (r 18393642121 2070 (l 18379758469 8207) (l 18398278753 15)) (r 18839984389 8208 (l 18837626641 10254) (l 18843399067 32910)))) (r 19440295003 15 (r 19249070251 524310 (r 18978359329 32783 (l 18962244481 8718) (l 18991663333 2097172)) (r 19261296641 4115 (l 19260122383 14) (l 19439136001 524301))) (r 21493288237 8390804 (r 19592200063 8211 (l 19441591993 33554455) (l 19595507713 14)) (r 21493292983 18 (l 21493292929 133140) .nil)))) (r 25485238081 8216 (r 24935271457 11 (r 24843846751 40977 (r 21662531017 8388630 (l 21662494207 2063) (l 24405741697 15)) (r 24876764293 12 (l 24843929647 2191) (l 24876948013 16))) (r 25199179417 148 (r 25194763537 18 (l 25002504097 20) (l 25194985897 32785)) (r 25470664831 134225946 (l 25232739929 16400) (l 25485052027 14)))) (r 25685867173 33554454 (r 25682774017 20 (r 25668067213 14 (l 25562738689 8391185) (l 25682111011 32788)) (r 25685392351 8519704 (l 25685344417 20) (l 25685590657 143))) (r 25763987467 15 (r 25760875267 19 (l 25685917687 21) (l 25761391237 16)) (r 25764036607 148 (l 25764019711 167772183) .nil)))))
def rr29 : Cache := (r 16624183297 15 rr58 rr59)
def rr14 : Cache := (r 9720307711 17 rr28 rr29)
def rr60 : Cache := (r 37682233627 13 (r 33246352417 2066 (r 28378750693 8207 (r 27852434641 19 (r 27837802897 12 (l 25765406753 15) (l 27847388761 2097683)) (r 27894164561 12 (l 27857119999 13) (l 28173143269 14))) (r 28483075813 534 (r 28394970271 2063 (l 28394969989 8206) (l 28481288203 131598)) (r 28743040273 16 (l 28742986201 18) (l 33017366401 18)))) (r 33285860863 534 (r 33271498243 15 (r 33252179497 14 (l 33247986217 524304) (l 33252180487 8388627)) (r 33277345663 22 (l 33272825881 8208) (l 33285611521 2068))) (r 36754827601 13 (r 34355150881 17 (l 33285865471 131097) (l 34355273761 19)) (r 36787335271 19 (l 36782075929 12) (l 37676023807 524310))))) (r 43320342409 12 (r 38881230721 2071 (r 37928565793 131090 (r 37686762193 18 (l 37686273847 16) (l 37686869881 532503)) (r 37978906633 14 (l 37957271479 8388626) (l 38522604037 16))) (r 39186755071 2097168 (r 38885086441 21 (l 38883294847 8390674) (l 39186380833 8205)) (r 39191276911 16 (l 39187073953 8716) (l 42986585731 524302)))) (r 50465467121 20 (r 49872371709 264208 (r 43325063167 20 (l 43324978999 10380) (l 49867467841 529)) (r 50398358833 19 (l 50392596481 2097298) (l 50398371601 8421396))) (r 51362427397 16 (r 51342474751 2071 (l 51342344191 2099216) (l 51362412547 16)) (r 51370639843 8209 (l 51364466977 32786) .nil)))))
def rr61 : Cache := (r 77765978611 131216 (r 66035249143 16 (r 55704977407 19 (r 51527925793 15 (r 51521734027 143 (l 51371835391 2097305) (l 51521774977 19)) (r 51528073213 27 (l 51528039391 537395739) (l 51539607551 15))) (r 56962638181 133132 (r 55788341201 65551 (l 55714241413 21) (l 56750567557 14)) (r 58594801303 35651607 (l 57479920513 20) (l 58595998213 131090)))) (r 68718952447 31 (r 68182084489 21 (r 66504375841 8388628 (l 66035253121 529) (l 66555084961 526359)) (r 68710170691 12 (l 68706353251 18) (l 68718821377 32790))) (r 75953176603 12 (r 75352033837 139 (l 75352022833 19) (l 75373593601 2097167)) (r 77040507391 131212 (l 75966523393 533) .nil)))) (r 100931442641 12 (r 85973172151 8208 (r 78372612163 33554454 (r 77770562137 16 (l 77766541183 18) (l 78368798407 2063)) (r 78382534039 8210 (l 78382479361 20) (l 85973171941 13))) (r 100779040771 13 (r 86649976759 8846 (l 86649444589 2062) (l 99359166217 524301)) (r 100797496831 20 (l 100780538281 2061) (l 100930830337 2190)))) (r 102743670751 131090 (r 102680748031 14 (r 100931731409 16399 (l 100931600383 537) (l 101938900897 8388761)) (r 102742885381 12 (l 102741573631 26) (l 102742950529 529))) (r 103057326241 524432 (r 103043418913 15 (l 102743670781 33562644) (l 103056078847 8388628)) (r 103058112511 539099671 (l 103057432741 14) .nil)))))
def rr30 : Cache := (r 51371429677 19 rr60 rr61)
def rr62 : Cache := (r 156749220769 12 (r 137422045183 532 (r 133094109193 131084 (r 114972164023 13 (r 113579141761 14 (l 110557941553 8215) (l 113579881087 2061)) (r 117549873313 20 (l 117548339863 22) (l 133086054529 19))) (r 137412739231 2190 (r 136348565503 18 (l 133109380489 33554451) (l 136364134561 8421395)) (r 137421389857 147 (l 137420996737 20) (l 137421905953 22)))) (r 151915079713 20 (r 150675929737 16 (r 137437872127 524314 (l 137437511683 529) (l 147149422309 14)) (r 150747219841 26 (l 150704066143 11) (l 151829082241 8519699))) (r 154090420741 2060 (r 151934205823 8218 (l 151933306381 655376) (l 154080966667 15)) (r 155541263593 2097167 (l 155539472383 19) (l 156736405723 22))))) (r 265985982463 526 (r 204501906337 28 (r 173299756573 13 (r 156765857719 2097169 (l 156764809219 12) (l 156766306231 147)) (r 200020066177 16 (l 195245929609 8203) (l 201595027327 22))) (r 206116487167 32787 (r 205481530561 18 (l 205369497103 17) (l 205487273983 18)) (r 227155188613 23 (l 227154757033 18) (l 234383998903 15)))) (r 274827034723 16 (r 272729642881 8207 (r 266218701313 13 (l 266017376257 20) (l 266218828417 32783)) (r 272730423169 2147483673 (l 272729643007 524308) (l 274825478461 24))) (r 274842517603 16 (r 274842181897 526352 (l 274841862403 20) (l 274842255427 557074)) (r 301408139941 14 (l 274842779647 21) .nil)))))
def rr63 : Cache := (r 806379978751 23 (r 532035005737 14 (r 403140763657 144 (r 303867832321 528 (r 303829579843 139787 (l 303658171759 526) (l 303866536069 524304)) (r 313494331393 14 (l 311083138999 17) (l 313532612461 8388758))) (r 412224585727 18 (r 407763943297 2064 (l 403725631489 655378) (l 412224315127 32788)) (r 455701098373 131094 (l 412249747423 2097171) (l 528282024841 163857)))) (r 607736133349 19 (r 549686607871 524305 (r 549683986633 14 (l 549650809627 16) (l 549684503041 8208)) (r 607662057601 131090 (l 549687132289 144) (l 607735085059 131598))) (r 627065224921 32786 (r 626950389763 131087 (l 607737872101 2068) (l 626988081079 131213)) (r 796062775813 15 (l 780983730337 524431) .nil)))) (r 1648898342911 10254 (r 1099376361463 528 (r 1064730364729 8388627 (r 824464900087 23 (l 807452803063 531) (l 824497406209 13)) (r 1090787483521 11 (l 1064883451903 16) (l 1099373740291 524308))) (r 1254122061823 16 (r 1177195378189 524304 (l 1099503239167 25) (l 1205979840229 527)) (r 1612760219647 524306 (l 1612760218897 15) (l 1642959192031 2228367)))) (r 6451039797247 2068 (r 2199002152993 12 (r 2128156294177 2064 (l 2128155213823 16) (l 2199001759777 32782)) (r 3224983568383 131090 (l 2199006445567 20) (l 3287797463557 13))) (r 19447578345343 18 (r 8796067856383 18 (l 8519067627649 14) (l 17590038552577 13)) (r 35177929621507 10 (l 20066086682623 529) .nil)))))
def rr31 : Cache := (r 301494960127 28 rr62 rr63)
def rr15 : Cache := (r 103062235169 14 rr30 rr31)
def rr7 : Cache := (r 25764487183 19 rr14 rr15)
def rr3 : Cache := (r 4741068439 2097684 rr6 rr7)
def rr1 : Cache := (r 229566853 18 rr2 rr3)

def table := rr1

def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_node {d hi : Nat} {ps : List Nat} {l r : Cache}
    (ok : (0 < d && ps == scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) :
    validate (.node d hi ps l r) = true := by
  simp only [validate, ok, left, right, Bool.true_and]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified32 : validate rr32=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified33 : validate rr33=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified16 : validate rr16=true := checked_node (by decide +kernel) verified32 verified33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified34 : validate rr34=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified35 : validate rr35=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified17 : validate rr17=true := checked_node (by decide +kernel) verified34 verified35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified8 : validate rr8=true := checked_node (by decide +kernel) verified16 verified17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified36 : validate rr36=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified37 : validate rr37=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified18 : validate rr18=true := checked_node (by decide +kernel) verified36 verified37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified38 : validate rr38=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified39 : validate rr39=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified19 : validate rr19=true := checked_node (by decide +kernel) verified38 verified39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified9 : validate rr9=true := checked_node (by decide +kernel) verified18 verified19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified4 : validate rr4=true := checked_node (by decide +kernel) verified8 verified9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified40 : validate rr40=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified41 : validate rr41=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified20 : validate rr20=true := checked_node (by decide +kernel) verified40 verified41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified42 : validate rr42=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified43 : validate rr43=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified21 : validate rr21=true := checked_node (by decide +kernel) verified42 verified43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified10 : validate rr10=true := checked_node (by decide +kernel) verified20 verified21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified44 : validate rr44=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified45 : validate rr45=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified22 : validate rr22=true := checked_node (by decide +kernel) verified44 verified45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified46 : validate rr46=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified47 : validate rr47=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified23 : validate rr23=true := checked_node (by decide +kernel) verified46 verified47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified11 : validate rr11=true := checked_node (by decide +kernel) verified22 verified23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified5 : validate rr5=true := checked_node (by decide +kernel) verified10 verified11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified2 : validate rr2=true := checked_node (by decide +kernel) verified4 verified5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified48 : validate rr48=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified49 : validate rr49=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified24 : validate rr24=true := checked_node (by decide +kernel) verified48 verified49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified50 : validate rr50=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified51 : validate rr51=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified25 : validate rr25=true := checked_node (by decide +kernel) verified50 verified51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified12 : validate rr12=true := checked_node (by decide +kernel) verified24 verified25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified52 : validate rr52=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified53 : validate rr53=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified26 : validate rr26=true := checked_node (by decide +kernel) verified52 verified53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified54 : validate rr54=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified55 : validate rr55=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified27 : validate rr27=true := checked_node (by decide +kernel) verified54 verified55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified13 : validate rr13=true := checked_node (by decide +kernel) verified26 verified27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified6 : validate rr6=true := checked_node (by decide +kernel) verified12 verified13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified56 : validate rr56=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified57 : validate rr57=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified28 : validate rr28=true := checked_node (by decide +kernel) verified56 verified57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified58 : validate rr58=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified59 : validate rr59=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified29 : validate rr29=true := checked_node (by decide +kernel) verified58 verified59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified14 : validate rr14=true := checked_node (by decide +kernel) verified28 verified29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified60 : validate rr60=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified61 : validate rr61=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified30 : validate rr30=true := checked_node (by decide +kernel) verified60 verified61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified62 : validate rr62=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified63 : validate rr63=true := checked_node (by decide +kernel) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel)) (checked_node (by decide +kernel) (by decide +kernel) (by decide +kernel))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified31 : validate rr31=true := checked_node (by decide +kernel) verified62 verified63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified15 : validate rr15=true := checked_node (by decide +kernel) verified30 verified31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified7 : validate rr7=true := checked_node (by decide +kernel) verified14 verified15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified3 : validate rr3=true := checked_node (by decide +kernel) verified6 verified7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified1 : validate rr1=true := checked_node (by decide +kernel) verified2 verified3
theorem all_checked : validate table=true := verified1

namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem choices_eq_reference (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=ElevenCensusReplay.choices present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [choices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]


end OMA.Rows283

/-! The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/


namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- Zero requests the reference test, one keeps the candidate, and a larger
value proposes a proper divisor. Keeping an extra number merely adds a case. -/
def hintedReject (hint : Nat → Nat) (p : Nat) : Bool :=
  match hint p with
  | 0 => excludesComposite p
  | 1 => false
  | d+2 => Core243Event.divisorReject p (d+2)

theorem hintedReject_sound (hint : Nat → Nat) {p : Nat} (hp : p.Prime) :
    hintedReject hint p = false := by
  unfold hintedReject
  split
  · exact Bool.eq_false_iff.mpr (fun h => excludesComposite_sound h hp)
  · rfl
  · exact Bool.eq_false_iff.mpr (fun h => Core243Event.divisorReject_sound h hp)

/-- A certificate can replace this lookup with numeric hints. The proof of
catalogue completeness holds for every possible lookup function. -/
def hints (_p : Nat) : Nat := 0

def choicesWith (hint : Nat → Nat) (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    !hintedReject hint p)).insertionSort (· ≤ ·)

private theorem transfer_mem (hint : Nat → Nat) {side a s S p lo hi}
    (r : Realizes side a s S) (hp : p ∈ S) (old : p ∈ choices side s lo hi) :
    p ∈ choicesWith hint side s lo hi := by
  simp only [choices, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true] at old
  simp only [choicesWith, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true]
  exact ⟨old.1, old.2.1, by simp [hintedReject_sound hint (r.state.future _ hp).1]⟩

private theorem transfer_catalog (hint : Nat → Nat) {side a s S lo hi}
    (r : Realizes side a s S) (lo2 : 2 ≤ lo)
    (old : Cata s.openPrimes.toFinset S ((choices side s lo hi).map (tag s)) hi) :
    Cata s.openPrimes.toFinset S ((choicesWith hint side s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choicesWith,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2 ≤ p ∧ p ≤ hi
    omega
  · intro p hp small used
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (old.cover p hp small used)
    have same : q=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst q
    exact List.mem_map.mpr ⟨p,transfer_mem hint r hp hq,eq⟩

inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then prices s xs C else s.openPrimes.zip (codes.map (decode C xs))

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choicesWith hints side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)
end OMA.ElevenParentRapid.GuidedFull
namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenReplayCap

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {side : Bool} {a s S hi C p rich codes} (r : Realizes side a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)

private theorem zip_cover {α : Type} (xs : List α) (ps : List Nat) {p} (h : p∈ps.take xs.length) :
    ∃x∈xs.zip ps,x.2=p := by
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons q qs =>
      rcases List.mem_cons.mp h with eq|h
      · exact ⟨(x,q),List.mem_cons_self,eq.symm⟩
      · obtain ⟨z,hz,e⟩:=ih qs h
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem run_sound {side : Bool} {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes side a s S) : run side fuel s t≠true := by
  induction fuel generalizing s S t with
  | zero => rintro e; cases e
  | succ k ih =>
    obtain ⟨scale,rich,codes,kids⟩:=t
    intro h
    have below:=below_two real ha
    simp only [run,not_le_of_gt below,if_false] at h
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    have wide : hi ≤ C := le_max_left _ _
    let ps:=choicesWith hints side s (floor s) C
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=side) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (transfer_mem hints real hp mem)
      (transfer_catalog hints real (real.first_two.trans (le_max_left _ _)) cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenParentRapid.GuidedFull

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)

def decodeCodes : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let digit := b%16
    let (x,t) := if b%2==0 then (0,b/2) else if digit==15 then ((b/16)%256,b/4096)
      else (([1,7,6,13,12,18,19][digit/2]?).getD 0,b/16)
    let (xs,tail) := decodeCodes k t
    (x::xs,tail)

def decodeNodes : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let n:=b%32
    if n==31 then decodeNodes k (b/8192) (.ref ((b/32)%256)::stack) else
    let mode:=(b/32)%16
    let scale:=([0,1,2,4,8,16,32,64][mode%8]?).getD 0
    let (codes,t):=decodeCodes ((b/512)%16) (b/8192)
    decodeNodes k t (.step scale (8 ≤ mode) codes (stack.take n)::stack.drop n)

def unpack (n b : Nat) : Tree := (decodeNodes n b []).headD (.ref 0)

def same (p q : Point) : Bool :=
  p.1==q.1 && p.2.first==q.2.first && p.2.twos==q.2.twos &&
  p.2.denominator==q.2.denominator && p.2.parts==q.2.parts && p.2.openPrimes==q.2.openPrimes

private theorem same_sound {p q : Point} (eq : same p q=true) : p=q := by
  rcases p with ⟨k,⟨O,ps,D,z,f⟩⟩
  rcases q with ⟨k',⟨O',ps',D',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def refMatch (refs : List Point) (i : Nat) (p : Point) : Bool :=
  match refs[i]? with | some q=>same p q | none=>false

def fill (witness : Nat → Plan) : Nat → Tree → Plan
  | 0,.ref i => witness i
  | 0,.step _ _ _ _ => .node 0 false [] []
  | _+1,.ref i => witness i
  | k+1,.step scale rich codes kids => .node scale rich codes (kids.map (fill witness k))

abbrev Pool := Bool → Node → Nat → Nat → List Nat

def checkWith (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=pool side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>checkWith pool side refs k (after s p) t)

abbrev check := checkWith (choicesWith hints)

/-- A table or specialized enumerator can prove the same subtree claim by
agreeing with the reference catalogue on every input. -/
theorem useExact {pool : Pool}
    (same : ∀ side s lo hi, pool side s lo hi = choicesWith hints side s lo hi)
    {side refs k s t} (ok : checkWith pool side refs k s t = true) :
    check side refs k s t = true := by
  have eq : pool = choicesWith hints := funext fun side => funext fun s =>
    funext fun lo => funext fun hi => same side s lo hi
  subst pool
  exact ok

private theorem all_zip {α β γ : Type} (f : α→β) (a : α→γ→Bool) (b : β→γ→Bool)
    (step : ∀x y,a x y=true → b (f x) y=true) (xs : List α) (ys : List γ)
    (yes : (xs.zip ys).all (fun (x,y)=>a x y)=true) :
    ((xs.map f).zip ys).all (fun (x,y)=>b x y)=true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at yes
      simpa only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
        using And.intro (step x y yes.1) (ih ys yes.2)

theorem sound {side : Bool} (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenParentRapid.GuidedFull.run side q.1 q.2 (witness i)=true) :
    ∀k s t,check side refs k s t=true → ElevenParentRapid.GuidedFull.run side k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenParentRapid.GuidedFull.run side k s (witness i)=true := by
    unfold refMatch at h
    cases e : refs[i]? with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have eq := same_sound h
      subst q
      exact known i (k,s) e
  intro k
  induction k with
  | zero =>
    intro s t h
    cases t with
    | ref i => exact hit i 0 s h
    | step => simp [check,checkWith] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check,checkWith] at h
      simp only [fill,ElevenParentRapid.GuidedFull.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
          apply Bool.and_eq_true_iff.mpr
          refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
          apply all_zip (fill witness k) (fun t p=>check side refs k (after s p) t)
            (fun t p=>ElevenParentRapid.GuidedFull.run side k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (side : Bool) (p : Point) := ∃t,ElevenParentRapid.GuidedFull.run side p.1 p.2 t=true

theorem join {side : Bool} (p : Point) (refs : List {q : Point // Closed side q}) (tree : Tree)
    (yes : check side (refs.map Subtype.val) p.1 p.2 tree=true) : Closed side p := by
  classical
  let witness : Nat → Plan := fun (i : Nat) => match refs[i]? with
    | some q=>Classical.choose q.property
    | none=>Plan.node 0 false [] []
  refine ⟨fill witness p.1 tree,sound _ witness ?_ p.1 p.2 tree yes⟩
  intro i q h
  cases e : refs[i]? with
  | none => simp [List.getElem?_map,e] at h
  | some r =>
    have eq : r.val=q := by simpa [List.getElem?_map,e] using h
    subst q
    simpa only [witness,e] using Classical.choose_spec r.property

theorem atRoot {side : Bool} {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed side p) :
    ∃t,ElevenParentRapid.GuidedFull.run side fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedFullChunks


namespace OMA.ElevenGuidedFullChunks
open Finset ElevenCensusReplay ElevenReplaySound
theorem close {side : Bool} {fuel : Nat} {s : Node} (done : Closed side (fuel,s)) :
    ∀ (a : Nat) (S : Finset Nat), 262 ≤ a → ¬Realizes side a s S := by
  obtain ⟨plan,hplan⟩ := done
  intro a S ha real
  exact ElevenParentRapid.GuidedFull.run_sound ha fuel s plan S real hplan

abbrev Box := Point × Tree
abbrev Ticket (side : Bool) := {x : Box // Closed side x.1}
abbrev good (side : Bool) (x : Box) (rs : List Box) := check side (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
def give {side : Bool} (x : Box) (rs : List (Ticket side)) (ok : good side x (rs.map Subtype.val)) : Ticket side := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok
end OMA.ElevenGuidedFullChunks

/-! A checked memo table for the five parent tests used by a forest cut. -/
namespace OMA.ElevenMemo
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull ElevenGuidedFullChunks

inductive Table where
  | empty
  | node (key value : Nat) (left right : Table)

def lookup (p : Nat) : Table → Nat
  | .empty => multFloor p
  | .node key value left right =>
    if p=key then value else if p<key then lookup p left else lookup p right

def correct : Table → Bool
  | .empty => true
  | .node key value left right =>
    value == multFloor key && correct left && correct right

theorem lookup_correct {t : Table} (h : correct t=true) (p : Nat) :
    lookup p t = multFloor p := by
  induction t with
  | empty => rfl
  | node key value l r hl hr =>
    simp only [correct,Bool.and_eq_true,beq_iff_eq] at h
    by_cases eq : p=key
    · subst p; simpa [lookup] using h.1.1
    · simp only [lookup,if_neg eq,hl h.1.2,hr h.2,ite_self]

theorem correct_node {k v l r} (h : v=multFloor k)
    (hl : correct l=true) (hr : correct r=true) : correct (.node k v l r)=true := by
  simp [correct,h,hl,hr]

def priced (t : Table) (on : Bool) (p : Nat) : Nat :=
  if on then shifted p (lookup p t) else p

private theorem price_eq {t : Table} (ok : correct t=true) (s : Node) (p : Nat) :
    priced t (enabled s) p = effect s p := by simp [priced,effect,lookup_correct ok]

def floors (t : Table) (s : Node) (ps : List Nat) (c : Nat) : Prices :=
  let on := enabled s
  let stages := ps.map (fun p => (spent s p,priced t on p))
  let start := s.openPrimes.map (fun r => (r,c+1))
  let first := stages.foldl (fun acc item => match item.1 with
    | [r] => lowerAt acc r item.2 | _ => acc) start
  stages.foldl (fun acc item => match item.1 with
    | _::_::_ => match bestSlot item.1 acc with
      | some (r,_) => lowerAt acc r item.2
      | none => acc
    | _ => acc) first

theorem floors_eq {t : Table} (ok : correct t=true) (s : Node) (xs : List Nat) (c : Nat) :
    floors t s xs c = prices s xs c := by
  simp only [floors,prices,price_eq ok] <;> rfl

def validMemo (t : Table) (s : Node) (xs : List Nat) (c : Nat) (ps : Prices) (rich : Bool) : Bool :=
  let on := enabled s
  ps.map Prod.fst == s.openPrimes && ps.all (fun (_,l) => 2 ≤ l && l ≤ c+1) &&
  xs.all (fun p => (spent s p).isEmpty ||
    ps.any (fun (r,l) => (p+1)%r==0 && (l ≤ p || (rich && l ≤ priced t on p))))

def loss (t : Table) (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps := x::xs
  let prices := if codes.isEmpty then floors t s ps scan else s.openPrimes.zip (codes.map (decode scan ps))
  let v := upper s ps x scan prices
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    validMemo t s ps scan prices rich

theorem loss_eq {t : Table} (ok : correct t=true) : loss t = ElevenParentRapid.GuidedFull.failure := by
  funext s c rich codes x xs
  simp only [loss,ElevenParentRapid.GuidedFull.failure,getPrices,validMemo,
    ElevenParentRapid.GuidedFull.valid,floors_eq ok,price_eq ok] <;> rfl

def test (t : Table) (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N := 2^s.twos
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps := pool side s (floor s) scan
    let n := kids.length
    let suff := ps.drop n
    (match suff with | [] => true | q::qs => hi < q || loss t s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (node,p) => test t pool side refs k (after s p) node)

theorem test_eq {t : Table} (ok : correct t=true) (pool : Pool) (side : Bool)
    (refs : List Point) (k : Nat) (s : Node) (tree : Tree) :
    test t pool side refs k s tree = checkWith pool side refs k s tree := by
  induction k generalizing s tree with
  | zero => cases tree <;> rfl
  | succ k ih =>
    cases tree with
    | ref i => rfl
    | step scale rich codes kids =>
      simp only [test,checkWith,loss_eq ok,ih] <;> rfl

end OMA.ElevenMemo

/-! In a sorted list of positive prime slots, a partial product that already
exceeds the horizon cannot acquire any later prime. The original dyadic row
for the current product is still required. -/
namespace OMA.ElevenSortedCatalogue
open ElevenCensusReplay Rows283.RowCache

def orderedFrom (lo : Nat) : List Nat → Bool
  | [] => true
  | c::cs => lo≤c && orderedFrom c cs

private theorem lower {lo : Nat} {xs : List Nat} (ok : orderedFrom lo xs=true) :
    ∀c∈xs, lo≤c := by
  induction xs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    simp only [orderedFrom,Bool.and_eq_true,decide_eq_true_eq] at ok
    intro c mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ok.1
    · exact ok.1.trans (ih ok.2 c tail)

private theorem only_row (emit : Nat→List Nat) (h d : Nat) (xs : List Nat)
    (large : ∀x∈xs,h<x*d) : Fast.walk emit h xs d=emit d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [Fast.walk,if_neg (Nat.not_le_of_gt (large x List.mem_cons_self))]
      using ih (fun y hy=>large y (List.mem_cons_of_mem _ hy))

def walk (emit : Nat→List Nat) (h : Nat) : List Nat→Nat→List Nat
  | [],d => emit d
  | x::xs,d =>
    let next := x*d
    if next≤h then walk emit h xs d ++ walk emit h xs next else emit d

theorem walk_eq (emit : Nat→List Nat) (h : Nat) {lo : Nat} (xs : List Nat) (d : Nat)
    (sorted : orderedFrom lo xs=true) : walk emit h xs d=Fast.walk emit h xs d := by
  induction xs generalizing lo d with
  | nil => rfl
  | cons x xs ih =>
    have tail := (Bool.and_eq_true_iff.mp sorted).2
    by_cases small : x*d≤h
    · simp only [walk,Fast.walk,if_pos small,ih d tail,ih (x*d) tail]
    · simp only [walk,Fast.walk,if_neg small]
      apply Eq.symm
      apply only_row
      intro y mem
      exact (Nat.lt_of_not_ge small).trans_le (Nat.mul_le_mul_right d (lower tail y mem))

def choices (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if orderedFrom 1 s.openPrimes then
    (walk (Fast.emit side s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)
  else Rows283.choices side s lo hi

theorem choices_eq_reference (side : Bool) (s : Node) (lo hi : Nat) :
    choices side s lo hi=ElevenCensusReplay.choices side s lo hi := by
  rw [←Rows283.choices_eq_reference]
  unfold choices
  split
  · rename_i sorted
    have no : ¬s.openPrimes.contains 0=true := by
      intro yes
      have := lower sorted 0 (List.contains_iff_mem.mp yes)
      omega
    simp only [Rows283.choices,Fast.choices,if_neg no,walk_eq _ _ _ _ sorted]
  · rfl
end OMA.ElevenSortedCatalogue

/-! The Mersenne contribution is constant between consecutive known Mersenne
primes below the dynamic threshold. The normalized tails have at most one
remaining factor of three. Both specializations equal the original bounds. -/
namespace OMA.ElevenFastBounds
open ElevenCensusReplay ElevenMemo ElevenParentRapid ElevenParentRapid.GuidedFull ElevenGuidedFullChunks

def tail (x : Nat) : Ratio :=
  if x>2305843009213693951 then mersenneTail x else
  if x≤127 then mersenneTail x else
  if x≤8191 then ⟨3213876088517980551083924184682325205044405987565585670602752,3213030163139858352141563117046548855032549601362634908500000⟩ else
  if x≤131071 then ⟨392318858461667547739736838950479151006397215279002157056,392311375230751935548420405011788626988101294427672150000⟩ else
  if x≤524287 then ⟨2993155353253689176481146537402947624255349848014848,2993143932484565007617459411091696246189832108245000⟩ else
  if x≤2147483647 then ⟨5708990770823839524233143877797980545530986496,5708990765506927531189960081123082146366357500⟩ else
  ⟨2658455991569831745807614120560689152,2658455991569831741195928102133301250⟩
private theorem tail_eq (x : Nat) : tail x=mersenneTail x := by
  by_cases large : x>2305843009213693951
  · simp only [tail,if_pos large]
  by_cases small : x≤127
  · simp only [tail,if_neg large,if_pos small]
  by_cases upto4 : x≤8191
  · have k0 : ¬x≤3 := by omega
    have k1 : ¬x≤7 := by omega
    have k2 : ¬x≤31 := by omega
    have k3 : ¬x≤127 := by omega
    have k4 : x≤8191 := by omega
    have k5 : x≤131071 := by omega
    have k6 : x≤524287 := by omega
    have k7 : x≤2147483647 := by omega
    have k8 : x≤2305843009213693951 := by omega
    simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl
  by_cases upto5 : x≤131071
  · have k0 : ¬x≤3 := by omega
    have k1 : ¬x≤7 := by omega
    have k2 : ¬x≤31 := by omega
    have k3 : ¬x≤127 := by omega
    have k4 : ¬x≤8191 := by omega
    have k5 : x≤131071 := by omega
    have k6 : x≤524287 := by omega
    have k7 : x≤2147483647 := by omega
    have k8 : x≤2305843009213693951 := by omega
    simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl
  by_cases upto6 : x≤524287
  · have k0 : ¬x≤3 := by omega
    have k1 : ¬x≤7 := by omega
    have k2 : ¬x≤31 := by omega
    have k3 : ¬x≤127 := by omega
    have k4 : ¬x≤8191 := by omega
    have k5 : ¬x≤131071 := by omega
    have k6 : x≤524287 := by omega
    have k7 : x≤2147483647 := by omega
    have k8 : x≤2305843009213693951 := by omega
    simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl
  by_cases upto7 : x≤2147483647
  · have k0 : ¬x≤3 := by omega
    have k1 : ¬x≤7 := by omega
    have k2 : ¬x≤31 := by omega
    have k3 : ¬x≤127 := by omega
    have k4 : ¬x≤8191 := by omega
    have k5 : ¬x≤131071 := by omega
    have k6 : ¬x≤524287 := by omega
    have k7 : x≤2147483647 := by omega
    have k8 : x≤2305843009213693951 := by omega
    simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl
  have k0 : ¬x≤3 := by omega
  have k1 : ¬x≤7 := by omega
  have k2 : ¬x≤31 := by omega
  have k3 : ¬x≤127 := by omega
  have k4 : ¬x≤8191 := by omega
  have k5 : ¬x≤131071 := by omega
  have k6 : ¬x≤524287 := by omega
  have k7 : ¬x≤2147483647 := by omega
  have k8 : x≤2305843009213693951 := by omega
  simp [tail,mersenneTail,mersennes,large,small,k0,k1,k2,k4,k5,k6,k7,k8,includePath] <;> rfl

def upperBound (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start := P.foldl (fun v x=>includePath v x.2) (tail first)
  if s.parts=[] then start else
  if s.parts=[1] then smoothCap ps s C start 1 else
  [1,2,3,4,5].foldl (smoothCap ps s C) start

private theorem upper_eq (s : Node) (ps : List Nat) (x C : Nat) (P : Prices) :
    upperBound s ps x C P=ElevenParentRapid.upper s ps x C P := by
  unfold upperBound ElevenParentRapid.upper
  rw [tail_eq]
  by_cases empty : s.parts=[]
  · simp [empty,smoothCap]
  by_cases one : s.parts=[1]
  · simp [one,smoothCap]
  · simp only [if_neg empty,if_neg one]
def quickLoss (t : Table) (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps := x::xs
  let prices := if codes.isEmpty then floors t s ps scan else s.openPrimes.zip (codes.map (decode scan ps))
  let v := upperBound s ps x scan prices
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    validMemo t s ps scan prices rich

private theorem quickLoss_eq (t : Table) : quickLoss t=ElevenMemo.loss t := by
  funext s c rich codes x xs
  simp only [quickLoss,ElevenMemo.loss,upper_eq]
def quickTest (t : Table) (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N := 2^s.twos
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps := pool side s (floor s) scan
    let n := kids.length
    let suff := ps.drop n
    (match suff with | [] => true | q::qs => hi < q || quickLoss t s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (node,p) => quickTest t pool side refs k (after s p) node)

theorem quickTest_eq (t : Table) (pool : Pool) (side : Bool) (refs : List Point) (k : Nat) (s : Node) (tree : Tree) :
    quickTest t pool side refs k s tree=ElevenMemo.test t pool side refs k s tree := by
  induction k generalizing s tree with
  | zero => cases tree <;> rfl
  | succ k ih =>
    cases tree with
    | ref i => rfl
    | step scale rich codes kids =>
      simp only [quickTest,ElevenMemo.test,quickLoss_eq,ih] <;> rfl

end OMA.ElevenFastBounds

/-! The frequently used multipliers from the minimum-283 forest.
Each stored multiplier is proved equal to the reference calculation. -/
namespace OMA.ElevenResidual283Memo
open ElevenMemo
private def l (p k : Nat) := Table.node p k .empty .empty
private abbrev n := Table.node
private def m64 := (n 98047 23 (n 62983 23 (n 18541 23 (n 13723 23 (l 9343 23) (l 16381 23)) (n 24571 1 (l 24481 23) (l 48991 23))) (n 71881 23 (n 63487 23 (l 63463 23) (l 70183 23)) (n 74167 23 (l 73483 4) (l 97927 23)))) (n 253951 1 (n 186247 23 (n 144103 23 (l 126943 23) (l 149503 23)) (n 194911 23 (l 190753 23) (l 195967 23))) (n 380287 23 (n 288751 23 (l 262111 1) (l 293983 4)) (n 434431 23 (l 391711 1) (l 507901 23)))))
set_option maxRecDepth 100000 in
private theorem ok64 : correct m64=true := by decide +kernel
private def m65 := (n 1048447 1 (n 758941 1 (n 587563 23 (n 576703 23 (l 574801 1) (l 579583 4)) (n 657583 23 (l 587863 4) (l 745231 16))) (n 783421 4 (n 761731 23 (l 761623 23) (l 770047 23)) (n 786271 23 (l 783487 23) (l 1015423 4)))) (n 1157341 23 (n 1149457 23 (n 1117471 16 (l 1048573 23) (l 1145107 1)) (n 1150531 16 (l 1149601 4) (l 1153531 23))) (n 1488481 23 (n 1175743 23 (l 1158217 23) (l 1280857 16)) (n 1491967 23 (l 1491403 4) .empty))))
set_option maxRecDepth 100000 in
private theorem ok65 : correct m65=true := by decide +kernel
private def m32 := (n 524221 23 m64 m65)
set_option maxRecDepth 100000 in
private theorem ok32 : correct m32=true := correct_node (by decide +kernel) ok64 ok65
private def m66 := (n 2096893 23 (n 1572607 23 (n 1554733 23 (n 1521133 23 (l 1518007 16) (l 1523107 23)) (n 1568767 16 (l 1566847 23) (l 1572511 16))) (n 1793983 4 (n 1756483 23 (l 1742947 23) (l 1780003 23)) (n 2029567 16 (l 2013457 23) (l 2031103 4)))) (n 3036511 1 (n 2290591 23 (n 2243623 23 (l 2228341 23) (l 2290213 23)) (n 2373247 1 (l 2306671 23) (l 2979967 23))) (n 3047167 16 (n 3043063 23 (l 3042943 23) (l 3044347 16)) (n 3109213 23 (l 3079627 23) (l 3120643 23)))))
set_option maxRecDepth 100000 in
private theorem ok66 : correct m66=true := by decide +kernel
private def m67 := (n 4620283 23 (n 3587707 16 (n 3399961 1 (n 3145327 23 (l 3135487 16) (l 3364303 4)) (n 3450283 23 (l 3445807 23) (l 3485641 23))) (n 4486681 4 (n 4469323 23 (l 4194271 4) (l 4469923 23)) (n 4600447 16 (l 4576063 23) (l 4605247 23)))) (n 5913373 4 (n 4702903 23 (n 4636663 23 (l 4632871 1) (l 4700491 23)) (n 5097787 23 (l 4746493 23) (l 5269723 4))) (n 6152191 4 (n 6086623 23 (l 6036817 23) (l 6087931 23)) (n 6267367 16 (l 6241033 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok67 : correct m67=true := by decide +kernel
private def m33 := (n 3121087 23 m66 m67)
set_option maxRecDepth 100000 in
private theorem ok33 : correct m33=true := correct_node (by decide +kernel) ok66 ok67
private def m16 := (n 1518001 1 m32 m33)
set_option maxRecDepth 100000 in
private theorem ok16 : correct m16=true := correct_node (by decide +kernel) ok32 ok33
private def m68 := (n 9195517 23 (n 7767217 1 (n 6896143 23 (n 6799921 1 (l 6728041 23) (l 6888571 23)) (n 6971791 16 (l 6939817 16) (l 7157503 4))) (n 8939023 23 (n 8126401 1 (l 8123383 23) (l 8126431 1)) (n 9162367 23 (l 8983423 23) (l 9193741 23)))) (n 12074143 4 (n 9401023 23 (n 9226687 16 (l 9224191 23) (l 9239071 23)) (n 10577407 1 (l 9492991 23) (l 11906353 23))) (n 12474367 23 (n 12144031 23 (l 12092671 23) (l 12177343 23)) (n 12534271 23 (l 12484543 23) (l 12535807 23)))))
set_option maxRecDepth 100000 in
private theorem ok68 : correct m68=true := by decide +kernel
private def m69 := (n 16252801 23 (n 14296903 4 (n 13899637 23 (n 13620223 23 (l 13599841 23) (l 13801327 16)) (n 14239747 23 (l 14203171 16) (l 14240047 23))) (n 16123903 23 (n 14351863 23 (l 14349463 23) (l 16121887 1)) (n 16248823 23 (l 16248703 23) (l 16249951 23)))) (n 18801403 23 (n 18390487 23 (n 16777183 23 (l 16252861 23) (l 18310351 4)) (n 18445183 23 (l 18420991 16) (l 18480127 23))) (n 21154813 23 (n 20429203 23 (l 20244121 23) (l 20887927 23)) (n 24102313 23 (l 23847391 1) .empty))))
set_option maxRecDepth 100000 in
private theorem ok69 : correct m69=true := by decide +kernel
private def m34 := (n 12580093 23 m68 m69)
set_option maxRecDepth 100000 in
private theorem ok34 : correct m34=true := correct_node (by decide +kernel) ok68 ok69
private def m70 := (n 27554287 16 (n 24369727 23 (n 24285973 23 (n 24181561 1 (l 24161491 23) (l 24185311 23)) (n 24338143 23 (l 24292087 23) (l 24351727 16))) (n 25083391 16 (n 24948607 16 (l 24412447 23) (l 24952831 23)) (n 25161727 23 (l 25100287 1) (l 27204223 4)))) (n 28703743 23 (n 27815503 4 (n 27747583 23 (l 27612763 4) (l 27803647 23)) (n 28480063 23 (l 28478971 1) (l 28601983 4))) (n 32505727 23 (n 32243773 23 (l 31068871 1) (l 32251903 23)) (n 33292033 23 (l 32505793 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok70 : correct m70=true := by decide +kernel
private def m71 := (n 37650043 23 (n 36829951 16 (n 35925151 1 (n 35893447 23 (l 33554167 16) (l 35920057 23)) (n 36803071 23 (l 36792991 23) (l 36816991 1))) (n 37067647 1 (n 36962047 23 (l 36896767 23) (l 37062967 23)) (n 37607407 23 (l 37329871 16) (l 37619731 23)))) (n 48370687 23 (n 47306983 23 (n 40946137 23 (l 38273023 23) (l 41569711 16)) (n 48363121 23 (l 47694781 23) (l 48363631 23))) (n 48599071 1 (n 48576223 23 (l 48576127 16) (l 48584167 23)) (n 48687103 4 (l 48676351 4) .empty))))
set_option maxRecDepth 100000 in
private theorem ok71 : correct m71=true := by decide +kernel
private def m35 := (n 33548287 23 m70 m71)
set_option maxRecDepth 100000 in
private theorem ok35 : correct m35=true := correct_node (by decide +kernel) ok70 ok71
private def m17 := (n 24157183 23 m34 m35)
set_option maxRecDepth 100000 in
private theorem ok17 : correct m17=true := correct_node (by decide +kernel) ok34 ok35
private def m8 := (n 6290047 1 m16 m17)
set_option maxRecDepth 100000 in
private theorem ok8 : correct m8=true := correct_node (by decide +kernel) ok16 ok17
private def m72 := (n 56960191 23 (n 50145301 4 (n 49211527 23 (n 48748801 4 (l 48709567 23) (l 49209343 23)) (n 49930303 23 (l 49217527 1) (l 50138623 23))) (n 54399391 23 (n 50200573 23 (l 50200543 23) (l 50320351 16)) (n 55204243 4 (l 55183363 4) (l 56958991 1)))) (n 67108351 4 (n 64946143 23 (n 57260023 23 (l 57189367 16) (l 64502791 23)) (n 65011447 16 (l 65003713 23) (l 66572383 23))) (n 73286911 1 (n 71841247 23 (l 71509183 23) (l 71850301 23)) (n 73556113 23 (l 73500487 23) (l 73566781 1)))))
set_option maxRecDepth 100000 in
private theorem ok72 : correct m72=true := by decide +kernel
private def m73 := (n 97200127 23 (n 74135293 23 (n 73813951 16 (n 73641103 23 (l 73634047 23) (l 73809781 23)) (n 74069887 16 (l 73814287 1) (l 74125927 16))) (n 96741247 1 (n 94644463 4 (l 83551711 23) (l 96592207 23)) (n 97152511 16 (l 97152031 23) (l 97165567 1)))) (n 98554111 1 (n 97487743 23 (n 97385983 23 (l 97353727 23) (l 97419103 23)) (n 97649791 23 (l 97492987 23) (l 98435053 23))) (n 100278271 23 (n 99615751 4 (l 99551743 23) (l 99793051 23)) (n 100335583 23 (l 100323367 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok73 : correct m73=true := by decide +kernel
private def m36 := (n 73573663 23 m72 m73)
set_option maxRecDepth 100000 in
private theorem ok36 : correct m36=true := correct_node (by decide +kernel) ok72 ok73
private def m74 := (n 129860113 23 (n 113915881 23 (n 110121691 16 (n 107614711 23 (l 100646911 23) (l 108795943 23)) (n 111399751 23 (l 111196957 23) (l 112426861 1))) (n 126924367 1 (n 114375223 23 (l 113917981 4) (l 114806623 23)) (n 128958847 16 (l 128861311 23) (l 129006853 23)))) (n 146597887 23 (n 143680231 1 (n 143066401 1 (l 142972723 4) (l 143573791 16)) (n 146498563 23 (l 146482807 1) (l 146573071 1))) (n 147214303 23 (n 147099871 23 (l 146993047 1) (l 147133561 23)) (n 147283711 23 (l 147267961 16) .empty))))
set_option maxRecDepth 100000 in
private theorem ok74 : correct m74=true := by decide +kernel
private def m75 := (n 171658477 23 (n 150469741 1 (n 148158463 23 (n 147628573 23 (l 147604003 23) (l 147848191 23)) (n 149082943 23 (l 148305631 23) (l 150417307 23))) (n 151895047 23 (n 150500347 23 (l 150478927 23) (l 151887871 1)) (n 163932277 23 (l 153064063 4) (l 169238527 1)))) (n 194991487 23 (n 194336767 23 (n 193312387 23 (l 171661843 23) (l 193482493 23)) (n 194975743 4 (l 194946313 23) (l 194984443 23))) (n 197108221 23 (n 196870111 23 (l 195591937 1) (l 197096191 23)) (n 199102471 1 (l 199005823 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok75 : correct m75=true := by decide +kernel
private def m37 := (n 147587071 1 m74 m75)
set_option maxRecDepth 100000 in
private theorem ok37 : correct m37=true := correct_node (by decide +kernel) ok74 ok75
private def m18 := (n 100382767 23 m36 m37)
set_option maxRecDepth 100000 in
private theorem ok18 : correct m18=true := correct_node (by decide +kernel) ok36 ok37
private def m76 := (n 224853721 1 (n 217633783 23 (n 200777791 4 (n 200555743 4 (l 200548351 23) (l 200581207 23)) (n 201281407 16 (l 200800771 16) (l 201326143 23))) (n 222800671 1 (n 221629021 23 (l 220818427 23) (l 222524023 23)) (n 223085311 23 (l 223073467 23) (l 223097311 1)))) (n 253848733 23 (n 228815863 23 (n 227807011 1 (l 226972621 23) (l 227840383 23)) (n 229637851 1 (l 229600621 1) (l 252907477 23))) (n 260046847 23 (n 259979263 23 (l 257917441 23) (l 260045791 16)) (n 293964613 23 (l 292044373 23) (l 293964721 23)))))
set_option maxRecDepth 100000 in
private theorem ok76 : correct m76=true := by decide +kernel
private def m77 := (n 338477053 23 (n 300859567 23 (n 295253983 23 (n 295122943 23 (l 294428671 16) (l 295174141 4)) (n 298455067 23 (l 296503807 16) (l 298638721 23))) (n 303792127 23 (n 300990463 23 (l 300939481 23) (l 303775741 4)) (n 336759091 23 (l 306151423 23) (l 338474791 16)))) (n 401096887 23 (n 389955583 23 (n 381558271 23 (l 381434401 23) (l 385573777 23)) (n 398011903 23 (l 391183873 23) (l 398204941 23))) (n 421801123 23 (n 401554051 23 (l 401162407 1) (l 402651967 23)) (n 441633943 23 (l 429596263 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok77 : correct m77=true := by decide +kernel
private def m38 := (n 294294943 23 m76 m77)
set_option maxRecDepth 100000 in
private theorem ok38 : correct m38=true := correct_node (by decide +kernel) ok76 ok77
private def m78 := (n 505773637 16 (n 455678701 23 (n 445601341 23 (n 444787831 23 (l 443453641 23) (l 445577311 23)) (n 454501471 16 (l 446146681 23) (l 455614021 23))) (n 459201241 23 (n 457781101 23 (l 455682043 23) (l 459182263 23)) (n 459275701 4 (l 459259903 23) (l 493254283 23)))) (n 572265607 23 (n 532610821 16 (n 519962623 4 (l 515445247 23) (l 520029463 23)) (n 567693823 23 (l 536866807 23) (l 571946191 23))) (n 586292281 23 (n 582153223 23 (l 577602043 23) (l 585996283 23)) (n 588513151 23 (l 586744063 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok78 : correct m78=true := by decide +kernel
private def m79 := (n 652342891 23 (n 597277951 23 (n 593007031 16 (n 590348287 23 (l 589471711 4) (l 591264511 4)) (n 593492863 23 (l 593421001 23) (l 596523547 23))) (n 607551487 23 (n 602013487 16 (l 601662847 23) (l 607551103 23)) (n 612228103 23 (l 607576063 4) (l 612366631 23)))) (n 762673543 23 (n 671665261 16 (n 655138207 1 (l 652828927 23) (l 655729111 23)) (n 756721117 23 (l 676830157 23) (l 757155703 23))) (n 773931007 16 (n 763117567 1 (l 762871807 23) (l 773808967 23)) (n 777219103 23 (l 776371201 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok79 : correct m79=true := by decide +kernel
private def m39 := (n 589279231 23 m78 m79)
set_option maxRecDepth 100000 in
private theorem ok39 : correct m39=true := correct_node (by decide +kernel) ok78 ok79
private def m19 := (n 441642463 23 m38 m39)
set_option maxRecDepth 100000 in
private theorem ok19 : correct m19=true := correct_node (by decide +kernel) ok38 ok39
private def m9 := (n 199753471 23 m18 m19)
set_option maxRecDepth 100000 in
private theorem ok9 : correct m9=true := correct_node (by decide +kernel) ok18 ok19
private def m4 := (n 48689023 23 m8 m9)
set_option maxRecDepth 100000 in
private theorem ok4 : correct m4=true := correct_node (by decide +kernel) ok8 ok9
private def m80 := (n 890239291 23 (n 805203967 23 (n 798355423 4 (n 796413697 23 (l 779353087 23) (l 796926007 23)) (n 802224127 23 (l 802193407 23) (l 802668511 16))) (n 879967201 23 (n 870257767 23 (l 805300003 23) (l 871534723 23)) (n 886799743 4 (l 886727641 23) (l 887343103 4)))) (n 986508001 23 (n 911228047 23 (n 891202687 23 (l 890239423 23) (l 899414881 23)) (n 911363071 4 (l 911343847 23) (l 916159927 23))) (n 1039917313 23 (n 1032053053 23 (l 1030889983 23) (l 1039603783 23)) (n 1139760991 23 (l 1073733343 23) (l 1149595807 16)))))
set_option maxRecDepth 100000 in
private theorem ok80 : correct m80=true := by decide +kernel
private def m81 := (n 1186985983 23 (n 1177068511 4 (n 1173362143 23 (n 1168934383 23 (l 1149878143 23) (l 1171472383 23)) (n 1173551647 23 (l 1173484063 23) (l 1176702847 23))) (n 1178558431 23 (n 1177714687 23 (l 1177499041 1) (l 1178143711 1)) (n 1185140863 23 (l 1182728191 23) (l 1186155391 23)))) (n 1330384063 23 (n 1203437551 23 (n 1194555871 23 (l 1192322623 23) (l 1203330943 4)) (n 1224734431 23 (l 1224512503 23) (l 1310275831 16))) (n 1525719583 23 (n 1513823743 23 (l 1347281983 23) (l 1514311423 4)) (n 1525743367 1 (l 1525743103 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok81 : correct m81=true := by decide +kernel
private def m40 := (n 1149604831 4 m80 m81)
set_option maxRecDepth 100000 in
private theorem ok40 : correct m40=true := correct_node (by decide +kernel) ok80 ok81
private def m82 := (n 1604452351 23 (n 1562466013 23 (n 1554797863 23 (n 1552534657 23 (l 1547481787 23) (l 1554440191 23)) (n 1558389121 1 (l 1555170271 23) (l 1558705663 23))) (n 1577046271 1 (n 1574961151 23 (l 1574767393 4) (l 1576865791 16)) (n 1597737187 23 (l 1595929627 23) (l 1604445943 23)))) (n 1760221927 1 (n 1610407423 23 (n 1610251231 16 (l 1606222327 23) (l 1610283007 23)) (n 1686236821 23 (l 1610409967 23) (l 1721835391 16))) (n 1766547403 4 (n 1764250651 23 (l 1760821471 1) (l 1765673551 1)) (n 1780478911 16 (l 1778994751 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok82 : correct m82=true := by decide +kernel
private def m83 := (n 2080366303 23 (n 2023094551 23 (n 1830059743 23 (n 1820165887 23 (l 1798818403 23) (l 1822381927 1)) (n 1836806143 23 (l 1831115647 23) (l 1837092847 23))) (n 2064105853 23 (n 2024210137 23 (l 2023590367 23) (l 2063339281 16)) (n 2077761823 23 (l 2064113473 23) (l 2079833983 23)))) (n 2335966117 23 (n 2298883687 23 (n 2147205121 23 (l 2130434143 23) (l 2147477503 23)) (n 2299753087 23 (l 2298917671 23) (l 2299785343 23))) (n 2354382847 23 (n 2346724033 23 (l 2344023067 23) (l 2354052607 23)) (n 2356287421 23 (l 2354998081 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok83 : correct m83=true := by decide +kernel
private def m41 := (n 1782405367 23 m82 m83)
set_option maxRecDepth 100000 in
private theorem ok41 : correct m41=true := correct_node (by decide +kernel) ok82 ok83
private def m20 := (n 1526235133 23 m40 m41)
set_option maxRecDepth 100000 in
private theorem ok20 : correct m20=true := correct_node (by decide +kernel) ok40 ok41
private def m84 := (n 2372918143 23 (n 2365579261 23 (n 2362046431 1 (n 2361102643 4 (l 2360983423 23) (l 2361393127 23)) (n 2362441723 23 (l 2362179583 23) (l 2365057483 23))) (n 2370535423 23 (n 2370220561 23 (l 2369982751 23) (l 2370236383 23)) (n 2372328157 23 (l 2372029663 4) (l 2372890111 23)))) (n 2687817763 23 (n 2430205927 23 (n 2407515871 23 (l 2406662143 4) (l 2407890943 23)) (n 2449165183 23 (l 2430205951 1) (l 2622916447 23))) (n 2707816063 23 (n 2698150243 23 (l 2698098541 23) (l 2707320631 23)) (n 3028618783 23 (l 2746244047 23) (l 3050931271 23)))))
set_option maxRecDepth 100000 in
private theorem ok84 : correct m84=true := by decide +kernel
private def m85 := (n 3184091167 23 (n 3110340511 23 (n 3092119423 23 (n 3081231073 4 (l 3051486733 23) (l 3085649143 23)) (n 3108880351 23 (l 3095719903 4) (l 3108905983 23))) (n 3153719551 23 (n 3120054271 4 (l 3115974583 23) (l 3153539071 4)) (n 3154092541 4 (l 3153731551 4) (l 3154110403 23)))) (n 3210739711 4 (n 3195474367 16 (n 3191865343 23 (l 3191472667 1) (l 3193438207 1)) (n 3209166847 1 (l 3208880221 1) (l 3210331393 4))) (n 3445770907 16 (n 3220676611 1 (l 3212444671 23) (l 3436798411 4)) (n 3481559551 16 (l 3449677267 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok85 : correct m85=true := by decide +kernel
private def m42 := (n 3051469207 23 m84 m85)
set_option maxRecDepth 100000 in
private theorem ok42 : correct m42=true := correct_node (by decide +kernel) ok84 ok85
private def m86 := (n 3660007423 23 (n 3564410557 16 (n 3531347101 23 (n 3523894111 23 (l 3521642941 23) (l 3528507391 1)) (n 3564025183 4 (l 3532353361 4) (l 3564169351 23))) (n 3644763853 23 (n 3597659551 23 (l 3597211363 23) (l 3644763601 23)) (n 3645500863 4 (l 3645430783 23) (l 3645505531 23)))) (n 4126683103 23 (n 3971816557 23 (n 3673462783 23 (l 3664641901 4) (l 3674205607 23)) (n 4046023831 1 (l 3976677511 23) (l 4126679071 4))) (n 4159668223 23 (n 4127202943 23 (l 4127170561 23) (l 4128178687 23)) (n 4160716831 23 (l 4159700983 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok86 : correct m86=true := by decide +kernel
private def m87 := (n 4708104703 23 (n 4594934023 23 (n 4539591631 1 (n 4261412863 23 (l 4260888607 23) (l 4294148101 16)) (n 4577165311 4 (l 4559043967 23) (l 4594361311 16))) (n 4690362367 23 (n 4598417191 23 (l 4597839871 1) (l 4687016533 23)) (n 4706811391 23 (l 4703184223 23) (l 4707195391 23)))) (n 4713066751 23 (n 4710858751 23 (n 4709996167 23 (l 4708179967 23) (l 4710218167 16)) (n 4712574847 23 (l 4712574751 4) (l 4712886271 23))) (n 4723826047 23 (n 4722785791 16 (l 4715773687 23) (l 4723135903 23)) (n 4730046511 23 (l 4723916167 16) .empty))))
set_option maxRecDepth 100000 in
private theorem ok87 : correct m87=true := by decide +kernel
private def m43 := (n 4160741383 23 m86 m87)
set_option maxRecDepth 100000 in
private theorem ok43 : correct m43=true := correct_node (by decide +kernel) ok86 ok87
private def m21 := (n 3520443853 23 m42 m43)
set_option maxRecDepth 100000 in
private theorem ok21 : correct m21=true := correct_node (by decide +kernel) ok42 ok43
private def m10 := (n 2356530367 23 m20 m21)
set_option maxRecDepth 100000 in
private theorem ok10 : correct m10=true := correct_node (by decide +kernel) ok20 ok21
private def m88 := (n 4898342047 23 (n 4778378047 23 (n 4740492103 23 (n 4730404351 23 (l 4730212351 16) (l 4731168703 23)) (n 4747365751 23 (l 4743478471 16) (l 4778223487 23))) (n 4860062161 1 (n 4816103443 4 (l 4815847423 23) (l 4816108027 23)) (n 4860608503 23 (l 4860411901 23) (l 4898049901 1)))) (n 5372673463 23 (n 5241103327 23 (n 4898937727 23 (l 4898908381 16) (l 5240443261 23)) (n 5323768831 23 (l 5245030873 4) (l 5324030323 23))) (n 5493066883 23 (n 5386927981 23 (l 5375841763 23) (l 5396300863 23)) (n 6099651967 23 (l 5493075967 23) (l 6100661383 23)))))
set_option maxRecDepth 100000 in
private theorem ok88 : correct m88=true := by decide +kernel
private def m89 := (n 6386843383 23 (n 6238155103 4 (n 6217743871 23 (n 6111064807 23 (l 6104931967 23) (l 6169235311 1)) (n 6230572927 16 (l 6230572903 23) (l 6233556487 23))) (n 6298784017 1 (n 6241124347 1 (l 6240108481 4) (l 6249586687 23)) (n 6382945333 4 (l 6299826583 23) (l 6382951423 23)))) (n 6420172567 23 (n 6417760441 16 (n 6391074847 23 (l 6386876413 23) (l 6417498301 16)) (n 6418333183 23 (l 6417809407 23) (l 6418333693 23))) (n 6441353221 4 (n 6425624671 4 (l 6420658807 23) (l 6441005023 23)) (n 6441664507 16 (l 6441639871 1) .empty))))
set_option maxRecDepth 100000 in
private theorem ok89 : correct m89=true := by decide +kernel
private def m44 := (n 6103820713 23 m88 m89)
set_option maxRecDepth 100000 in
private theorem ok44 : correct m44=true := correct_node (by decide +kernel) ok88 ok89
private def m90 := (n 7267030993 23 (n 7064850487 23 (n 6909776767 16 (n 6887469073 23 (l 6787932793 23) (l 6892409791 16)) (n 7057014781 23 (l 6963120127 23) (l 7062119863 23))) (n 7117713523 23 (n 7094397943 23 (l 7092532903 23) (l 7098744823 23)) (n 7129584127 23 (l 7121915887 23) (l 7195328323 23)))) (n 7290904063 23 (n 7289822047 23 (n 7288986247 23 (l 7284251263 23) (l 7289527711 23)) (n 7290193411 23 (l 7289824351 16) (l 7290750721 23))) (n 7320128383 23 (n 7290912703 23 (l 7290904567 1) (l 7320014263 23)) (n 7347219871 1 (l 7320285823 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok90 : correct m90=true := by decide +kernel
private def m91 := (n 9155361427 23 (n 8312046097 23 (n 8122579963 23 (n 8092378207 23 (l 7954157611 23) (l 8121631351 1)) (n 8254341631 4 (l 8253357127 23) (l 8254406143 4))) (n 8522758417 23 (n 8320475263 23 (l 8319974911 16) (l 8321465311 1)) (n 8588877823 23 (l 8522760703 23) (l 9154422643 4)))) (n 9416548087 1 (n 9345229213 23 (n 9196838647 16 (l 9188722687 23) (l 9199121023 23)) (n 9375892543 23 (l 9374883967 16) (l 9375940543 23))) (n 9426061123 4 (n 9421717471 1 (l 9421645621 23) (l 9425149567 23)) (n 9426915373 23 (l 9426741307 16) .empty))))
set_option maxRecDepth 100000 in
private theorem ok91 : correct m91=true := by decide +kernel
private def m45 := (n 7953359551 4 m90 m91)
set_option maxRecDepth 100000 in
private theorem ok45 : correct m45=true := correct_node (by decide +kernel) ok90 ok91
private def m22 := (n 6442431487 1 m44 m45)
set_option maxRecDepth 100000 in
private theorem ok22 : correct m22=true := correct_node (by decide +kernel) ok44 ok45
private def m92 := (n 9638412271 16 (n 9460225987 23 (n 9446079583 23 (n 9444383551 23 (l 9431355391 23) (l 9445545583 23)) (n 9448194031 23 (l 9446259793 23) (l 9449765323 23))) (n 9491670823 23 (n 9480882247 23 (l 9479931007 23) (l 9488112511 23)) (n 9626320831 23 (l 9553650367 23) (l 9626647543 23)))) (n 10791239743 4 (n 10445262847 23 (n 9796099801 4 (l 9720307711 23) (l 9796632583 23)) (n 10694619007 23 (l 10482211303 23) (l 10776461887 23))) (n 12110587903 23 (n 10900322623 23 (l 10831193311 23) (l 12110585887 23)) (n 12200841727 23 (l 12114491383 23) (l 12338369023 23)))))
set_option maxRecDepth 100000 in
private theorem ok92 : correct m92=true := by decide +kernel
private def m93 := (n 12599593087 23 (n 12482052031 23 (n 12446507263 23 (n 12434182897 1 (l 12372230263 23) (l 12435275767 23)) (n 12464390143 23 (l 12461146111 23) (l 12469645183 23))) (n 12517884031 23 (n 12501251857 16 (l 12499172863 23) (l 12516372223 23)) (n 12598133143 23 (l 12597568033 23) (l 12598139143 23)))) (n 12842598721 23 (n 12750937921 23 (n 12614156287 16 (l 12599687167 23) (l 12614909953 23)) (n 12835084033 23 (l 12767360923 23) (l 12838666591 23))) (n 12882796543 23 (n 12851249407 23 (l 12842857801 23) (l 12879921631 23)) (n 12884862973 23 (l 12882804607 16) .empty))))
set_option maxRecDepth 100000 in
private theorem ok93 : correct m93=true := by decide +kernel
private def m46 := (n 12363403231 4 m92 m93)
set_option maxRecDepth 100000 in
private theorem ok46 : correct m46=true := correct_node (by decide +kernel) ok92 ok93
private def m94 := (n 14694350863 23 (n 14259243007 1 (n 14132286463 23 (n 13926862423 23 (l 13747071391 23) (l 14120911561 16)) (n 14188795903 23 (l 14132379223 23) (l 14236041151 23))) (n 14534554477 1 (n 14390638111 1 (l 14371517737 23) (l 14525653447 23)) (n 14581232767 23 (l 14579053087 23) (l 14582021851 4)))) (n 16243262701 23 (n 14696822431 16 (n 14694522943 23 (l 14694439741 23) (l 14696742847 23)) (n 16184095327 23 (l 14696822527 1) (l 16237329847 23))) (n 16636749061 23 (n 16496328703 23 (l 16494239743 23) (l 16624123903 23)) (n 16642867327 23 (l 16636772863 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok94 : correct m94=true := by decide +kernel
private def m95 := (n 19110633727 16 (n 18656705791 16 (n 18249975517 23 (n 17043546271 23 (l 17042530303 23) (l 18236175871 23)) (n 18377449471 23 (l 18254577097 23) (l 18398278837 23))) (n 18921268867 23 (n 18843434941 1 (l 18827173471 23) (l 18852315007 16)) (n 18921619267 23 (l 18921594883 23) (l 18976224991 23)))) (n 21295075327 23 (n 19264339903 23 (n 19260909631 16 (l 19260518911 16) (l 19264339711 23)) (n 19592200063 23 (l 19264431583 23) (l 20727318463 23))) (n 21493288351 23 (n 21492124831 23 (l 21389238271 23) (l 21493288237 1)) (n 21582404743 23 (l 21552911761 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok95 : correct m95=true := by decide +kernel
private def m47 := (n 16642930621 23 m94 m95)
set_option maxRecDepth 100000 in
private theorem ok47 : correct m47=true := correct_node (by decide +kernel) ok94 ok95
private def m23 := (n 12884877307 23 m46 m47)
set_option maxRecDepth 100000 in
private theorem ok23 : correct m23=true := correct_node (by decide +kernel) ok46 ok47
private def m11 := (n 9426915583 23 m22 m23)
set_option maxRecDepth 100000 in
private theorem ok11 : correct m11=true := correct_node (by decide +kernel) ok22 ok23
private def m5 := (n 4730116087 23 m10 m11)
set_option maxRecDepth 100000 in
private theorem ok5 : correct m5=true := correct_node (by decide +kernel) ok10 ok11
private def m2 := (n 779255263 23 m4 m5)
set_option maxRecDepth 100000 in
private theorem ok2 : correct m2=true := correct_node (by decide +kernel) ok4 ok5
private def m96 := (n 25228312567 23 (n 24935272447 23 (n 24843846751 23 (n 21662494207 16 (l 21662366311 23) (l 21662531017 23)) (n 24922291711 23 (l 24870975487 23) (l 24933750271 4))) (n 24939319291 23 (n 24939256267 23 (l 24936169471 23) (l 24939298303 23)) (n 25032744193 23 (l 24954143743 23) (l 25035728947 23)))) (n 25674394111 1 (n 25470664831 23 (n 25229852671 1 (l 25229852407 23) (l 25232740327 23)) (n 25551699967 23 (l 25485238081 23) (l 25562751007 16))) (n 25685392351 23 (n 25682160001 1 (l 25677455623 23) (l 25682651143 23)) (n 25697988607 23 (l 25685917687 23) (l 25699532863 23)))))
set_option maxRecDepth 100000 in
private theorem ok96 : correct m96=true := by decide +kernel
private def m97 := (n 28487656447 23 (n 28252418731 23 (n 27639107071 1 (n 25769730043 23 (l 25764036607 1) (l 25769752831 16)) (n 27894216703 23 (l 27890654083 23) (l 28228010431 4))) (n 28394970271 16 (n 28275183043 23 (l 28258826887 23) (l 28381067047 16)) (n 28463916031 1 (l 28461582661 23) (l 28483518463 23)))) (n 28739531767 23 (n 28554916927 23 (n 28516947967 23 (l 28487663551 23) (l 28518101503 4)) (n 28738064671 23 (l 28556422801 23) (l 28738256311 23))) (n 29069108953 4 (n 28781276221 23 (l 28777800703 23) (l 29052477073 23)) (n 29157498961 23 (l 29069109247 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok97 : correct m97=true := by decide +kernel
private def m48 := (n 25764019711 23 m96 m97)
set_option maxRecDepth 100000 in
private theorem ok48 : correct m48=true := correct_node (by decide +kernel) ok96 ok97
private def m98 := (n 31813438207 16 (n 29280955903 23 (n 29163251203 23 (n 29162459071 23 (l 29159296951 23) (l 29163002887 16)) (n 29280057343 23 (l 29276925823 23) (l 29280955831 23))) (n 29317134631 16 (n 29294864383 23 (l 29288430463 23) (l 29313980161 23)) (n 29388898303 23 (l 29387097247 23) (l 29393485567 23)))) (n 36787065823 23 (n 33277345663 23 (n 33252180487 23 (l 32387362207 23) (l 33273350167 23)) (n 33285860863 4 (l 33279377503 23) (l 33285865471 23))) (n 37632231313 23 (n 36796479001 23 (l 36787335271 23) (l 37496126263 23)) (n 37658699263 23 (l 37654882567 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok98 : correct m98=true := by decide +kernel
private def m99 := (n 38880645631 23 (n 37792913953 23 (n 37725421567 23 (n 37686798133 23 (l 37682053921 23) (l 37686869881 23)) (n 37782290047 23 (l 37781993167 23) (l 37791982621 23))) (n 38498214301 1 (n 37948425727 23 (l 37928547511 23) (l 37966690303 23)) (n 38878532353 23 (l 38553993343 23) (l 38879973073 23)))) (n 41923520383 4 (n 41642713141 23 (n 39182374423 23 (l 38883294847 16) (l 39186755071 23)) (n 41785506943 23 (l 41781051391 23) (l 41839007527 23))) (n 42986576473 23 (n 41928845311 23 (l 41928826591 1) (l 42768404683 23)) (n 43317130111 16 (l 43005084223 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok99 : correct m99=true := by decide +kernel
private def m49 := (n 37676023807 23 m98 m99)
set_option maxRecDepth 100000 in
private theorem ok49 : correct m49=true := correct_node (by decide +kernel) ok98 ok99
private def m24 := (n 29157724927 23 m48 m49)
set_option maxRecDepth 100000 in
private theorem ok24 : correct m24=true := correct_node (by decide +kernel) ok48 ok49
private def m100 := (n 49914314623 23 (n 49361538943 23 (n 48823786783 23 (n 48434296831 23 (l 43325063167 23) (l 48805285063 23)) (n 48839456767 1 (l 48833496967 16) (l 48869556223 23))) (n 49750212607 23 (n 49687859293 23 (l 49687852063 23) (l 49742495743 23)) (n 49905240823 23 (l 49843011583 23) (l 49908255751 4)))) (n 50969452543 23 (n 50459704831 23 (n 50398358833 23 (l 50062416511 23) (l 50456625151 23)) (n 50459705341 23 (l 50459705311 1) (l 50465480671 4))) (n 51333041413 23 (n 51094359361 23 (l 51063562687 23) (l 51095011327 23)) (n 51342474751 16 (l 51342344191 16) (l 51364515967 23)))))
set_option maxRecDepth 100000 in
private theorem ok100 : correct m100=true := by decide +kernel
private def m101 := (n 56517653791 23 (n 51530825767 23 (n 51398394433 23 (n 51371835391 1 (l 51371181313 23) (l 51395453023 23)) (n 51528039391 4 (l 51399114751 23) (l 51528073213 23))) (n 55704977407 23 (n 51539509183 23 (l 51533242351 1) (l 55278212641 23)) (n 55788277891 1 (l 55714248703 23) (l 56345503231 16)))) (n 57109839307 23 (n 56975314831 16 (n 56762138623 23 (l 56518732021 23) (l 56783025721 23)) (n 56975424511 1 (l 56975325151 23) (l 57030568927 16))) (n 58104768727 16 (n 57486070951 23 (l 57112911487 23) (l 57486072703 23)) (n 58137434623 4 (l 58135083007 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok101 : correct m101=true := by decide +kernel
private def m50 := (n 51365515423 23 m100 m101)
set_option maxRecDepth 100000 in
private theorem ok50 : correct m50=true := correct_node (by decide +kernel) ok100 ok101
private def m102 := (n 73007752177 23 (n 58785265663 23 (n 58562361343 23 (n 58327301503 23 (l 58309980661 23) (l 58562277247 23)) (n 58595308801 1 (l 58562510263 23) (l 58777796023 23))) (n 66496305367 23 (n 66034733047 23 (l 63548642197 1) (l 66035249143 23)) (n 66571722487 23 (l 66496385407 23) (l 68718952447 23)))) (n 75373593727 23 (n 74763359743 23 (n 73518944383 23 (l 73201205887 23) (l 73591971841 23)) (n 75005962783 23 (l 74819839183 23) (l 75260440063 23))) (n 75582658687 16 (n 75401251363 23 (l 75401197567 16) (l 75581198743 23)) (n 75847873663 23 (l 75694604287 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok102 : correct m102=true := by decide +kernel
private def m103 := (n 85973172223 23 (n 77053558783 23 (n 76317999103 23 (n 75925552903 23 (l 75905276191 23) (l 75933371263 23)) (n 77013661183 23 (l 76438628173 23) (l 77040507391 1))) (n 83027730427 16 (n 77766541183 23 (l 77056177663 23) (l 78368798407 16)) (n 83921147137 23 (l 83285469151 23) (l 85171072681 23)))) (n 97647575551 23 (n 86649961063 23 (n 86639424973 23 (l 86190847711 23) (l 86649957997 1)) (n 97610582143 23 (l 96870877183 4) (l 97622928583 23))) (n 99359174143 23 (n 97678911487 1 (l 97661032087 1) (l 99036726247 23)) (n 99689166847 23 (l 99505816063 4) .empty))))
set_option maxRecDepth 100000 in
private theorem ok103 : correct m103=true := by decide +kernel
private def m51 := (n 75903271111 16 m102 m103)
set_option maxRecDepth 100000 in
private theorem ok51 : correct m51=true := correct_node (by decide +kernel) ok102 ok103
private def m25 := (n 58138199953 23 m50 m51)
set_option maxRecDepth 100000 in
private theorem ok25 : correct m25=true := correct_node (by decide +kernel) ok50 ok51
private def m12 := (n 43319609191 23 m24 m25)
set_option maxRecDepth 100000 in
private theorem ok12 : correct m12=true := correct_node (by decide +kernel) ok24 ok25
private def m104 := (n 102693339103 23 (n 101882659327 23 (n 100797496831 23 (n 100784824831 16 (l 99812385823 23) (l 100785192961 23)) (n 100919410621 23 (l 100913249791 4) (l 100931600383 4))) (n 102127076671 16 (n 101928540871 23 (l 101922319903 23) (l 102006530047 23)) (n 102680656423 23 (l 102238538473 23) (l 102680748031 23)))) (n 103057457311 4 (n 102743670781 23 (n 102741573631 23 (l 102731128831 23) (l 102743670751 23)) (n 103043468053 23 (l 102809534977 23) (l 103056078847 23))) (n 110001948877 23 (n 103066238971 23 (l 103058112511 4) (l 103078920187 1)) (n 110539564543 23 (l 110253926983 23) (l 110544733951 1)))))
set_option maxRecDepth 100000 in
private theorem ok104 : correct m104=true := by decide +kernel
private def m105 := (n 113654104063 23 (n 111556444543 23 (n 111409952767 23 (n 111351214591 23 (l 110705180671 16) (l 111409905631 23)) (n 111415015423 23 (l 111414897127 23) (l 111415164781 23))) (n 113513648881 23 (n 113035307551 1 (l 113035235701 23) (l 113060390083 23)) (n 113579337727 1 (l 113514550537 23) (l 113579881087 16)))) (n 116270153767 23 (n 115112935423 23 (n 113950650367 16 (l 113883742207 23) (l 115111038127 23)) (n 115125253183 23 (l 115125106687 23) (l 116270117023 23))) (n 117124553911 1 (n 116276399761 23 (l 116274275911 23) (l 116653747711 23)) (n 117124722541 16 (l 117124573183 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok105 : correct m105=true := by decide +kernel
private def m52 := (n 110557942303 23 m104 m105)
set_option maxRecDepth 100000 in
private theorem ok52 : correct m52=true := correct_node (by decide +kernel) ok104 ok105
private def m106 := (n 145889375263 23 (n 132975995743 23 (n 127267153471 23 (n 117561997327 23 (l 117556071427 16) (l 117570199051 23)) (n 132054384607 1 (l 131953983487 23) (l 132070498303 23))) (n 136348565503 23 (n 133110050911 23 (l 133009506823 4) (l 133143444991 23)) (n 137422045183 4 (l 137412739231 1) (l 137437872127 23)))) (n 150855479167 16 (n 150642912127 16 (n 147019561951 23 (l 147019342111 16) (l 150017385031 4)) (n 150726981343 23 (l 150704067673 23) (l 150830645983 23))) (n 151397072767 16 (n 151165317343 23 (l 151137237301 23) (l 151171637251 1)) (n 151697955847 23 (l 151686487423 4) .empty))))
set_option maxRecDepth 100000 in
private theorem ok106 : correct m106=true := by decide +kernel
private def m107 := (n 173299915993 23 (n 155531957221 16 (n 154112354287 23 (n 154081014781 23 (l 151934205823 23) (l 154083955327 23)) (n 155513601631 23 (l 154112356351 23) (l 155524923391 23))) (n 166567538341 23 (n 155539472383 23 (l 155533180927 23) (l 156765068191 23)) (n 173278436767 23 (l 167715381247 23) (l 173279081473 23)))) (n 195357822973 23 (n 195292106623 23 (n 193831862143 23 (l 173299953517 1) (l 195211917841 23)) (n 195334248001 23 (l 195295117183 23) (l 195356344801 23))) (n 198065423287 23 (n 197814451711 23 (l 195358097023 23) (l 198061424551 23)) (n 199378333663 23 (l 199378333183 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok107 : correct m107=true := by decide +kernel
private def m53 := (n 151829080063 4 m106 m107)
set_option maxRecDepth 100000 in
private theorem ok53 : correct m53=true := correct_node (by decide +kernel) ok106 ok107
private def m26 := (n 117191401471 4 m52 m53)
set_option maxRecDepth 100000 in
private theorem ok26 : correct m26=true := correct_node (by decide +kernel) ok52 ok53
private def m108 := (n 205368334111 16 (n 201595027327 23 (n 200284876543 23 (n 199985248237 16 (l 199633051663 23) (l 199995645727 16)) (n 201561088543 23 (l 201536676127 23) (l 201569265151 4))) (n 203877801793 23 (n 201861922687 1 (l 201861660673 23) (l 203763363871 23)) (n 204547555327 23 (l 204501909511 23) (l 205367803903 23)))) (n 206157807103 23 (n 205621428223 23 (n 205449715711 1 (l 205385062327 23) (l 205487273983 23)) (n 206114652481 23 (l 206091064351 23) (l 206116487167 23))) (n 222779110087 23 (n 215962271743 23 (l 206158036927 23) (l 221115932671 16)) (n 223112889343 23 (l 222855302743 23) (l 223153316863 23)))))
set_option maxRecDepth 100000 in
private theorem ok108 : correct m108=true := by decide +kernel
private def m109 := (n 252168251821 1 (n 228451383583 23 (n 227850305623 23 (n 227020734463 23 (l 225824473087 23) (l 227158675453 23)) (n 228439357231 23 (l 227864606503 23) (l 228439359487 23))) (n 234249893887 23 (n 233260140031 23 (l 230250059491 4) (l 233264849407 23)) (n 235123963903 23 (l 234355385311 16) (l 235149160447 23)))) (n 266186015041 1 (n 263907964927 23 (n 254196227737 23 (l 254194568791 23) (l 254534413303 23)) (n 264206557183 23 (l 264055200361 23) (l 265985982463 4))) (n 266286886783 23 (n 266218004677 23 (l 266187984991 23) (l 266286399487 16)) (n 266286891007 16 (l 266286886903 4) .empty))))
set_option maxRecDepth 100000 in
private theorem ok109 : correct m109=true := by decide +kernel
private def m54 := (n 225383998303 23 m108 m109)
set_option maxRecDepth 100000 in
private theorem ok54 : correct m54=true := correct_node (by decide +kernel) ok108 ok109
private def m110 := (n 301492588021 23 (n 291915571951 1 (n 274825478461 23 (n 272696870911 23 (l 272695050493 4) (l 272729643007 23)) (n 274842779647 23 (l 274842255487 23) (l 274842779713 23))) (n 294298836991 23 (n 294261425791 23 (l 292072092511 23) (l 294298836703 23)) (n 301408141471 23 (l 294371836543 23) (l 301439754751 23)))) (n 303428384767 23 (n 302690476111 23 (n 301637040127 23 (l 301494960127 23) (l 302391492607 23)) (n 302745518143 23 (l 302727231427 1) (l 303396061183 23))) (n 311065768543 23 (n 308180836351 4 (l 303658164223 23) (l 311028193303 23)) (n 313475201023 23 (l 311066329087 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok110 : correct m110=true := by decide +kernel
private def m111 := (n 400040059423 23 (n 346598187007 23 (n 340684280743 23 (n 313532612461 1 (l 313498161247 23) (l 340663493623 23)) (n 344054531647 23 (l 343873924297 23) (l 346563411967 23))) (n 390716194303 23 (n 346599907327 1 (l 346599907033 23) (l 390590364193 23)) (n 398939742727 16 (l 398029357567 23) (l 399266299903 23)))) (n 407761860607 23 (n 403653001183 4 (n 403119762337 23 (l 400572021307 23) (l 403119870463 23)) (n 407526735871 23 (l 403726131583 23) (l 407529857023 4))) (n 410770222591 23 (n 410736406273 23 (l 410686523461 23) (l 410738229247 16)) (n 410923927423 4 (l 410899431421 4) .empty))))
set_option maxRecDepth 100000 in
private theorem ok111 : correct m111=true := by decide +kernel
private def m55 := (n 313496591623 23 m110 m111)
set_option maxRecDepth 100000 in
private theorem ok55 : correct m55=true := correct_node (by decide +kernel) ok110 ok111
private def m27 := (n 266287972351 23 m54 m55)
set_option maxRecDepth 100000 in
private theorem ok27 : correct m27=true := correct_node (by decide +kernel) ok54 ok55
private def m13 := (n 199470002167 23 m26 m27)
set_option maxRecDepth 100000 in
private theorem ok13 : correct m13=true := correct_node (by decide +kernel) ok26 ok27
private def m6 := (n 99744616591 23 m12 m13)
set_option maxRecDepth 100000 in
private theorem ok6 : correct m6=true := correct_node (by decide +kernel) ok12 ok13
private def m112 := (n 465105599047 23 (n 431923963903 23 (n 412224585727 23 (n 412174003231 23 (l 412172692831 23) (l 412224315127 23)) (n 412313713663 23 (l 412249747423 23) (l 412316045311 23))) (n 445639589887 23 (n 442231863841 23 (l 441042631423 23) (l 445557990841 23)) (n 459812098321 4 (l 454058276863 23) (l 459888572287 23)))) (n 528185261893 23 (n 470193359743 23 (n 468717830143 23 (l 466523598847 16) (l 468765605887 23)) (n 519784406527 1 (l 518208372151 16) (l 519816117727 16))) (n 532476330367 23 (n 532344233983 23 (l 528282024967 23) (l 532373602687 23)) (n 549686607871 23 (l 532573779967 16) (l 588513087937 23)))))
set_option maxRecDepth 100000 in
private theorem ok112 : correct m112=true := by decide +kernel
private def m113 := (n 626983895623 23 (n 607241630353 23 (n 603274084351 16 (n 602804052511 4 (l 588597364351 16) (l 602979806503 23)) (n 604686641287 23 (l 604686262783 23) (l 604782460927 23))) (n 616428468223 23 (n 607732187143 23 (l 607466960767 23) (l 616009033183 23)) (n 622132717567 23 (l 622127715073 23) (l 622161531391 16)))) (n 693199814623 23 (n 687785373727 23 (n 681326984983 23 (l 627065224921 23) (l 687785223583 23)) (n 693199647193 23 (l 693125628031 23) (l 693199814071 23))) (n 795005748703 23 (n 789827415007 16 (l 693199814653 23) (l 789843528961 23)) (n 796046528503 23 (l 795972214783 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok113 : correct m113=true := by decide +kernel
private def m56 := (n 588596547871 23 m112 m113)
set_option maxRecDepth 100000 in
private theorem ok56 : correct m56=true := correct_node (by decide +kernel) ok112 ok113
private def m114 := (n 818008032223 23 (n 807306002431 23 (n 806239728913 4 (n 800077976167 23 (l 799933766143 23) (l 800080118911 23)) (n 806379978751 23 (l 806281527313 23) (l 807305998327 23))) (n 815511240703 23 (n 807452803063 4 (l 807447679231 23) (l 815059713031 23)) (n 817117528063 23 (l 815523725311 23) (l 818007638047 23)))) (n 821848246783 23 (n 821546712703 23 (n 818191268863 23 (l 818008162303 23) (l 821329162333 23)) (n 821843661061 23 (l 821674661887 23) (l 821844836863 23))) (n 824394138367 23 (n 822475495447 23 (l 821943604231 23) (l 824348508163 23)) (n 824464900087 23 (l 824395186753 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok114 : correct m114=true := by decide +kernel
private def m115 := (n 1063883277343 23 (n 911291539783 4 (n 908009068663 23 (n 904282460671 23 (l 885629124607 23) (l 904337629471 23)) (n 908639337343 23 (l 908639048671 23) (l 910941987847 23))) (n 930211486591 1 (n 911458402303 23 (l 911458398847 23) (l 920994693127 23)) (n 1056550406143 23 (l 1036416744157 23) (l 1056563953663 23)))) (n 1065147564031 23 (n 1064745010183 23 (n 1064070029311 23 (l 1063948255231 23) (l 1064076054583 23)) (n 1064952529687 16 (l 1064883451903 23) (l 1065139568671 23))) (n 1099500093463 23 (n 1099374264577 23 (l 1065151889407 16) (l 1099376361463 4)) (n 1177044722527 23 (l 1099503239167 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok115 : correct m115=true := by decide +kernel
private def m57 := (n 824627207167 23 m114 m115)
set_option maxRecDepth 100000 in
private theorem ok57 : correct m57=true := correct_node (by decide +kernel) ok114 ok115
private def m28 := (n 798681481921 23 m56 m57)
set_option maxRecDepth 100000 in
private theorem ok28 : correct m28=true := correct_node (by decide +kernel) ok56 ok57
private def m116 := (n 1254122061823 23 (n 1231942833181 23 (n 1210908148063 23 (n 1205759017471 16 (l 1205632729087 23) (l 1206543547903 23)) (n 1214632640503 23 (l 1214632016383 23) (l 1215325632511 23))) (n 1244199383071 23 (n 1232648118271 23 (l 1231942857631 23) (l 1232722985023 23)) (n 1244322728773 23 (l 1244265435103 23) (l 1253976162157 23)))) (n 1386392743807 1 (n 1386148154527 23 (n 1375549835551 23 (l 1254128058367 23) (l 1375570454527 16)) (n 1386390056977 23 (l 1386148163551 23) (l 1386391443967 23))) (n 1561967460673 23 (n 1550654110267 23 (l 1386399327967 16) (l 1561955412103 23)) (n 1562862682111 16 (l 1562862616543 23) (l 1595026663423 23)))))
set_option maxRecDepth 100000 in
private theorem ok116 : correct m116=true := by decide +kernel
private def m117 := (n 1636015284223 4 (n 1614706934017 23 (n 1602291236863 23 (n 1600152141823 23 (l 1599894126463 23) (l 1602289155967 23)) (n 1612554121207 23 (l 1612488708223 23) (l 1612760219647 23))) (n 1614900985861 23 (n 1614710554111 23 (l 1614708260863 4) (l 1614895380991 23)) (n 1630123589377 23 (l 1614905606143 23) (l 1632104480767 23)))) (n 1648697065471 16 (n 1642955014111 1 (n 1642891968511 23 (l 1636380434431 23) (l 1642946649181 23)) (n 1643886163033 23 (l 1642959192031 1) (l 1648686577861 23))) (n 1649262460927 23 (n 1648898342911 16 (l 1648787228293 23) (l 1648986424831 23)) (n 1765397894431 16 (l 1763252131831 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok117 : correct m117=true := by decide +kernel
private def m58 := (n 1595913865471 23 m116 m117)
set_option maxRecDepth 100000 in
private theorem ok58 : correct m58=true := correct_node (by decide +kernel) ok116 ok117
private def m118 := (n 2113354633777 23 (n 1822804421791 4 (n 1785227681791 23 (n 1782559240831 23 (l 1768927076863 23) (l 1782559244287 23)) (n 1816017631633 23 (l 1803080610007 23) (l 1817265876241 4))) (n 1875033718783 23 (n 1825084669951 23 (l 1824780882193 23) (l 1842001676287 23)) (n 2111263735807 23 (l 1876076791807 23) (l 2113111326727 23)))) (n 2181439718137 16 (n 2128155213823 23 (n 2127887859703 4 (l 2127871054471 16) (l 2128152109183 23)) (n 2129905321471 23 (l 2129762718751 23) (l 2130295095223 23))) (n 2352609084031 23 (n 2199006445567 23 (l 2198746432261 16) (l 2335325913313 23)) (n 2354390663167 23 (l 2354389601791 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok118 : correct m118=true := by decide +kernel
private def m119 := (n 2751140908927 23 (n 2430942658567 23 (n 2411940632293 23 (n 2411907150007 23 (l 2411518001791 23) (l 2411926126591 23)) (n 2429265374071 23 (l 2427167293567 23) (l 2430636638743 23))) (n 2507801549023 23 (n 2488530894847 23 (l 2488209349453 4) (l 2488665047551 16)) (n 2508253724671 23 (l 2507801608063 23) (l 2685476962303 23)))) (n 3204578312191 23 (n 2772798660607 16 (n 2772782226847 23 (l 2751141251071 23) (l 2772798655903 23)) (n 3184976142913 4 (l 3180012384127 23) (l 3203994656767 1))) (n 3229786570783 23 (n 3224983568383 23 (l 3224977224991 23) (l 3225123620863 23)) (n 3262110474367 23 (l 3260245098367 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok119 : correct m119=true := by decide +kernel
private def m59 := (n 2411484489727 1 m118 m119)
set_option maxRecDepth 100000 in
private theorem ok59 : correct m59=true := correct_node (by decide +kernel) ok118 ok119
private def m29 := (n 1768633032703 23 m58 m59)
set_option maxRecDepth 100000 in
private theorem ok29 : correct m29=true := correct_node (by decide +kernel) ok58 ok59
private def m14 := (n 1195990239967 23 m28 m29)
set_option maxRecDepth 100000 in
private theorem ok14 : correct m14=true := correct_node (by decide +kernel) ok28 ok29
private def m120 := (n 3645831421951 23 (n 3565118554111 23 (n 3287790145537 23 (n 3285918384061 4 (l 3272697970687 23) (l 3287374644247 23)) (n 3297972849151 23 (l 3297838584841 4) (l 3565116981247 23))) (n 3634556158591 23 (n 3617153128447 23 (l 3606156152671 23) (l 3632480088703 23)) (n 3634557353983 23 (l 3634556194783 23) (l 3645674439943 23)))) (n 4259007759871 16 (n 4226222914567 16 (n 3761549344621 1 (l 3650365598161 23) (l 4222527463423 23)) (n 4258921712767 23 (l 4258149875761 23) (l 4258976240671 16))) (n 4363147845631 16 (n 4260590256127 1 (l 4259499997183 23) (l 4260607557631 23)) (n 4668461023231 16 (l 4397207655391 23) (l 4671993972223 23)))))
set_option maxRecDepth 100000 in
private theorem ok120 : correct m120=true := by decide +kernel
private def m121 := (n 6399576768511 23 (n 5015593682647 23 (n 4861880680471 1 (n 4861295576737 23 (l 4854856546303 23) (l 4861864581631 23)) (n 4930589370367 23 (l 4930589269321 4) (l 4930893463711 23))) (n 5544592618111 23 (n 5015945465983 23 (l 5015603216383 23) (l 5016478380097 1)) (n 6251459108863 23 (l 6251450998783 4) (l 6360045989503 23)))) (n 6524221005823 23 (n 6451039797247 16 (n 6449916197407 23 (l 6409156623871 16) (l 6450247245823 23)) (n 6459603943447 23 (l 6459581421823 23) (l 6459622424503 23))) (n 6575548441921 23 (n 6572323561471 16 (l 6571030413823 23) (l 6575441899903 23)) (n 6595541478751 16 (l 6575582388223 4) .empty))))
set_option maxRecDepth 100000 in
private theorem ok121 : correct m121=true := by decide +kernel
private def m60 := (n 4823919344767 16 m120 m121)
set_option maxRecDepth 100000 in
private theorem ok60 : correct m60=true := correct_node (by decide +kernel) ok120 ok121
private def m122 := (n 9417563045887 23 (n 8521180512223 23 (n 7264932429823 23 (n 7130236963327 23 (l 6910783422463 23) (l 7140907679743 23)) (n 8519000605183 23 (l 7291222360063 23) (l 8521164783583 23))) (n 8795010891703 23 (n 8727304620031 23 (l 8521181560831 23) (l 8794949820703 23)) (n 9410422607797 23 (l 8796067856383 23) (l 9417562652671 16)))) (n 9953595097087 16 (n 9672266252287 23 (n 9647822077951 1 (l 9647820322303 23) (l 9647838721831 4)) (n 9717061517311 23 (l 9716919976447 23) (l 9723778138111 23))) (n 10031206498303 4 (n 9954123579391 23 (l 9954088808977 23) (l 9954660190207 23)) (n 11004566035327 23 (l 10032964356991 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok122 : correct m122=true := by decide +kernel
private def m123 := (n 13191077451841 4 (n 12919224664063 23 (n 12737004437503 23 (n 11091197025151 1 (l 11091131386471 16) (l 12720049536511 23)) (n 12899832779263 23 (l 12818305445887 23) (l 12917666086903 23))) (n 13143623335903 23 (n 13048442028031 23 (l 13048179851263 23) (l 13048446185503 23)) (n 13151189859967 23 (l 13149240837631 23) (l 13189828118527 23)))) (n 18820836429841 23 (n 15047106363391 23 (n 14713987530751 23 (l 14170238676991 16) (l 14928645401983 23)) (n 17037967499521 23 (l 16892232009727 23) (l 18818475774481 23))) (n 19302523871263 23 (n 19295261800447 23 (l 19290121054207 23) (l 19295644155901 23)) (n 19447540109377 23 (l 19304770699231 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok123 : correct m123=true := by decide +kernel
private def m61 := (n 11090010048511 23 m122 m123)
set_option maxRecDepth 100000 in
private theorem ok61 : correct m61=true := correct_node (by decide +kernel) ok122 ok123
private def m30 := (n 6595579742977 1 m60 m61)
set_option maxRecDepth 100000 in
private theorem ok30 : correct m30=true := correct_node (by decide +kernel) ok60 ok61
private def m124 := (n 26298607092223 23 (n 25835369134591 23 (n 20066086682623 4 (n 19909320900607 23 (l 19447611907231 16) (l 20065928732671 1)) (n 24991478989951 16 (l 22182432210943 23) (l 25803966259711 23))) (n 26287246671871 23 (n 26096759078911 23 (l 25838523240703 23) (l 26096892378373 23)) (n 26289494806573 23 (l 26287347072487 23) (l 26297025757381 23)))) (n 29202928917367 23 (n 26382876803071 23 (n 26379689787391 23 (l 26379153047551 23) (l 26382171811927 16)) (n 28525691746087 23 (l 26383967320063 23) (l 29166669630247 23))) (n 34084721913343 4 (n 33810033016831 23 (l 29472064815103 23) (l 33810047565823 23)) (n 34084726243327 23 (l 34084721917951 23) (l 34905182830591 1)))))
set_option maxRecDepth 100000 in
private theorem ok124 : correct m124=true := by decide +kernel
private def m125 := (n 52574694146047 23 (n 40132059594751 23 (n 35184036545023 23 (n 35177661243391 23 (l 34909394288767 23) (l 35177828993023 23)) (n 37670187156487 23 (l 35184094183423 23) (l 38895045443767 23))) (n 51205128646687 23 (n 50011605827551 23 (l 40132096819201 23) (l 50011647524863 23)) (n 51608318640127 23 (l 51599589466111 23) (l 52574560452607 23)))) (n 68151869998087 23 (n 52764746973151 23 (n 52603270255903 4 (l 52578989637631 23) (l 52603683534847 23)) (n 58865736654847 23 (l 57041896865791 23) (l 68101001413663 23))) (n 70359751589887 16 (n 69818436895231 23 (l 68169452484607 1) (l 70359616389247 1)) (n 70367987107381 23 (l 70359915184837 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok125 : correct m125=true := by decide +kernel
private def m62 := (n 34905199476481 23 m124 m125)
set_option maxRecDepth 100000 in
private theorem ok62 : correct m62=true := correct_node (by decide +kernel) ok124 ok125
private def m126 := (n 136304040149503 23 (n 80264195735551 1 (n 77789835623881 23 (n 77158908864007 23 (l 70368542818303 23) (l 77677702744063 4)) (n 79632988110847 16 (l 77790313447423 23) (l 79637281521631 23))) (n 105529286374783 23 (n 105149121675391 23 (l 103197737225311 16) (l 105209283608641 23)) (n 120004604340223 23 (l 105531641429503 23) (l 136304007839743 23)))) (n 160528693460983 23 (n 154365419032543 4 (n 140711445970951 23 (l 139620731322367 23) (l 140719234778623 23)) (n 157778856615241 23 (l 154365419513653 23) (l 160511517711367 23))) (n 210414132408343 23 (n 208770877620223 23 (l 206433273511903 23) (l 210298778550271 16)) (n 211058849345023 23 (l 210419037698047 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok126 : correct m126=true := by decide +kernel
private def m127 := (n 844253131440127 16 (n 412866616229887 23 (n 308730838065151 23 (n 270480396718591 23 (l 211063014422527 23) (l 281474439839743 23)) (n 321057386921983 23 (l 311159411468287 23) (l 321057395159551 23))) (n 562879086460927 23 (n 558547512324127 23 (l 422117698691071 23) (l 558550841556991 1)) (n 622323581031391 16 (l 622209630470143 23) (l 825733098242047 23)))) (n 3366635746230271 23 (n 1125891048464383 23 (n 1125761394137983 23 (l 933275849467903 23) (l 1125762467889151 23)) (n 1683352302092287 23 (l 1682390229450751 23) (l 2251512050876383 23))) (n 11268597730001407 16 (n 4468406466117631 23 (l 3377008230760447 16) (l 6604766348048383 23)) (n 18012199486226431 23 (l 17446913003487103 23) .empty))))
set_option maxRecDepth 100000 in
private theorem ok127 : correct m127=true := by decide +kernel
private def m63 := (n 211058987892607 23 m126 m127)
set_option maxRecDepth 100000 in
private theorem ok63 : correct m63=true := correct_node (by decide +kernel) ok126 ok127
private def m31 := (n 70368206127103 23 m62 m63)
set_option maxRecDepth 100000 in
private theorem ok31 : correct m31=true := correct_node (by decide +kernel) ok62 ok63
private def m15 := (n 19447578345343 23 m30 m31)
set_option maxRecDepth 100000 in
private theorem ok15 : correct m15=true := correct_node (by decide +kernel) ok30 ok31
private def m7 := (n 3272031868927 1 m14 m15)
set_option maxRecDepth 100000 in
private theorem ok7 : correct m7=true := correct_node (by decide +kernel) ok14 ok15
private def m3 := (n 410924515327 23 m6 m7)
set_option maxRecDepth 100000 in
private theorem ok3 : correct m3=true := correct_node (by decide +kernel) ok6 ok7
private def m1 := (n 21659763277 23 m2 m3)
set_option maxRecDepth 100000 in
private theorem ok1 : correct m1=true := correct_node (by decide +kernel) ok2 ok3
def table := m1
theorem certified : correct table=true := ok1
end OMA.ElevenResidual283Memo

/-! The normalized tail beyond 6143 has ternary budget 0. -/
namespace OMA.ElevenDeep6143
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenGuidedFullChunks

def origin : Node := ⟨[73,127,283,751,1531,3967,6143],[],18893133069145864252561,75,6144⟩

private theorem zero_recipient {S : Finset Nat} (total : ∑r∈S,cost r=0) :
    ∀j, 0<j → ([] : List Nat).count j=count S j := by
  intro j pos
  have no : count S j=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro r h
    obtain ⟨m,eq⟩ := mem_filter.mp h
    have small := Finset.single_le_sum (s:=S) (f:=cost) (fun _ _ => Nat.zero_le _) m
    omega
  simp [no]

set_option maxRecDepth 100000 in
theorem registered (done : Closed true (75,origin)) : R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2_H2_R1.H4 := by
  refine ⟨0,?_⟩
  intro p S pp large pr bal no257 total
  exfalso
  have dvd : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    change (256+1:Nat)∣256^p+1
    simpa only [one_pow] using (pp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 256 1
  have natbal : (2^(8*p)+1)*2^75*(∏r∈S,(r+1)) =
      2^(8*p+1)*18893133069145864252561*(∏r∈S,r) := by
    calc
      _ = (((2^(8*p)+1)/257)*257)*2^75*(∏r∈S,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^75*(∏r∈S,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  have old : ∀r∈origin.openPrimes.toFinset,r≤6143 := by decide
  have ds : Disjoint origin.openPrimes.toFinset S :=
    disjoint_left.mpr fun r h m => (Nat.not_le_of_gt (pr r m).1) (old r h)
  have fixed : Disjoint (excluded true).toFinset S := by
    have bounded : ∀r∈(excluded true).toFinset,r≤6143 := by decide
    exact disjoint_left.mpr fun r h m => (Nat.not_le_of_gt (pr r m).1) (bounded r h)
  have real : Realizes true (8*p) origin S := by
    refine ⟨⟨(by decide +kernel),fun r m=>⟨(pr r m).2.1,by have := (pr r m).1; omega⟩,ds,no257,total,natbal⟩,
      (by decide),(by decide),(by decide),zero_recipient total,(by decide),fun r m=>(pr r m).1,fixed,(by decide)⟩
  exact close done (8*p) S (by omega) real
end OMA.ElevenDeep6143

/- Each prefix-code symbol gives the child count and scan scale of a node.
Six exceptional cuts retain their explicit prices. References name earlier,
individually certified subtrees. The kernel checks every decoded tree. -/
/-! The two passes constructing default prices only lower them. Each candidate
with an old divisor lowers a price belonging to one of its divisors. Its final
price therefore already satisfies the coverage test. -/
namespace OMA.ElevenDefaultCoverage
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull ElevenMemo

private abbrev Stage := List Nat × Nat
private def good (op : List Nat) (C : Nat) (P : Prices) :=
  P.map Prod.fst=op ∧ ∀ z∈P, 2≤z.2 ∧ z.2≤C+1
private def below (P Q : Prices) := ∀ z∈P, ∃ l≤z.2, (z.1,l)∈Q
private def covers (P : Prices) (e : Stage) := ∃ r∈e.1, ∃ l≤e.2, (r,l)∈P
private def fits (op : List Nat) (e : Stage) := 2≤e.2 ∧ ∀r∈e.1,r∈op
private def active (unary : Bool) (e : Stage) : Prop :=
  if unary then e.1.length=1 else 2≤e.1.length

private theorem below_refl (P : Prices) : below P P := fun z h => ⟨z.2,le_rfl,h⟩
private theorem below_trans {P Q R : Prices} (pq : below P Q) (qr : below Q R) : below P R := by
  intro z hz
  obtain ⟨l,le,mem⟩ := pq z hz
  obtain ⟨m,mle,mh⟩ := qr (z.1,l) mem
  exact ⟨m,mle.trans le,mh⟩
private theorem stays {P Q : Prices} {e : Stage} (pq : below P Q) (h : covers P e) : covers Q e := by
  obtain ⟨r,rh,l,le,mem⟩ := h
  obtain ⟨m,mle,mh⟩ := pq (r,l) mem
  exact ⟨r,rh,m,mle.trans le,mh⟩

private theorem lower_keys (P : Prices) (r n : Nat) : (lowerAt P r n).map Prod.fst=P.map Prod.fst := by
  induction P with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨t,l⟩
    by_cases h : r=t <;> simp [lowerAt,h,lowerAt] at ih ⊢ <;> exact ih

private theorem lowered {op C P} (ok : good op C P) {r n : Nat} (two : 2≤n) :
    good op C (lowerAt P r n) ∧ below P (lowerAt P r n) := by
  refine ⟨⟨(lower_keys ..).trans ok.1,?_⟩,?_⟩
  · intro z mem
    obtain ⟨⟨t,l⟩,ht,rfl⟩ := List.mem_map.mp mem
    have lim := ok.2 (t,l) ht
    by_cases h : r=t <;> simp [h] <;> omega
  · intro z hz
    rcases z with ⟨t,l⟩
    have mapped := List.mem_map_of_mem (f:=fun (q,L) => if r==q then (q,min L n) else (q,L)) hz
    by_cases h : r=t
    · exact ⟨min l n,min_le_left ..,by simpa [lowerAt,h] using mapped⟩
    · exact ⟨l,le_rfl,by simpa [lowerAt,h] using mapped⟩

private theorem lower_hit {op C P} (ok : good op C P) {e : Stage} {r : Nat}
    (inside : r∈op) (used : r∈e.1) : covers (lowerAt P r e.2) e := by
  rw [←ok.1] at inside
  obtain ⟨⟨t,l⟩,mem,eq⟩ := List.mem_map.mp inside
  change t=r at eq
  subst t
  have mapped := List.mem_map_of_mem (f:=fun (q,L) => if r==q then (q,min L e.2) else (q,L)) mem
  exact ⟨r,used,min l e.2,min_le_right ..,by simpa [lowerAt] using mapped⟩

private def pick (D : List Nat) (b : Option (Nat×Nat)) (z : Nat×Nat) :=
  if D.contains z.1 then match b with
    | none => some z | some y => if z.2<y.2 then some z else b
  else b
private theorem pick_ok (D : List Nat) (b : Option (Nat×Nat)) (z : Nat×Nat)
    (h : ∀v,b=some v → v.1∈D) : ∀v,pick D b z=some v → v.1∈D := by
  intro v hv
  by_cases m : z.1∈D
  · cases b with
    | none =>
      have eq : z=v := by simpa [pick,m] using hv
      exact eq ▸ m
    | some y =>
      by_cases le : z.2<y.2 <;> simp [pick,m,le] at hv <;> subst v
      · exact m
      · exact h _ rfl
  · exact h _ (by simpa [pick,m] using hv)
private theorem pick_some (D : List Nat) (b : Option (Nat×Nat)) (z : Nat×Nat) :
    pick D b z≠none ↔ b≠none ∨ z.1∈D := by
  by_cases m : z.1∈D <;> cases b with
    | none => simp [pick,m]
    | some y => by_cases le : z.2<y.2 <;> simp [pick,m,le]
private theorem best (D : List Nat) (P : Prices) (member : ∃z∈P,z.1∈D) :
    ∃v,bestSlot D P=some v ∧ v.1∈D := by
  have aux (xs : Prices) (b : Option (Nat×Nat)) (ok : ∀v,b=some v → v.1∈D)
      (hit : b≠none ∨ ∃z∈xs,z.1∈D) : ∃v,xs.foldl (pick D) b = some v ∧ v.1∈D := by
    induction xs generalizing b with
    | nil =>
      cases b with
      | none => simp at hit
      | some v => exact ⟨v,rfl,ok v rfl⟩
    | cons z xs ih =>
      apply ih (pick D b z) (pick_ok D b z ok)
      rcases hit with earlier|⟨x,hx,mem⟩
      · exact Or.inl ((pick_some ..).mpr (.inl earlier))
      · rcases List.mem_cons.mp hx with rfl|tail
        · exact Or.inl ((pick_some ..).mpr (.inr mem))
        · exact Or.inr ⟨x,tail,mem⟩
  exact aux P none (by simp) (.inr member)

private def stage (unary : Bool) (P : Prices) (e : Stage) : Prices :=
  if unary then match e.1 with | [r] => lowerAt P r e.2 | _ => P
  else match e.1 with
    | _::_::_ => match bestSlot e.1 P with | some (r,_) => lowerAt P r e.2 | none => P
    | _ => P

private theorem stage_ok {op C P} {e : Stage} (u : Bool) (ok : good op C P) (f : fits op e) :
    good op C (stage u P e) ∧ below P (stage u P e) ∧ (active u e → covers (stage u P e) e) := by
  rcases e with ⟨D,n⟩
  cases D with
  | nil => cases u <;> simpa [stage,active] using And.intro ok (below_refl P)
  | cons x xs => cases xs with
    | nil => cases u with
      | false => simpa [stage,active] using And.intro ok (below_refl P)
      | true =>
        obtain ⟨a,b⟩ := lowered (r:=x) ok f.1
        exact ⟨a,b,fun _=>lower_hit ok (f.2 x (by simp)) (by simp)⟩
    | cons y ys => cases u with
      | true => simpa [stage,active] using And.intro ok (below_refl P)
      | false =>
        have inP := f.2 x (by simp)
        rw [←ok.1] at inP
        obtain ⟨z,mem,eq⟩ := List.mem_map.mp inP
        obtain ⟨⟨r,l⟩,choice,hr⟩ := best (x::y::ys) P ⟨z,mem,by simp [eq]⟩
        simp only [stage, Bool.false_eq_true,if_false,choice]
        obtain ⟨a,b⟩ := lowered (r:=r) ok f.1
        exact ⟨a,b,fun _=>lower_hit ok (f.2 r hr) hr⟩

private theorem stages_ok (op : List Nat) (C : Nat) (u : Bool) (es : List Stage) (P : Prices)
    (ok : good op C P) (fs : ∀e∈es,fits op e) :
    good op C (es.foldl (stage u) P) ∧ below P (es.foldl (stage u) P) ∧
    ∀e∈es,active u e → covers (es.foldl (stage u) P) e := by
  induction es generalizing P with
  | nil => exact ⟨ok,below_refl _,by simp⟩
  | cons e es ih =>
    obtain ⟨good1,down1,hit⟩ := stage_ok u ok (fs e List.mem_cons_self)
    obtain ⟨last,down2,later⟩ := ih _ good1 (fun z h => fs z (List.mem_cons_of_mem _ h))
    refine ⟨last,below_trans down1 down2,?_⟩
    intro z hz act
    rcases List.mem_cons.mp hz with rfl|h
    · exact stays down2 (hit act)
    · exact later z h act

theorem default_valid (s : Node) (ps : List Nat) (C : Nat) (pos : 1≤C) (room : ∀p∈ps,2≤p) :
    valid s ps C (prices s ps C) true = true := by
  let es := ps.map (fun p=>(spent s p,effect s p))
  let base := s.openPrimes.map (fun r=>(r,C+1))
  have ok : good s.openPrimes C base := by
    refine ⟨by simp [base,Function.comp_def],?_⟩
    intro z mem
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    simp; omega
  have fs : ∀e∈es,fits s.openPrimes e := by
    intro e mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact ⟨(room p hp).trans (effect_ge s (room p hp)),fun _ h=>(List.mem_filter.mp h).1⟩
  obtain ⟨first,_,unary⟩ := stages_ok s.openPrimes C true es base ok fs
  obtain ⟨last,down,multi⟩ := stages_ok s.openPrimes C false es _ first fs
  change good s.openPrimes C (prices s ps C) at last
  simp only [valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  refine ⟨⟨last.1,?_⟩,?_⟩
  · intro z mem
    exact ⟨decide_eq_true (last.2 z mem).1,decide_eq_true (last.2 z mem).2⟩
  · intro p hp
    apply Bool.or_eq_true_iff.mpr
    by_cases empty : (spent s p)=[]
    · exact .inl (by simp [empty])
    · right
      let e : Stage := (spent s p,effect s p)
      have he : e∈es := List.mem_map_of_mem (f:=fun p=>(spent s p,effect s p)) hp
      have h : covers (prices s ps C) e := by
        by_cases one : (spent s p).length=1
        · exact stays down (unary _ he one)
        · apply multi _ he
          change 2≤(spent s p).length
          have := List.length_pos_iff.mpr empty
          omega
      obtain ⟨r,hr,l,le,mem⟩ := h
      apply List.any_eq_true.mpr
      exact ⟨(r,l),mem,Bool.and_eq_true_iff.mpr ⟨(List.mem_filter.mp hr).2,
        Bool.or_eq_true_iff.mpr (.inr (by simpa using le))⟩⟩

end OMA.ElevenDefaultCoverage

/-! Each default price is already certified by the construction. Check explicit
price lists in full and use the construction theorem for default lists. -/
namespace OMA.ElevenCertifiedDefaults
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull ElevenGuidedFullChunks
open ElevenMemo ElevenFastBounds ElevenDefaultCoverage

private def chosen (t : Table) (s : Node) (ps : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then floors t s ps C else s.openPrimes.zip (codes.map (decode C ps))

private theorem already_valid {t : Table} (ok : correct t=true) (s : Node) (ps : List Nat) (C : Nat)
    (pos : 1≤C) (room : ∀p∈ps,2≤p) : validMemo t s ps C (floors t s ps C) true=true := by
  have price (p : Nat) : priced t (enabled s) p = effect s p := by
    simp [priced,effect,lookup_correct ok]
  simpa only [validMemo,floors_eq ok,price,valid] using default_valid s ps C pos room

private def verifiedPrices (t : Table) (s : Node) (ps : List Nat) (C : Nat) (rich : Bool)
    (codes : List Nat) : Bool :=
  if rich=true ∧ codes=[] ∧ 1≤C ∧ ps.all (fun p=>2≤p)=true then true else
  validMemo t s ps C (chosen t s ps C codes) rich

private theorem verifiedPrices_eq {t : Table} (ok : correct t=true) (s : Node) (ps : List Nat)
    (C : Nat) (rich : Bool) (codes : List Nat) :
    verifiedPrices t s ps C rich codes=validMemo t s ps C (chosen t s ps C codes) rich := by
  unfold verifiedPrices
  split
  · rename_i h
    obtain ⟨rfl,rfl,pos,room⟩ := h
    exact (already_valid ok s ps C pos (fun q h => of_decide_eq_true (List.all_eq_true.mp room q h))).symm
  · rfl

def loss (t : Table) (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) :=
  let ps := x::xs
  let v := upperBound s ps x scan (chosen t s ps scan codes)
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    verifiedPrices t s ps scan rich codes

private theorem loss_eq {t : Table} (ok : correct t=true) : loss t=quickLoss t := by
  funext s c rich codes x xs
  simp only [loss,quickLoss,verifiedPrices_eq ok,chosen] <;> rfl

def test (t : Table) (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N := 2^s.twos
    let hi := ceiling s
    let scan := max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps := pool side s (floor s) scan
    let n := kids.length
    let suff := ps.drop n
    (match suff with | [] => true | q::qs => hi < q || loss t s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (node,p) => test t pool side refs k (after s p) node)

theorem test_eq {t : Table} (ok : correct t=true) (pool : Pool) (side : Bool) (refs : List Point)
    (k : Nat) (s : Node) (tree : Tree) : test t pool side refs k s tree=quickTest t pool side refs k s tree := by
  induction k generalizing s tree with
  | zero => cases tree <;> rfl
  | succ k ih =>
    cases tree with
    | ref i => rfl
    | step scale rich codes kids => simp only [test,quickTest,loss_eq ok,ih] <;> rfl

end OMA.ElevenCertifiedDefaults

namespace OMA.ElevenResidual283Trees
open ElevenCensusReplay ElevenGuidedFullChunks
private def codebook : Nat := 0x3213204226814413004403013213205615236ff3005603013213204226624413004403013213205426439a23005023013213204226a04413004403013213205615236803005603013213204227c04413004403013213205428258633005023013213204226814413004403013213205615236ff3005603013213204226624413004403013213205426437243005023013213204226a04413004403013213205615236803005603013213204227a14413004403013213205427447033005023013213204226814413004403013213205615236ff3005603013213204226624413004403013213205426438823005023013213204226a04413004403013213205615236803005603013213204227c04413004403013213205428c19043005023013213204226814413004403013213205615236ff3005603013213204226624413004403013213205426437243005023013213204226a04413004403013213205615236803005603013213204227a14413004403013213205427447033005023013213204226814413004403013213205615236ff3005603013213204226624413004403013213205426439833005023013213204226a04413004403013213205615236803005603013213204227c04413004403013213205428258633005023013213204226814413004403013213205615236ff3005603013213204226624413004403013213205426437243005023013213204226a04413004403013213205615236803005603013213204227a14413004403013213205427447033005023013213204226814413004403013213205615236ff3005603013213204226624413004403013213205426438823005023013213204226a04413004403013213205615236803005603013213204227c04413004403013213205428c19453005023013213204226814413004403013213205615236ff3005603013213204226624413004403013213205426437243005023013213204226a04413004403013213205615236803005603013213204227a1441300440301321320542744703300502301
private def extra : List (Nat × Nat × Bool × List Nat) := [(1,4,false,[0,0,1,0,0,0,0]),(1,4,false,[13,0,0,1,0,0,0,0])]
private def readTree : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let cell := (codebook >>> (12*(b%512))) % 4096
    let tail := b >>> (cell/256)
    let tag := cell%256
    let sym := if tag==255 then tail%256 else tag
    let t := if tag==255 then tail/256 else tail
    if sym==224 then readTree k (t/256) (.ref (t%256)::stack)
    else if sym==225 then
      let (n,scale,rich,codes) := extra[t%8]?.getD (0,1,false,[])
      readTree k (t/8) (.step scale rich codes (stack.take n)::stack.drop n)
    else
      let n := sym%32
      readTree k t (.step (1 <<< (sym/32)) true [] (stack.take n)::stack.drop n)
private def u (n b : Nat) := (readTree n b []).headD (.ref 0)
private def x0 : Box := ⟨(67,⟨[751,6143,18541,131071,579583,1015423,1048573,3135487],[],5575189741754663341181417419583670643234249,143,3135488⟩),u 115 0x69680d69c3fa9c2253a75fd8962d2650cb02905630791d9bf1d2e96c28349781576c69e1295056146f873ddf1eefcf1bbfc61a417ae96c483b7f1⟩
private def x1 : Box := ⟨(68,⟨[751,1531,6143,18541,131071,579583,1015423,1048573],[],2722261484300968103311782210987511590637,132,1048574⟩),u 122 0x11b8ffee6df7362bbf64612b1a71dfea14bfa852b4e46354fec2f77616b15aaf1b6f8fdcfbd3f6bf2ec9b6ff523577f0a5bff36f4807067ffe5b0c71f1b013⟩
private def x2 : Box := ⟨(71,⟨[283,751,1531,6143,7933,18541,131071,524287],[],5192320744163291811645739352752513,113,524288⟩),u 140 0x19a0c03833da4925cf9e1b8ed1c50216a8d51913f1bd74a306b97b0b776bfa76bd87df098ff7f61f52efd5d09f33fffe7fffd744856fff4c3652976ebf01b08bdf9b76f939⟩
private def x3 : Box := ⟨(67,⟨[73,127,283,751,63463,524287,786271,3135487,4194271],[],174224615322617004312262357234021872006677,138,4194272⟩),u 109 0xa6a3669034a343fb538238a1482b1904c306bdf6395827c1dbcb13b776bfa73f4d36b50a51da7b5ba95c4bbd85e6ef7dfb1b79c65d85e3dc⟩
private def x4 : Box := ⟨(71,⟨[73,127,283,751,1531,24571,63463,131071],[],158456956631757908568669721523,98,131072⟩),u 135 0x1a0f133a5dd85bd6ec36916b12f438da5992f4994b97d035c4fc4b400e0cc785a4742b5c2df1a30a41546b0a89d84e7fe0d55435c6ef63c48ff807ac9986386a1adf74722052fe7e9⟩
private def x5 : Box := ⟨(68,⟨[751,1531,7933,74167,131071,524287,579583,786271],[],5444525250839880494337710541600570806807,133,786272⟩),u 120 0x6a3d5dfdfb13ec29fbb2eefd4927e68823080f240e7aeb76e3f7ebd8dbfa2cbfa2c8074bb6e4fcc7bb875c75e6e8136deb0cc710f1b177fd86⟩
private def x6 : Box := ⟨(72,⟨[73,127,283,751,1531,7933,49141],[],302233577507398155430193,79,49142⟩),u 134 0x474393c7808d96a6562823d1f763749c9b43e60bdffba468f79ee60e843b0cd4d0cc85bf0c500f81fd6f761164db4a6eb6a7bc091b88decdfc0463f8fa14bafe7fff9⟩
private def x7 : Box := ⟨(72,⟨[73,751,1531,7933,24571,71881],[],302235523176714949629803,79,71882⟩),u 72 0x50d7f2ebb0befaefa0405ced0520c623ace390a43480d47aa8532b7614a177ff0bfee06f6⟩
private def x8 : Box := ⟨(73,⟨[73,127,283,751,1531,7933,24571],[],151119863920845731203583,78,24572⟩),u 99 0x46ce80e29cdfdfefd615c481f0668c0b833fbba91430fe757e3afd301e0cf74063f6e807067cbe318715ad83dd6bbe378cc44dda6c13ff8fd3fdc⟩
private def x9 : Box := ⟨(66,⟨[73,127,283,1531,6143,16381,1048573,16248703,98435053],[],174224572292736579453523672518153894605611,138,98435054⟩),u 106 0x1939c8ad5cd2830cb65740b9ea75a96a5bfaff7df1fb78f534fc51c94496a5d1776fafe9c3a6add6dfa7eb2c0cc89a892effb7c89dc⟩
private def x10 : Box := ⟨(67,⟨[73,127,283,1531,6143,16381,1048573,16248703,49217527],[],87112287031340497202164828389957765328849,137,49217528⟩),u 120 0x4f9807066c688ac0a4133e789b152df1f4eff8c9a6784c16d4f1d85610cd1a2e581ba7f69099134dd0ef84f13f89c50f1f61aec6af9091b0f5b6f5287f11c34e⟩
private def x11 : Box := ⟨(67,⟨[73,127,283,1531,6143,1048573,6152191,16248703,33548287],[],22300745268393200977333898460587826758102659,145,33548288⟩),u 74 0x86cf13762ec199ff469cc9983db3186aa223b7b7a368cf9ad7cc850f1386dfd3df16ec6b1aec6⟩
private def x12 : Box := ⟨(68,⟨[73,127,283,1531,16381,126943,1048573,6152191,25161727],[],348449162801495971743344977339968984102953,139,25161728⟩),u 140 0x29465cd93354f03b4daa79b939b40c60149fffec4fa830ea387639b47f278663ffe10a8cd9a3ecff37a9c7fbfba938f9989310a577a64998cdf9b21f3b7952eef91e78f38be5fbd5d9e13⟩
private def x13 : Box := ⟨(68,⟨[73,127,283,1531,6143,16381,1048573,6152191,16248703],[],10889036100160614019121351581464925172617,134,16248704⟩),u 136 0x48cc0783321ce20128b33733ea276a7fa1b3a6d9c63269d064d307a975b6a8f7fc71b68f8e00e0cf782e6148b6d1d0eb8f16fe57cd36b5f2507d71a96ad46f5537a2406920a417bb0b76⟩
private def x14 : Box := ⟨(69,⟨[73,127,283,1531,6143,16381,126943,1048573,6152191],[],85070599768036182668199531606055079977,127,6152192⟩),u 138 0x4f980f06601c19d2971d935c03ea249c6c3c6d352b1d44f8cec7f8c9b773ae3b1a97e7414a2e62c9650f56d4bf0e5aa5bb576b56f7770c9fb61c14ffb61c14717fe2be6bff1616facc7de9⟩
private def x15 : Box := ⟨(67,⟨[73,127,283,16381,524287,1572607,3135487,6152191,16248703],[],2854495476187353157673264245738587392978863079,152,16248704⟩),u 121 0x31021752d4a9ae643ec5b79aeef555e0c5884d9ed9de7746acb9ab8a69eee2624d9a07b75bb6c932a4497f2d6e508b0871237f615fb1a80c2914294cea23176⟩
private def x16 : Box := ⟨(68,⟨[73,127,283,16381,126943,524287,1572607,3135487,6152191],[],22300747280176834538394675756384586476035399,145,6152192⟩),u 122 0x400e0cf119339236bb945b55a3109b2f8d2b0bffac1f84132c815a46bf763a21d2e68ef2c9df45723bc59735b68d6bc2bfcab5f932536f3f5ff0bcd2779dfb73793f1⟩
private def x17 : Box := ⟨(70,⟨[73,127,283,751,1531,6143,16381,126943,1048573],[],10384596386197238217054354820282297,114,1048574⟩),u 125 0xc3c4d21a3414aebf6c2cc3d6ee5d7eb2d84316fef82150d220f5a6271a58243fadcaac21ec2df50a42eec263b9f17fc5878d803833df1c89d3554750b037a44dfd7d3⟩
private def x18 : Box := ⟨(67,⟨[127,283,751,1531,16381,131071,2031103,100646911,612366631],[],2854495388872561244648017775366904226799770781,152,612366632⟩),u 93 0x536762dfade8074b2e7a81c8a592ec59f1fff44f9ff6bf9fbf5fa990ffb1dcbffe420711023e46ca3cff1b59f5dabf1⟩
private def x19 : Box := ⟨(68,⟨[73,127,283,751,1531,16381,131071,1048573,2031103,100646911],[],356811924191747110114584825936074663748280679,149,100646912⟩),u 106 0xd398070674a57f55ff46f68a3f7f1f1a196674b4bffac3c5ffd7f96400bc76ff7e3a9ba10c7708ff309e23e3acdbaff34f9a79e375998f9⟩
private def x20 : Box := ⟨(66,⟨[73,127,283,6143,16381,131071,1048573,3135487,49217527,519962623],[],748288839368304297364796840045506472648295855508003,170,519962624⟩),u 103 0x1a33d59c413b2b50998db5ab2964529a5914a64c48dd9d5134d3367beaab386a7528c72e5da9dcfd506939720911112d68939720bc07c07dd3⟩
private def x21 : Box := ⟨(66,⟨[73,127,283,3967,6143,16381,1048573,3135487,67108351,196870111],[],11692013141558544091886897002271608379848940953771,164,196870112⟩),u 114 0x9598ff290a905218a734fcd42f4e34e07e34ce96a524f5c7af9e4d276de8f7d4f253ff59a3398c8bcf90a5441df0bc0d09433c7cd817d61194e9⟩
private def x22 : Box := ⟨(65,⟨[73,127,283,16381,131071,1048573,6152191,100335583,100646911,519962623],[],49039857397226393813385240348318163859783245826511787307,186,519962624⟩),u 116 0x1367220c7fb5f59b31ae296e42352e56349d6d5e864cb5d125ae3946b75d528b69f8b4c3cd21a4496a5752ada5b9fb306bfb304d4b65dc4effc675e31⟩
private def x23 : Box := ⟨(66,⟨[127,283,3967,6143,131071,1048573,6152191,100335583,153064063],[],2923003295564610928702639699009722938946761288689,162,153064064⟩),u 78 0x159732e54351fb502f1265d19d27d3f23294a0da158438dba15888e37e38d7ea1bb38d7f84ff99⟩
private def x24 : Box := ⟨(66,⟨[127,283,3967,131071,1048573,3135487,6152191,100646911,153064063],[],1496577687375219140754921483706848213835791529521617,171,153064064⟩),u 75 0x290e97bd4c7fd929762d12d7a903bb94a8783c2a64f9d62183f7d74ea9776c5bdd89feb6246⟩
private def x25 : Box := ⟨(67,⟨[73,127,283,3967,6143,16381,1048573,3135487,6152191,67108351],[],365375412529625692826524290197115643572889720651,159,67108352⟩),u 119 0xd1990e9bbb8b33c2ff8d5055d5ef91d697d5cbd7610388c8a1fbe0bc134dbd721ff4b801c1994bfcaf67df5343fc58608eb1e8c8b9e33f7f635ff2fcd4b19⟩
private def x26 : Box := ⟨(67,⟨[73,127,283,3967,6143,16381,131071,1048573,6152191,100335583],[],22835963395790715998991152393438777440467808939,155,100335584⟩),u 94 0x3111f3d07a1577b1d7a8fd56a2f77bea203c19d01edbc8d611fa45b1a7007067b651e74d94d469b29e88c1bba4e604d2aa8523065c66f6⟩
private def x27 : Box := ⟨(67,⟨[73,127,283,3967,6143,16381,131071,1048573,3135487,49217527],[],5708990789851568134054414646763031228488493987,153,49217528⟩),u 89 0x1ab32a72cb9e4e151cced22086b9104300706789d7f0628411e1ced470f306b60eddc71d02975ac6b8dd84c766d547cf83022a7e6b1⟩
private def x28 : Box := ⟨(67,⟨[73,127,283,3967,16381,131071,1048573,3135487,6152191,100646911],[],11692013259005302416175669688030803697740725569867,164,100646912⟩),u 82 0xa007067b4a52be4712384e4ad6d0e13163cfd581e7560521adcbfe78d85f34bc35de7f0856aef842b5c69⟩
private def x29 : Box := ⟨(67,⟨[127,751,3967,6143,16381,131071,1048573,3135487,21154813],[],89202984753211393526365047604121565719588917,147,21154814⟩),u 130 0xcd9d18e94b56baaeca7ff489dcd776303d4bdd7cfbaf90745ab7c318f7cdfa3a1a53f1a168571cbbe3e8d7cef7637c507b188c2a3435eeafe442a39eaabebfbebbfefe⟩
private def x30 : Box := ⟨(67,⟨[73,283,751,16381,131071,1048573,3135487,16121887,25161727],[],11417982505602076110578852476042681827858817637,154,25161728⟩),u 68 0xa6194abedd5eb681db6c1d3d5d3dcbf712efba47446e110be01bc03ebe3d4238fd2⟩
private def x31 : Box := ⟨(68,⟨[73,283,751,6143,16381,131071,1048573,3135487,16121887],[],2787593495943802011176970911429497445407333,142,16121888⟩),u 128 0xc99807067b653a2d0d078dbdec0e3ebb7e59fabbf667ec63ef7d89f7d6ee83d4b88eb919334a3fa08dafcffc607adfff60f00b54bbbef02d37f716fe18e7272c69f1⟩
private def x32 : Box := ⟨(66,⟨[73,751,1531,3967,16381,1048573,4600447,33554167,100646911],[],22835963302415931558848124576817751547284362829,155,100646912⟩),u 135 0xb49984b17fd14be75395f22deb013865bbeb5396773e1adeb7f6bc6bbc7d7ef53576b01ca88c1366de9fa4c4b8d9e7d7320fc04c7e0271d88f2febf3cbfaca6edc4c8cf1baf9⟩
private def x33 : Box := ⟨(67,⟨[73,751,1531,3967,6143,1048573,4194271,4600447,33548287],[],356811930143570201988743279270022694631199127,149,33548288⟩),u 122 0xa5dee108760a85c4d378d61c2856e0f7d37bb6404d1ed766362e6496833b83df44a36ed903a75e36eeee5f5fd5f7ff7a017fec09daceaa208df9fd3⟩
private def x34 : Box := ⟨(66,⟨[73,283,1531,6143,16381,1048573,6152191,16121887,33554167],[],2854495420608183173402521605274696767794392753,152,33554168⟩),u 105 0x213321d7dfb1b7d9f4fb3e907e57763d955d3bba5fd7da5a20e56269b42f1577fb90ffeffffbead97a95d82f0d6511f1ad3eff6⟩
private def x35 : Box := ⟨(66,⟨[73,283,1531,6143,16381,1048573,4194271,6152191,32243773],[],713623854287717111201422216560564818696934331,150,32243774⟩),u 77 0xc447a9210ffd1328d28fbb1e777486dbd7eeed4775024047f95dbba8121d3fe57f427e90cc53⟩
private def x36 : Box := ⟨(66,⟨[73,283,1531,6143,1048573,4194271,6152191,16121887,33548287],[],730750827671877825086858749642909175424731689603,160,33548288⟩),u 50 0x2492b65dd21686922f790cd1fe3ff8fdfc75d4bca6086bdff6⟩
private def x37 : Box := ⟨(64,⟨[73,127,283,1531,1048573,6152191,25161727,33548287,33554167,519962623],[],98079714898249246853946113740907216428460157633915674597,187,519962624⟩),u 133 0x10b990ed239df70abc275d77bbea04a4cea5499d4b7eec9f8dd9e3dddbead6e6e328e924edade9c1fa2ed8dbd383f5334a0f75363857638552c80fef2984c4f8e477f99afe⟩
private def x38 : Box := ⟨(65,⟨[73,127,283,1531,3967,1048573,4194271,25161727,33548287,49217527],[],748288849007597045922504037450364247852956638745093,170,49217528⟩),u 118 0x11eec8d9b8f6418575c3a676681d6e7de35f51bbdd4af6891126cd188c838e8d63e3c3fe589dfad7b566f9bded14b4fdc8a7604dd8f3b7e0cd3edc9447275d7a9⟩
private def x39 : Box := ⟨(65,⟨[73,127,283,1531,3967,1048573,6152191,25161727,33548287,33554167],[],748288841910382397370136032278187287265264536781413,170,33554168⟩),u 87 0x3366107191ab0aeaf42eab656f70cf45a5ec7aad96370adebc3332ffe2377fffe638f178dc4cf201c19978928d319⟩
private def x40 : Box := ⟨(63,⟨[73,127,283,1531,16381,1048573,25161727,33554167,98435053,519962623],[],766247772129824655269006542256048060747551383828578813,180,519962624⟩),u 127 0x29cf0d47c7b534446d1d0de325578ecdaceba19671c6eb1732a8da650bcd1c7e3ae9dfb40517352f4634bae8bb95d18d2fbe6363a453dbb8f3e6cf1e77cd4f261ffede66⟩
private def x41 : Box := ⟨(65,⟨[73,127,283,1531,3967,16381,1048573,25161727,33554167,49217527],[],2923003316451194229881555289632870591091564312743,162,49217528⟩),u 114 0x189a944674dc33d7ad9dfb5da6c7fd68c2403833c3cfc8a3d4ba1b7d75f25287ad614c647275987d074edd54cedd94a0e98e9f0afc0effa9dfff52e7f1⟩
private def x42 : Box := ⟨(65,⟨[127,283,1531,3967,16381,1048573,6152191,25161727,33554167,38273023],[],191561944233951634226359963130134670724336465817578569,178,38273024⟩),u 91 0x1632e60d2c4f997247bd5f1b7abfe51f4d4cd3faad91a4a34493debaaeb26659eb4cd3faada361e9e936fa9bfa31fefe⟩
private def x43 : Box := ⟨(66,⟨[73,127,283,1531,3967,1048573,4194271,6152191,25161727,33548287],[],93536108026412978399971539339345389547157238442269,167,33548288⟩),u 118 0x13e603c19ea370253a7773a2fef75b9a597057a153616ff2bd7f3762ba0f9704da204589699b93cf37f4770d626a54d9cdebaaee87fdeff57d6ddafa33201c19a9⟩
private def x44 : Box := ⟨(66,⟨[73,127,283,1531,3967,16381,1048573,6152191,25161727,33554167],[],365375421980084230569513082582994057273097084719,159,33554168⟩),u 108 0x27ce9b1f1c4bc5704d2473eafc2fd393d87add8f79a17dffffaf3efec6f5d6bbaf91843b0bb79a4ce890fb520f5ba7bf8fb5fd101e0cc03833ee29⟩
private def x45 : Box := ⟨(65,⟨[73,127,1531,3967,1048573,6152191,27815503,33548287,33554167],[],2923003299795657175829102089392235090911910787279,162,33554168⟩),u 133 0x29099a9311207b0bc15224b868f60ef958afaf37b623377b7e337faf6304d086474f1d4f89bd261e68ecbd5da9bfe770907f75119f70585983fbe4c67dc15d84fddd6dc9ff4cc⟩
private def x46 : Box := ⟨(65,⟨[73,127,1531,3967,16381,1048573,27815503,33554167,49217527],[],11417981748181329184223972090297796798667187669,154,49217528⟩),u 115 0x6261d168deba77aef79635f816911fd4dbeffa908a88f63e77ef3bfe9fc6db30fa73616f1a7dccfefc6b77d7a8deebe77c61d8296d9bb7dd39⟩
private def x47 : Box := ⟨(66,⟨[73,127,1531,3967,1048573,4194271,6152191,27815503,33548287],[],365375423363578980176199988799521062972422798327,159,33548288⟩),u 75 0xc400e0cf6c217e7785ee40cceccf545ae3c563c3a6afe6ef4eec8b5ee3ffdcbcf3a7e79e74e31f544ee2⟩
private def x48 : Box := ⟨(63,⟨[73,127,1531,1048573,33548287,33554167,35925151,100646911,196870111],[],3064991086939031372731507773471609288918285392333923199,182,196870112⟩),u 139 0x18928f7cfb5be7ee703ef70384c4b2678973a5c84c82227c6c4cee625dada70958c2320888ffd3b17fdafc4d0bd745dfd72cefca5417d4a7c6a5a6dedebaddffa1109ef31⟩
private def x49 : Box := ⟨(61,⟨[73,127,283,1531,1048573,33548287,98435053,100646911,519962623,1073733343],[],200867255790005292548713330857306850428361621623531141857447,198,1073733344⟩),u 112 0x2183f3ef33f1147a96ca0cc44b8f12c99d2ab116509dd5bbca7732fff343928ba9ea6f7e34d9ebeabdc58d1c922ea7e9b9fc69b3d7d57b8d94489⟩
private def x50 : Box := ⟨(62,⟨[73,127,283,1531,1048573,33548287,33554167,98435053,100646911,519962623],[],6277101749283718124289805852394328811969535147747363065343,193,519962624⟩),u 125 0x4f9a35c2787b4ef19309a84b2674da604d4a892ebfc5d43aeaefac309a3ad44975fe2ea1f7577d56e201c1994b279ff5e67fe35195eaea32bd6d94b29f99f77678f99⟩
private def x51 : Box := ⟨(63,⟨[73,127,283,1531,3967,1048573,33548287,33554167,98435053,100646911],[],47890485850188715966719899819507415626455799941438847,176,100646912⟩),u 95 0x23e68e9b78f42d5d7a80a9a685e8b7d58b54f0fb5a58f69a975c27fefbc6fe33a30900e0cdc61fd6a7c274ddd85efc95c9⟩
private def x52 : Box := ⟨(65,⟨[73,127,283,1531,3967,6143,1048573,33548287,33554167,49217527],[],1461501672745789219669742841074961884906139774349,161,49217528⟩),u 138 0x8d9a364cd1152d14ab5f0aef8452839d363a7763a7e6b614a76152ddb10b879fd4d4bcddd92763480706747997521b6418b6ca048a17fbfe157fb0bcc7df9e7fee487cb3edbd18a653ffc7e⟩
private def x53 : Box := ⟨(65,⟨[127,283,1531,3967,6143,1048573,6152191,33548287,33554167,38273023],[],95780973068571121359834667134771254084303080613289667,177,38273024⟩),u 135 0x49eecde4ac99dc912a9c4d9d267a61364702eab6e7df1fe902589e9ce84677faafd5267fdb7af6942049c1dbd40d326fe63bf55fa4fa761ffec5af94ffbfbdd83e04fe04e⟩
private def x54 : Box := ⟨(65,⟨[73,127,1531,6143,1048573,6152191,33548287,33554167,35925151],[],5846006647034710880418871888946536756534244255647,163,35925152⟩),u 68 0x311c7bba65d586a6df9a6eea3da9ec99d14cc9a890d4486a85f680706777e78fdb0290564fe⟩
private def x55 : Box := ⟨(66,⟨[73,127,283,1531,3967,6143,1048573,6152191,33548287,33554167],[],182687712805066165253471895879201952460199574117,158,33554168⟩),u 86 0xa3302e0cd1f8e9f4741fbbedf4741fbbe98a61c4409859b1eddc47ab07cefeb1d7f47ff63177febb607e005203c198070671d1⟩
private def x56 : Box := ⟨(66,⟨[73,127,1531,6143,1048573,4194271,6152191,33548287,35925151],[],730750852657582703189304094973470200239679357511,160,35925152⟩),u 75 0x313eed81586a8d9933dc7c36ef4de47b11933df96db93bfc778d422eef569c7cfda9bfb1b4cf9⟩
private def x57 : Box := ⟨(64,⟨[73,127,1531,6143,16381,1048573,33554167,49217527,71850301],[],45671926727722918322966894633279445303982713967,156,71850302⟩),u 73 0x84cc87b6a34d7a69e3d867197a5d4ba28bebf4e22773cd8114290d268cd1dbbdffdfdfe999fdcc⟩
private def x58 : Box := ⟨(65,⟨[73,127,1531,6143,16381,1048573,33554167,35925151,49217527],[],22835963681688427817626713320263664556420158917,155,49217528⟩),u 95 0x4390789615eaf8a96d85c05f8128c7db1fabba97f5ea3efa601c19c937a5d0fe1cbb83b932c6e5283ebf583d6a87f8b79⟩
private def x59 : Box := ⟨(66,⟨[127,283,1531,6143,16381,1048573,6152191,33554167,37067647],[],11417982082630408320190686124714046057533614007,154,37067648⟩),u 98 0x4a6cde014ae4c3114243c27ac2c4cf158c3b6da9b01aeb6fd9c6138d633a726fea6fe8cec3cf86e31f51326fe9eb1a4aae67f1d3⟩
private def x60 : Box := ⟨(66,⟨[73,127,1531,6143,16381,1048573,6152191,33554167,35925151],[],2854495518208592854000013187344952027171684061,152,35925152⟩),u 76 0x9b32a7b4fc29da2f9e53b4e2cb9fc27af4f3fde9bc01c19ffd180a4abc2947d797509afd7ffa1dac2d2⟩
private def x61 : Box := ⟨(67,⟨[73,283,1531,6143,16381,1048573,4194271,6152191,16121887],[],356811938209930976587503057247021143065591689,149,16121888⟩),u 134 0x51984bffade1e847efc22117f6fb76fe9683a1f0d77bff31b06f205c1980f06601c19ecf0e5fddda184b6bf7d594b32317a94b32315943c4dea882ebeaf616eedbf6badf8cce90e9⟩
private def x62 : Box := ⟨(67,⟨[73,127,283,1531,3967,6143,16381,1048573,6152191,33554167],[],89202987427041769763598455157999786494330671,147,33554168⟩),u 110 0x6200f06601c19eec2672c6a43a7cff03b5364f82b0bf2e8430d1d9da8e6ca151322628631997f78e95fc5edafe9febfeaa1d8bb7d76ebbf5f99bd2a49ee6⟩
private def x63 : Box := ⟨(67,⟨[73,127,283,1531,3967,6143,1048573,4194271,6152191,33548287],[],22835964781203409698826521969720072393607438621,155,33548288⟩),u 74 0x26cc0783300e0ce4dd71cf56a1339b56ad7bb0a4d865bd38be884f13b54677b187ad4bcec7eba62ebf192ce⟩
private def x64 : Box := ⟨(67,⟨[73,127,283,1531,3967,16381,1048573,4194271,6152191,25161727],[],45671929108650793382384435483034255256370697047,156,25161728⟩),u 71 0x136603c198070668ed23a79eb56bec6fe661efc7f00d04d170ea10931f0afe74667a0cddd4984ff4ebe39c⟩
private def x65 : Box := ⟨(68,⟨[73,751,1531,3967,6143,16381,1048573,4194271,4600447],[],174224580458663164494139556446570334895301,138,4600448⟩),u 136 0x33e7b868e76cb37289fa2d966e70b32af1fd4cdb9d5a84546549c8353fbeccfb6c8ff89bfff0aefe01e0cd1d778d689dc00e0cf7fbb1bfbbbf83968899431886be794e6bbf777656beefb4ba⟩
private def x66 : Box := ⟨(68,⟨[73,127,283,1531,3967,6143,16381,1048573,4194271,6152191],[],11150373760689869330033967349390581578120023,144,6152192⟩),u 129 0x2567bf77a73b8e02f06609c1982e607c1990f4a8205df3e7c9742b0b96966f98ec6fbcd7c81706791641e78c78527397d87aeae3203c19807067216c98e843a31fe6c088bb75d1c54bad859a71de32e6babd3f1⟩
private def x67 : Box := ⟨(69,⟨[73,751,1531,3967,6143,16381,131071,1048573,4600447],[],5444519437417715649134585200386055256101,133,4600448⟩),u 125 0x9874f18afdbbf823bcb4b4edc55f3ef4b71b8ea69ff726f85d2cb9fef14e814aff4e67dd47deb7ee49bb661617fe3752efd8c7d421f6f486fcb0a53ff72bfc5c⟩
private def x68 : Box := ⟨(69,⟨[73,127,283,751,1531,3967,6143,16381,1048573,4194271],[],1361129830702280190399730677963724917703,131,4194272⟩),u 115 0xc9980f06601c199423266b0e9ba58ae3fdf8ff78e468d1f99c6cb0b342896dba25befc2dddcb8df8de395965dbbfa7e5556152b45deb7d7f16b7bfd657cc9⟩
private def x69 : Box := ⟨(69,⟨[73,127,283,751,3967,6143,16381,131071,1048573,3135487],[],87112302151599930420617545447154150036731,137,3135488⟩),u 116 0x33e6d3982f06612c0a43239d7733c2f508a3281410505f85479d1585340f5aff5361027067a36f5f01f06605c19ec432f8fc1a7a01e0cecdeffbb1bdfe9a601c19e1b1d6bf5c6b71b9ac653⟩
private def x70 : Box := ⟨(69,⟨[73,127,283,751,1531,6143,16381,131071,1048573,2031103],[],21778071761287363279672781867347192199527,135,2031104⟩),u 99 0x1467499d94c10137d501a5870e6109a57cd6b318807066cb9d8450da91aa1440a666cbaf9b285b3474c2a7d8fbcf63ebbf19dfd3d5f49913b2⟩
private def x71 : Box := ⟨(65,⟨[73,127,283,751,1531,16381,524287,1572607,16248823,33554167,2147483647],[],12259964331089761772638127563478544829578067694385074723,184,2147483648⟩),u 121 0x33e711994293f16d818703936ad7b020aa519b267aba4db133aba5392ddffa0147c7849f068751f4dfe8ea3c35764ac15ead369d2c0e9c68d550f2979b2a016⟩
private def x72 : Box := ⟨(66,⟨[73,127,283,751,1531,524287,1572607,4194271,16248823,33548287],[],1461501638500060175198076072063961802497429970759,161,33548288⟩),u 139 0x11f3f1d5cffceeccf9e21562ac5c1c984927a7e3953337acaa93d6f5ae16ed9df00c9d11b3b9d8bf84b85b35528eab5af1d9a556f1ddca7f32aad3c3dd0eff4e877727667794aa7ae9f8f9⟩
private def x73 : Box := ⟨(67,⟨[73,127,283,751,1531,16381,1572607,2031103,4194271,16777183],[],2854495478314064514513355454318624586221201933,152,16777184⟩),u 133 0x326643a7d5daadafdd48de7b09ef99948ce9bb85a5d12f951a1f5a9c6acf2bee5b5e08e0efea3b118c27e6de9a727c5ddc7564767ff144699b75ac66fc7664e9281056550db176⟩
private def x74 : Box := ⟨(65,⟨[73,127,283,1531,16381,131071,1572607,16248823,16777183,49217527],[],46768053636830085905810403758871001921023983505581,166,49217528⟩),u 84 0x8c1efb4fb938868d984c7f74e4fc69c5fc6d5f117e1ef1f1ffb95c5f3dd749c68ccfeee8b7c5f237e647b33b69⟩
private def x75 : Box := ⟨(65,⟨[127,283,1531,16381,131071,1572607,6152191,16248823,16777183,38273023],[],3064991145335394998338451513705319231622579234825903523,182,38273024⟩),u 82 0x8f0c87b6deaad2edf17a98d9bfae26f44d8fd7bf7e64a6085b5e3e7d81d68fdf1fe9c6ecdd55ebaf6⟩
private def x76 : Box := ⟨(68,⟨[73,127,283,751,1531,16381,524287,1572607,2031103,4194271],[],89202989014237130400298047120207768398077037,147,4194272⟩),u 142 0x864302e0cc9b392c43c51f4c75fa9ba476adbb00f066c654ed277aba21eef5b67add3ba7edd108a74640b6c64ff7efac9807067674f43d13c1d6d91b4b4a60acaafc745dfe2afbb186e3166efe8dde⟩
private def x77 : Box := ⟨(68,⟨[73,127,283,1531,16381,131071,524287,1572607,2031103,6152191],[],22835966920362943499435922744490272117813393917,155,6152192⟩),u 139 0x2426cfefa8b5fc335f9a68f326ce93119933c4095fd6a132850931de7fc3a0e4cad29dc4abb91462bb5f7ea69873ce0614f1c68ff101e0cc03833e5fff913e35df14f7deec6f6f163aefb1a3bef6d3d1⟩
private def x78 : Box := ⟨(68,⟨[73,127,283,751,16381,131071,524287,1572607,2031103,3135487],[],5708990837284613003239410855231780441559646249,153,3135488⟩),u 116 0xc427ce982e1688813439dfa4e93b67ab09b30f5d773b8a65973e35ec3097514fc6c99ee1c6b3d2abd6f4634fc33a7870baafa59cb287d88c46f7513afdf9⟩
private def x79 : Box := ⟨(64,⟨[73,127,283,3967,16381,1572607,6152191,16777183,33554167,100335583],[],23945242913348741318353972664661718990109527027771937,175,100335584⟩),u 87 0x87b20fefa762041b0dd1487250fa082d099c9369a42d7b5bb6ffafc55431619abadf38e35d85fce38d3c6b9⟩
private def x80 : Box := ⟨(65,⟨[73,127,283,3967,16381,1572607,3135487,6152191,16777183,33554167],[],748288848500009262616849923405559713458201070817793,170,33554168⟩),u 110 0x9b3c01c19d989e46078bd477886b2eada24bcafdeeca82296ec8ab5eefa7479e1fbe1da133be820696f826aee528909d4253ff8c356f53726b7efdda⟩
private def x81 : Box := ⟨(65,⟨[73,127,283,3967,1572607,3135487,4194271,6152191,16777183,33548287],[],191561945215001749937240986040165254181249193736822643,178,33548288⟩),u 68 0x62754d4c1f8fbc9edf3780ed61b0b8bd3b5b9f1929ef87c5d31c422fe30d7ff726fcc⟩
private def x82 : Box := ⟨(65,⟨[73,127,283,3967,16381,1572607,3135487,4194271,16777183,49217527],[],748288855597223973669142686408473417415975211178273,170,49217528⟩),u 66 0x217f432504930e677ac3ba5ab4e7df4ebfbaac049ffc4dffe697c3f856d1bfc6⟩
private def x83 : Box := ⟨(64,⟨[73,127,524287,1572607,3135487,6152191,33548287,33554167,35925151],[],1532495564733745217015761346888493593961276450579672689,181,35925152⟩),u 75 0x2347e58631b11f4946fa6113ad4a3cdca0b40aba168b3c7f1a0475fa2ee45d4ae67cbebfbbe16⟩
private def x84 : Box := ⟨(65,⟨[73,127,283,3967,524287,1572607,3135487,6152191,33548287,33554167],[],47890487730992449804320423022277153593318524431093579,176,33554168⟩),u 115 0x8601c19eef1ba75b242b2d81376baff14f056f7ffbe2645231c26651936a6cc993346cefc5f535aebdef36afd7d5717548d77a27cd6b7a14effc6bbe1eb6⟩
private def x85 : Box := ⟨(66,⟨[73,127,283,3967,16381,524287,1572607,3135487,6152191,33554167],[],23384027909424624877108415387287048456815417988577,165,33554168⟩),u 117 0x8e4f1cf2e526a8a3a62a5e6853294c9a8cc66cb5fb461af76cf8767431796909e30db408c14b64088a630a430c52de1a3d3fd3fbbc6e37af0df5911c⟩
private def x86 : Box := ⟨(66,⟨[73,127,283,3967,16381,1572607,3135487,4194271,6152191,16777183],[],93536108850116361104277681668931323639357295429209,167,16777184⟩),u 105 0x91981706603c199366036317f05cdea70c88282193ddd957b7d7fc294c5fe178ea4a77605485bfece196326725ea1e67eb5817c36bfe9c99f007067fc8e⟩
private def x87 : Box := ⟨(66,⟨[73,283,16381,524287,1572607,3135487,4194271,6152191,16121887],[],93536108623504898098505264249942338659610483488743,167,16121888⟩),u 85 0xc4c42c77f5b71af7c8d91eca77d79d894d0dabdff531dbc24eefffff5bed465ddebad9e175a381e8e⟩
private def x88 : Box := ⟨(67,⟨[73,127,283,3967,16381,524287,1572607,3135487,4194271,6152191],[],2923003575791058404398308875164501506415452364601,162,6152192⟩),u 75 0x19f3f61d80f83302e0cf10078332d7df54a17c4ba22253d8d7ceddaee36eba26d853fffc67003833df0b5d7aeeff9f1⟩
private def x89 : Box := ⟨(65,⟨[73,3967,131071,1572607,3135487,4600447,6152191,16777183,33548287],[],766247796989728705786992800690835605202678692947487081,180,33548288⟩),u 71 0x189636f1bca3b35397f84ca17137be2fb529bfcfa84f8b1ced87f1a46daa7337cb2631fbcc⟩
private def x90 : Box := ⟨(68,⟨[73,127,283,751,3967,16381,524287,1572607,3135487,4194271],[],356812017932974587704304038227769689094178761,149,4194272⟩),u 135 0xc447bb6072e9ec6679d924dfac48721ac07b2f16d511226d54efbbafebb950149c00e0cf7c787c6db74bf5a2857beee81ba91bf9d8fc74b5bf273b5d97275d460cae86fd8fb70c35e⟩
private def x91 : Box := ⟨(69,⟨[73,127,283,751,3967,16381,131071,524287,1572607,3135487],[],11150378218883069831441705744467155536507561,144,3135488⟩),u 129 0x38c07833f22300e0ce88fac309daf5f8dd3da78370cee15bddeae964dfc2a7f897e1b77a0bfe36ffc64fefee46cf5f37efbffdc8f9630b617785389d8468fb0ffe7f8ff1⟩
private def x92 : Box := ⟨(65,⟨[127,6143,16381,524287,3135487,4194271,6152191,10577407,16248823],[],23945244992591016598574230452597779390179699263127813,175,16248824⟩),u 84 0x297365cc60f0b03de7a22e16808044d9cee9d9bff51e79073929d2fe2f9e15dadb01ef73f52e15f0acbc2ade⟩
private def x93 : Box := ⟨(66,⟨[73,127,283,6143,16381,524287,3135487,4194271,6152191,16248823],[],46768061047659205314681095935914872560139021508481,166,16248824⟩),u 106 0x91933c3a158f405e67ffdcfaffc5ddf17777b087e17ddba72032c7ef0a7ecedbbb7c2def5ffbb9614a5da25f2baffdd3dbd9723731c⟩
private def x94 : Box := ⟨(67,⟨[73,751,6143,16381,524287,2031103,3135487,4194271,4600447],[],91343869847217213981868748664407961183650677867,157,4600448⟩),u 87 0x28136c64b64efc212bbe1ca88e4d1a68b4ea511ef2146937e627775548ec9d94aadad13cde6efeffceddfdff9⟩
private def x95 : Box := ⟨(69,⟨[73,283,751,1531,16381,131071,524287,2031103,3120643],[],43556171103634201316109538286171506662119,136,3120644⟩),u 116 0x16812a14af167ff859caf69d3127c977fd3aee52c68f77c3384e9bc2e81a6b056fb31dbb0efa6577d8c8a7ff4c3b490207b6b08be3dac0e35f99eeec4e⟩
private def x96 : Box := ⟨(70,⟨[73,127,283,751,1531,6143,16381,131071,524287,2031103],[],10889046265267242082153368231764366769613,134,2031104⟩),u 110 0x500f83363a01706740803c19c2670b9f9d11e05aa2f1fdcc34abb52e25bb51f6b4a0fcaa8d6d79b9965e2376a4a6f9bde5cc8cbb379bdebe3007066571391fe8cdbf376973e⟩
private def x97 : Box := ⟨(70,⟨[73,127,283,751,1531,3967,6143,16381,131071,1048573],[],42535317350733552227760938597287440103,126,1048574⟩),u 108 0x19b303e0cfc68c9f342f52d48b6ad59aa7746eb32432e90f1f647ce75f8ea5e041eb7c5a57f0ac699bdb5750d480b83301e0cc03833f3d96b5fed8e8868e8c9dd7f9⟩
private def x98 : Box := ⟨(68,⟨[73,127,751,16381,131071,579583,1572607,2031103,3135487],[],22300749516288575134838566736431508780553227,145,3135488⟩),u 120 0xb46cc3154face2322ae0f99d3182723b28f3df05ffd68efca273ea23c54a64b48cedeb8df6c9cd03904395888c8e81bdafd8738657b2947086e37bf7616⟩
private def x99 : Box := ⟨(68,⟨[73,127,751,1531,16381,579583,1572607,2031103,4194271],[],348449239245393201707172907192406229635351,139,4194272⟩),u 106 0x6c94f352d47e8b118b481e9eb0b64ce14acd402e5436ddecfeb397a44761fc6c5de3022e0f520eff0bf727cdb7fb9c31919bf7e35f9⟩
private def x100 : Box := ⟨(64,⟨[73,127,3967,16381,1572607,3135487,4636663,33554167,49217527],[],5846006661573756772001547589719532431300054943907,163,49217528⟩),u 107 0x259449344f266081377619d0579d152bff530efe13698f7aae853e555df9ff8d1a49725c6c2c0e4d8afa25416b18a5f710dd56ae838a94fcc⟩
private def x101 : Box := ⟨(65,⟨[73,127,3967,1572607,3135487,4194271,4636663,6152191,33548287],[],187072216970309761428184218597995146977284571989681,168,33548288⟩),u 127 0xc44643d5f5ab37152e5ca8c62b3861388da72bcbebcdac6829f35bfc470b3a04212725dd3e1683d43ad07333c4ee2539fc74eea350f31d965509df5b4e47cddf711bf4d6⟩
private def x102 : Box := ⟨(69,⟨[73,127,751,3967,16381,131071,579583,1572607,3135487],[],43556172843581432138057299035757317739403,136,3135488⟩),u 88 0x2a33c26ce83d6fad9fb448c03c19e25d872ba1dd99f2bb5fad88807067c3f742b5ae33c5b6d361fafe6f77df5fd0d5fc6⟩
private def x103 : Box := ⟨(70,⟨[73,127,751,1531,6143,16381,131071,579583,2031103],[],42535344714005932160094412318990412599,126,2031104⟩),u 89 0xddd0974d11f17fcf9b8bf7d6afad0dd6aa46b186d2cf3a5d4bfeb5ee1c6f31c73f1d8ca881f19affc2bbfdc⟩
private def x104 : Box := ⟨(71,⟨[73,127,283,751,1531,3967,6143,16381,131071,524287],[],21267678957844653540417404619760417357,125,524288⟩),u 94 0x52660bc19e190c1383303e0ce94b2d7d120c5c2a76609fa7d9ebd54ce3dfd4bdb2a14bc6b77d6840fccef3300b833bbab1dab403c19945d6b5135f201c19ffc2⟩
private def x105 : Box := ⟨(72,⟨[127,283,751,1531,3967,6143,16381,149503],[],633828029858730660030501697051,100,149504⟩),u 134 0x5971374bb847ccf728134dcf0148b24426caa15a8c4bfc63bb865db76b2b9b6f6352e1b76d63c3a6be823056d2f49ea5f423a613015ab5eafb9fcee8cfe0f03c70b5c6bc4c⟩
private def x106 : Box := ⟨(72,⟨[73,127,283,751,1531,6143,16381,126943],[],9903551194048710215744974189,94,126944⟩),u 100 0x1900783363c32d812ec2f10785bc77a7616dc7b801c19f95e245d9766ec550dd3fffa53d8eac2876b0ac5e34df9ddb0ceee7b9aeede8f9⟩
private def x107 : Box := ⟨(72,⟨[73,127,283,751,3967,6143,16381,195967],[],39614314691241266797961424937,96,195968⟩),u 86 0xffed7e207ae83372074203ff3f5a101a153edc0f0b8416e830375aed4ffca1d825f8b6315f1ab086⟩
private def x108 : Box := ⟨(68,⟨[283,751,1531,6143,8191,126943,131071,524287,4746493],[],174224582427976791732848808637678820057989,138,4746494⟩),u 129 0xa3386ce2022edb808edee0e8ec7daf7e61770f148e3c109b3d3d354dc0e4c6c99eac1ffad7e631acd94deba2df1acaaf39763d7de2dd86f48cb3ce3af30ef546e9f1dcfa7e⟩
private def x109 : Box := ⟨(68,⟨[283,1531,6143,8191,126943,131071,524287,2373247,6152191],[],713623923977519322496917193800404669606237671,150,6152192⟩),u 115 0x3267099f44b03b0db6102ef586d5c3b16428677d6ac887ed6b13d83d8d651a61c2cef5992efb6ec2adf1f85623ac9fef33e62d97c7389b047e4eb93f1f1⟩
private def x110 : Box := ⟨(67,⟨[283,751,6143,8191,18541,126943,3135487,4194271,16777183],[],1427247800787923009648028786951459247146686449,151,16777184⟩),u 104 0x2158c2486d6d0a91bccef18bb852cd854dfbffe2c814fd517458e80f29a853b777b09fe3e2976e9821cdafdf8fbf7c7eaefdfbf1⟩
private def x111 : Box := ⟨(68,⟨[283,751,6143,8191,18541,126943,524287,3135487,4194271],[],44601496433084016009084246659550635783658961,146,4194272⟩),u 113 0xcb9c9b5c90e860d211acd664b65d46baf830664ba14ac63416d8d3fcc2ec8148294c90a822f8d056156be43a306bb0a25d0ddd46888fb1100e0cefdfbbfd6⟩
private def x112 : Box := ⟨(69,⟨[283,751,6143,8191,18541,126943,131071,524287,3135487],[],1393797095843533968674575699546825034147761,141,3135488⟩),u 102 0x30b300e0cca8d1ebcc7abbb88eec0ac361660261d7046c2a53548560edb31399fffc6ee79974f0a0fdd85dc8d8c30b4db57e052de35d4294cbf731⟩
private def x113 : Box := ⟨(68,⟨[751,1531,6143,8191,126943,131071,2373247,4636663],[],2722259582230869649140393551168937496093,132,4636664⟩),u 123 0x6e2277be054d423ad23266b6091b3d5fad3e02b0be93845a209c440bd42dbeaf77edbd617b617091d3d7cf2878ff61b95585b4d7b69cf9f75dfff13fdc⟩
private def x114 : Box := ⟨(68,⟨[751,1531,6143,8191,126943,131071,579583,4746493],[],680564898954064445921139037998317793247,130,4746494⟩),u 102 0x3a39364fee3a38c13fbcdbd22ecd0ffd0f7204f9f592960dfffc4dfd5d443c0f7b0da52e89d742a1ff416973f1eec29⟩
private def x115 : Box := ⟨(68,⟨[751,6143,8191,18541,126943,579583,3135487,4194271],[],174224627146000512117972251419158286921603,138,4194272⟩),u 115 0xdb19335448a132d882b08bfa7fb9689fa7689a8d20ee34eda2afd169f85bf85f8d5bc5d2d960520a5e6d81a784b620ac2997c09f77c7bbde36⟩
private def x116 : Box := ⟨(69,⟨[751,1531,8191,18541,126943,131071,579583,1572607],[],680564896339892145178987379262411252911,130,1572608⟩),u 109 0xe3de8aa45bd2d24941b7a13751d689e3cca3a1a0a5fed26e1c6c3a27e6b5db875d32e8e147cc7ddcfde14aa0d5dadbb3777637fc6⟩
private def x117 : Box := ⟨(69,⟨[283,751,1531,18541,126943,131071,1048447,1572607],[],42535338840891040553765155672606334987,126,1572608⟩),u 136 0x5296336ed942e286f71862f13a1faa653bffffd5fd1b7a94ffe14aba13bf6370c3b8720efe2ae92d3a3678268c08daaeffa06b6186fe6a20d7f7bae87fdb354199bbb8cc⟩
private def x118 : Box := ⟨(70,⟨[751,1531,6143,8191,18541,126943,131071,579583],[],2658458316805125150679425610345745839,122,579584⟩),u 131 0x8c0f83347ebe09df18fb0c2275955f8bd4a28eb32169f053a14f9763f5d31f8577f8c05c1980f067a01c19fda1687b6907333bb5137beef5e6feffff58ffe3ffb286e83703ed2101c9⟩
private def x119 : Box := ⟨(70,⟨[283,751,1531,6143,8191,18541,126943,131071,524287],[],680565205257253659811306950405531621493,130,524288⟩),u 111 0x4725294c9edf5af53610b6fdfcfe37f1d6fc65f0e71387990dc6511e2bb43c291a4dfb585f463e563fc81706603c19807067ef70e133fbe2cd938699dcb38dc6⟩
private def x120 : Box := ⟨(69,⟨[751,6143,8191,18541,126943,195967,524287,579583],[],1361131500997839144086380515521317268131,131,579584⟩),u 102 0x187231a3a1ada6c0e4158ea425778c20ed7e332b3740ec3341f5d49766bbd83de675d3dfd7d0ece72ec67964e2743bf43f111bdff1⟩
private def x121 : Box := ⟨(67,⟨[751,1531,6143,126943,524221,524287,579583,2373247],[],87112325359199325506927885384371751928991,137,2373248⟩),u 90 0x92ec375a8575a8c5fef7cfc137efbb53ea117ffff5698f7fa997877d12974eb547c7f5b6ebb7f5114cfc314d311⟩
private def x122 : Box := ⟨(70,⟨[283,751,1531,6143,18541,126943,524221],[],633828156578265833513728837279,100,524222⟩),u 107 0x2f694897d6fcf1bddffc51f0fb12954fc69e1cbfe4fbffd6e3fa00e0ceed8f0ef53eff4cfa9cd776d8d0eaef6bc4c77431913c4dfbd026711⟩
private def x123 : Box := ⟨(71,⟨[283,751,1531,6143,8191,18541,126943,131071],[],1298077589673697154061243079468939,111,131072⟩),u 102 0x1201706603c19d003833bdddddfedf1de4d0a9dd53fc4b859f51dd90bedb0a89b67abbebff3fdb8c3aafd843f8843ec674ff4c381dfded43b5fd1⟩
private def x124 : Box := ⟨(66,⟨[6143,18541,131071,195967,524287,579583,1048447,2031103,6152191],[],2993155752123749482535949311931124999908700714403437,172,6152192⟩),u 72 0x9357e19542d9f58f77b42632b5fb86d0e867b89fbff7bb2ef3ff13ba1be347ffffddc⟩
private def x125 : Box := ⟨(66,⟨[751,3967,6143,18541,195967,524287,579583,2096893,4194271],[],45671929492934641338742508560285105272440334487,156,4194272⟩),u 87 0xa6840cac32c6f6f9f07defad0ccc15f9bad340e36ac6790d8f6096b6f4e8d6bff340a783b045d0ad1f37f79⟩
private def x126 : Box := ⟨(67,⟨[751,3967,6143,18541,131071,195967,524287,579583,2096893],[],1427248136939276545294836537625997231262364087,151,2096894⟩),u 81 0xa00706765c2ce40a90aec66b936bfa92eee82147876b1d3d2ddf8ec8d0ec9f97e6d9479ad5f6ac1ac4de9752f93⟩
private def x127 : Box := ⟨(66,⟨[751,6143,8191,18541,131071,195967,1048573,2031103,4636663],[],45671929831612621691471682481746254584330434799,156,4636664⟩),u 81 0xae3095fb12731e8fbeff5ff14d1d3618bb6bc7f8df99baf9f65b0a67c347934f7756783798ddd6b45c69⟩
private def x128 : Box := ⟨(68,⟨[751,3967,6143,8191,18541,131071,195967,579583,1048573],[],11150381388686412837266167981562931902829751,144,1048574⟩),u 124 0x231192c8d38520fd0821170038332eaf740733feff56dba1088d25fb850a913be33e7b8e42a45cad79e3e3eee41f6d7cd1fbfe2693b7fca13e1fef7f5bfb19d3⟩
private def x129 : Box := ⟨(68,⟨[751,3967,6143,18541,131071,195967,524287,579583,1048447],[],713624408794141463624865686214968488676022973,150,1048448⟩),u 117 0x189f232c46078d163c3a3ce713ccd84ec752e3dc6b131fe4c8c773e61ee9f7376f5a1ef1b7efe7a25a22b199301e0ce600706787eaa67fd92e44f0ffdcee5dfbe5936f1f7fa⟩
private def x130 : Box := ⟨(67,⟨[283,751,3967,18541,131071,195967,1048447,1048573,1572607],[],178406126428541110562065417734741827443922483,148,1572608⟩),u 95 0xa588bb4bd43abd43ed2eb577b7eaee72a8b1da7aed3ca2d1993ff57c71fd51b97e2ba3ec6d9fe3c46bb420f2c33fe93⟩
private def x131 : Box := ⟨(69,⟨[751,3967,6143,8191,18541,131071,195967,524287,579583],[],5575196011274592543591879070460220584107069,143,579584⟩),u 127 0x64cc0783300e0cf6976b4bc478cf8598b5b553a5f35739efcaa7bbab7f9e447ec8dc7b0f4f74b63f5373f8df743e3e3a7e485d436a4c49b879dc3fb55f1d77e57da1775b13d3⟩
private def x132 : Box := ⟨(70,⟨[283,751,3967,6143,8191,18541,131071,195967,524287],[],2722268374315170889823376077180045697169,132,524288⟩),u 120 0xa00f0674c300e0cf7746dfd084ceb9af51def3799cd7265dd77cb2a0837c295f0a5eef82e7ffaf9fef8667fbab1d933e252a0a5fcc9d0fd2d6360c17dfe3d391332f89⟩
private def x133 : Box := ⟨(66,⟨[751,1531,3967,18541,524221,524287,579583,1572607,4194271],[],22835968741087010891963087847785172180329267123,155,4194272⟩),u 92 0x166d36615252d2e475fa1ad1edaa7ddeb2b099840d69dff5768bf5a63dfe6ff9e326fc6bb5f793dbbdf2f7ddf92ca6e09⟩
private def x134 : Box := ⟨(65,⟨[751,6143,18541,524221,524287,579583,2031103,3135487,4194271],[],93536111558538741823729682170833720530202677425111,167,4194272⟩),u 123 0x23a51e6e321dcf5b17268f0feaee24bb7ebda7479eefb775eb2950ffeb0d9eb7a251078615882af1b0c4d880aaf38deedcb64cc2912098ca2f056357a77763f9e5a⟩
private def x135 : Box := ⟨(65,⟨[6143,18541,131071,524221,524287,579583,2031103,3135487,6152191],[],23945246375872641222338787181442251286368753825935751,175,6152192⟩),u 120 0x494d4c32639fff55409d492213c6930eb8da1684e6e8eac16e589feb7617fffdac74d0a99a2a85365fbcd77f29eed80cb4c15a5cf18d585fdf9bee271⟩
private def x136 : Box := ⟨(65,⟨[751,1531,6143,18541,524221,524287,2031103,4194271,4636663],[],365375473503241859056888196960373875655225643723,159,4636664⟩),u 84 0x8e4dafadc8dfa7a9ff213daf375763a2530b6ba88774cd8fc6b2409e1661a9774f4ebbfeff0feefca7fb97dc⟩
private def x137 : Box := ⟨(66,⟨[751,6143,18541,131071,524221,524287,579583,2031103,3135487],[],2923004183108156680762419302857003418142078833911,162,3135488⟩),u 79 0x147980f067649879d6fcd952b2e1b368bb7e6d0f1fffb99261d882d06b7125d4ac2e5dcac070a19fc489e2403833⟩
private def x138 : Box := ⟨(66,⟨[751,1531,3967,6143,524221,524287,579583,2373247,4194271],[],11417986819964296293649069845418261406243671009,154,4194272⟩),u 69 0x6ef8f76c2cecf5beab5467b5eefe992eecb28338227793742139aae5e82f3783e1a615a⟩
private def x139 : Box := ⟨(67,⟨[751,1531,6143,18541,131071,524221,524287,579583,2031103],[],1427248591475132213352268388506816399868831443,151,2031104⟩),u 113 0x23d93ea9f1a838df49faf180783328070665b027fbdf9de8b678fc5d1d3ff74c4c8368bb091222796fd7d3053627d7642cd357e5435eee7fbc97fe9f9⟩
private def x140 : Box := ⟨(67,⟨[751,1531,3967,18541,131071,524221,524287,579583,1572607],[],713624193301533354573534682736773637861725523,150,1572608⟩),u 105 0x4be9e94a1fb7973c9ed1461ac200e0cef58cbe2e891febbbfaa77ba134b6bedde9f8feb6f43bfd31cdfbf7d3f16977b3d74fcffefc89⟩
private def x141 : Box := ⟨(67,⟨[751,1531,3967,6143,131071,524221,524287,579583,2373247],[],356812173195184641026981144925737259413558209,149,2373248⟩),u 95 0x1493d8165b3ee9df9b2f9a857fc7baba9b03bd7cb81eee201c19ff5a7703b5b9fd3b29752f37d5d945bbe7cff9cf377ef9c⟩
private def x142 : Box := ⟨(68,⟨[751,1531,3967,6143,18541,131071,524221,524287,579583],[],2787596277678605905445685766406991993158227,142,579584⟩),u 123 0x189b85982e7334a5752e7edc9dfb4ff951e38692d2ca52750cbf3fd43ae23ebe7d800477d7cfbe009f69edbf19289881706603c19807067ffd918e6bb4671afb9eef852bbf7c4c⟩
private def x143 : Box := ⟨(67,⟨[751,1531,3967,18541,131071,262111,579583,1048573,1572607],[],713624874037966012457061448862175469035096947,150,1572608⟩),u 133 0x6d8e3f7e607556bd817efeafeb774b860d2b41aeaef3a14ad8ef5efbfaf0876069272be687d94c3916e83d61b0e823eca9adb2809090f11c35d8d65068576b0b891c6⟩
private def x144 : Box := ⟨(71,⟨[283,751,1531,3967,6143,18541,131071,262111],[],1298082862929972847939454397574411,111,262112⟩),u 127 0x343401e0cecd2c9fdef0b15d3aeeefa04c277bf2debda33275dc24d4d30a41546041f2a0895c50f579cb6afe9fbbbaa38f91d99e377bf9fc4fdb003833f775bbdb1835840cbf9⟩
private def x145 : Box := ⟨(72,⟨[283,751,1531,6143,8191,18541,126943],[],9903621622431332286022408309,94,126944⟩),u 115 0x618170674be11bfda4f84501e0cf4bbbf7e167bcce23d68dfbe3e3ec2e10bba5360ac376aeaaf7187e36807067fdfae875f2eb087fe4d859847f87f846c2⟩
private def x146 : Box := ⟨(70,⟨[73,127,283,751,8191,24571,48991,126943,524287],[],332307379741995525618396288527903441,119,524288⟩),u 115 0x35973b0aa4bfcf8b6375eec5344932941735bb6ccf08920e656abbec0963f41eb06d48deea33949996bfb1a45f4d3f16bec2dbeec2f73bbeaf829199⟩
private def x147 : Box := ⟨(65,⟨[73,751,3967,8191,786271,16777183,25083391,67108351,294428671],[],2993155366473922588427611354741567443807373235862041,172,294428672⟩),u 72 0x924b5218e92443edad03ab5c0d4bfe6fd7f51bf8603d1d7deb4a30d2699c4ffb5df6⟩
private def x148 : Box := ⟨(66,⟨[73,127,283,751,3967,8191,786271,16777183,25083391,67108351],[],365375412187487854233722977680956470091463346211,159,67108352⟩),u 113 0x33678b9c841348e16bd0eb6d61227c8fc586b5489930520aec200e0ccac7453b903dc3ce27f5ab861c82b045284d8d6219ce7d7636a77c2bf0258c33cea3dc⟩
private def x149 : Box := ⟨(68,⟨[73,127,283,751,3967,8191,48991,131071,786271,16777183],[],1393796662134077955515712053365049578377731,141,16777184⟩),u 139 0x9f3c321f5acd9ffae7854df7f1466ed50f2f87a9648cb4e28de6c200e0cd077c7a1f1d50e5fb5391ffc2dbff62645fc89dc6bc3b790a1482a834a7ccd0e2852187f5af027f06bedfa⟩
private def x150 : Box := ⟨(68,⟨[73,127,283,751,3967,8191,131071,524287,786271,25083391],[],22300747034311657805388758888890719283038659,145,25083392⟩),u 88 0x193347b6f7e1beeb286633f4ba91266f0cf4f5d78fd4d2cba1397e546f844bb97142a0a5759bad88fe2fcb07889⟩
private def x151 : Box := ⟨(65,⟨[73,127,283,3967,24571,48991,524287,1048447,33554167,196870111],[],11692013149790648895728236735594116324771339982391,164,196870112⟩),u 93 0x1933a597ae83bea046a43581411fc272c0a88866226cdc6a973b51497fd6259d39547b6a205317bdfea5721fd64e66a5186⟩
private def x152 : Box := ⟨(67,⟨[127,283,751,3967,48991,524287,1048447,4194271,14349463],[],44601496289407163828930959762099030558177283,146,14349464⟩),u 99 0x8dc6860ed20617347824524cb9ce49593681aeb1700997346a6620fad84f889080d2430c344586a9e011ffbc2f5da8693251dc36⟩
private def x153 : Box := ⟨(67,⟨[73,127,283,3967,24571,48991,524287,1048447,4194271,6152191],[],45671927959500101470226692401853111413669858623,156,6152192⟩),u 92 0x42e643db6318a21de3eddc4e936aacdfac5dedeac770222aec48070671f1fe53dbee79a647fdeca72035ff411f898eb1a539⟩
private def x154 : Box := ⟨(67,⟨[73,283,751,24571,48991,524287,1048447,4194271,16121887],[],178405986524493247594599921993157710697271729,148,16121888⟩),u 71 0x292493f6359f50920d2e10c3176f35d0d88fefed53eff68f87583c2fbf805c8f75d1⟩
private def x155 : Box := ⟨(67,⟨[73,283,3967,48991,131071,524287,1048447,6152191,6241033],[],2854495720663350384883959052436354025810832427,152,6241034⟩),u 123 0x861bfc2fa242c4d90485773fdffc7d4cb85a37d1f055fe6f7eee5196cfc2fe681fa63781fd22141d6b96b1aea1a6413bbebf089bbd09e34dffd39⟩
private def x156 : Box := ⟨(68,⟨[73,127,283,751,3967,24571,48991,524287,1048447,4194271],[],5575187424705210908461757119340359665632303,143,4194272⟩),u 112 0x9f302e0cc868d9ec7e9a1adb0c30d5d479249fb19434c47a9401843290b9151a3e87c293f7ee7d9b484cfb63037dd3f00f06601c19d966ec767ddfb2a5abc46359⟩
private def x157 : Box := ⟨(68,⟨[73,127,283,3967,24571,48991,131071,524287,1048447,6152191],[],1427248089019435749336197589474616486655517023,151,6152192⟩),u 85 0x1099807067649479e0d45df5ee6c534f452f19cff5fe2230a5289d9dbfea55f0a90c5aeefbfbf1bc6bbc463fddf9⟩
private def x158 : Box := ⟨(66,⟨[73,127,283,3967,8191,24571,48991,1048573,6152191,33554167],[],5708990825449295048755569592289341064182169477,153,33554168⟩),u 140 0x10f74baf6eb9b342351e0e952472e8701308da75173574381bcc94f155138cdafbce46cc37e132674e5bd8beb7a6e6c4110e81b49afba92c4daeaedaa8eda9f7d60ffb391be9ff19⟩
private def x159 : Box := ⟨(67,⟨[73,283,751,3967,8191,48991,1048573,4194271,6241033],[],174224579126021555364460002275413881168689,138,6241034⟩),u 53 0x3366c99c770f34b6723d8a15a7b951ac2dde3ebb430b75aec242c0a412⟩
private def x160 : Box := ⟨(68,⟨[73,127,283,751,3967,8191,24571,48991,1048573,4194271],[],87112303521002918247866760666137752872461,137,4194272⟩),u 127 0x46cd97301e0cfdccf9e6891eb2e7a915397c2f1febc9db5519242947a73201c19b1d325b93924bdd83b7566fc6ad910ba14626814e501ef5c3d56dbb07d63a7942187a943b0575559⟩
private def x161 : Box := ⟨(68,⟨[73,127,283,3967,8191,24571,48991,131071,1048573,6152191],[],22300751393484587214918530447528505852147101,145,6152192⟩),u 117 0x38c204652461be87ad509c6563ad4a1586fa50a410974f42158b859f83143b057c64eea30a8297e2fd87ed7ff4e6a5296ecdbaccf91eec6ff5fe3a771⟩
private def x162 : Box := ⟨(69,⟨[73,127,283,751,3967,8191,48991,131071,524287,786271],[],43556148287843634361231329796104730353059,136,786272⟩),u 93 0x23e77997347a2cb9c9e5748febc82788818032c18feac2d758e9b2f9674354b6053c35891f779503aa5dccf84f403c19807067e7d7dc9⟩
private def x163 : Box := ⟨(69,⟨[73,127,283,751,3967,8191,24571,48991,131071,1048573],[],2722260134073686106039915920375994161261,132,1048574⟩),u 90 0xc4cc07833e8e88861db74c8130994991d7dc3961f5e9c9785c20a04da5afd6c2917ebdbb75a8dd3f7f876ffdd6c600e0cfe⟩
private def x164 : Box := ⟨(68,⟨[73,127,3967,8191,48991,131071,579583,786271,6152191],[],1393796772292211827471260578055730975948937,141,6152192⟩),u 100 0xb24a72c8b5218a50ec35ccd652a0ca4428889d0941eac2758dcbd58dc142b31f64cc2a6f49abf5634dc7fd8cf4cbbf80a4379⟩
private def x165 : Box := ⟨(67,⟨[73,127,751,3967,24571,48991,1048447,4194271,4636663],[],174224601150877066465120522996747708727909,138,4636664⟩),u 102 0x223ddd171f392b8a3bc68feb44d76bac4d66f96fa4a6f73d451ceef92dfabd4ef1e0c0804f846dafcd7e57dd01facfd030fe3a46⟩
private def x166 : Box := ⟨(68,⟨[73,127,751,24571,48991,131071,579583,1048447,2031103],[],348449188973415771066979883567390215689821,139,2031104⟩),u 47 0x2f1efc63e1dd7a476aed943a5ff1df4ea8cb184fea1e357be⟩
private def x167 : Box := ⟨(69,⟨[73,127,751,3967,8191,48991,131071,579583,786271],[],170141235210586128166520950685675064857,128,786272⟩),u 137 0x2409650e91b6924f8d2b0b70b3569cbb19fa545b96c41584984b2d39c445b05d42fdcfed8ec2f3a084debef7219986745dda3cc2201072d4ac619fa2b97f72c78d7e7b0bf9eabd4403833⟩
private def x168 : Box := ⟨(67,⟨[73,127,283,751,48991,131071,786271,2031103,2096893],[],10889036901221982985628386944095148226199,134,2096894⟩),u 129 0x234111b3dfd2474981c3feb86c4ff6074add8a7606a8fbe0d2fb49b4ee09be3487ec35814ac0a5e365dbdbedd1ba28df8a624bc5d61480c21391397218606ea153313⟩
private def x169 : Box := ⟨(69,⟨[73,127,283,751,3967,48991,131071,786271,1048447],[],10633835405574114903402410643862991069,124,1048448⟩),u 141 0x598601c1983bde80b189964081d3e2adbbedabaea1f4c30ed3ec055d0b986bbee70b39859c89e1c9432faa1b6c5c2ecbbb9446b024a1eb573a4bb4821819c30a5d1eefc86b50ded86b1ab7319⟩
private def x170 : Box := ⟨(70,⟨[73,127,751,3967,8191,24571,48991,131071,579583],[],5316920362520443657695102934354340957,123,579584⟩),u 122 0x2805c198401e0cecd5ffbb1bcd424e81f9f958c500e0ce8138c0f7fc6fef7ae026596ccac2bbbb029e429c8de925369d613f8dc3f73c9e60ce773ffbc7ddffff725c⟩
private def x171 : Box := ⟨(69,⟨[127,283,751,3967,8191,48991,149503,524287,786271],[],680565457148707008207009366199104417419,130,786272⟩),u 82 0x51197c703924472e47f587829041111052084a67f5973fb1b8a1a4b0565253f732d5f80a4b8bf7c5d46⟩
private def x172 : Box := ⟨(70,⟨[73,127,283,751,3967,24571,48991,524221],[],1267657202201230604168577477677,101,524222⟩),u 138 0x5eed9454a1ea5a821388617414acd5215b8bc698781fc31192911be084e7c8cf3ad3e02f5e6ca7a1e885b057913e4bb3fc26787a628c6da6030a5d6a85d8ca0fed464f61bfe37f71⟩
private def x173 : Box := ⟨(71,⟨[73,127,283,751,3967,8191,24571,48991,131071],[],2596157000107466152609227893886257,112,131072⟩),u 121 0x2868c17833218270675c4bb0b9a83e09fa773e3a18cd86c65fa9b50ad312dfaac439bffb7b8f1af1ac265faf68c4fdfebff7c3b01f06771902e0ceca2b777e7bb57eeebe07dd6f480f067c038339⟩
private def x174 : Box := ⟨(71,⟨[127,283,751,3967,8191,24571,48991,149503],[],40564991282782374899553802202537,106,149504⟩),u 113 0x8f4069b8db828f9e7f7c290bbf7df7623aff8900e0cf740681bfaffbeb8465bc48474d47cf3fbf51bd95f737e31860def5f4613fdff786⟩
private def x175 : Box := ⟨(64,⟨[127,283,1531,49141,126943,1048447,16777183,38273023,196870111,2147483647],[],25108406956785658968243336312554291733659942001024222106451,195,2147483648⟩),u 101 0x13cf6313e7225b0ef75c58c6073176075dbc54b3cf9e88ac5683c2f7c22d03b79d4aa3fea67aeefc4c9e7f6a91e5e8a170a6fde⟩
private def x176 : Box := ⟨(65,⟨[73,127,283,1531,49141,126943,1048447,16777183,98435053],[],11150372619371600074609676481233770755825809,144,98435054⟩),u 136 0x519eda73c726ab15385ff4e6fc5eb738152c762b8b7b905483475fd50e4ae4eb6b6fcdf8bdd6663e16c416dd7e99964cfa734eacd4cb9544cbdf5533479f9a3cd7d9fa3ba261ffb016eae⟩
private def x177 : Box := ⟨(67,⟨[73,127,283,1531,49141,524287,1048447,6152191,16248703],[],2787593234396171534685314516124356126846987,142,16248704⟩),u 108 0x23b11d1cad04743b07276ee962bdbb934db98dd96abbb797ebb3607f55638d7efb93b479942c8a1d86fb419abc9522c7c9d91252574defbe⟩
private def x178 : Box := ⟨(68,⟨[73,127,283,1531,49141,126943,524287,1048447,6152191],[],21778073484016121356120416541577142483947,135,6152192⟩),u 103 0x2402e0cc2509f3f5dd9d6bff28c27b854a767f9301e0cfb1a99b1a6f763484a79e6adbe89aa0e0d3b10038339223048ea3dcd8c12d0c1d86449b99f3e53⟩
private def x179 : Box := ⟨(68,⟨[73,127,283,751,1531,8191,126943,1048573,6290047],[],5316912491233933201178628051349037843,123,6290048⟩),u 102 0x14799367d5e2decc6e154964dd7015ee9a32a28eac285ced480d241eb0c13aa8450a4158d861e04cd8d7e092a77615ded86880f6de2d8e⟩
private def x180 : Box := ⟨(65,⟨[73,127,283,8191,126943,3135487,6152191,16777183,50320351],[],11417981671168677985270165400424224292804702893,154,50320352⟩),u 100 0x8c173f896b61f5e3bfa90127fd63ee6f111972137abe92fa4e77f98ede9c9d4bc543587cea3ce40e545ef11ff70abb87bd289fcc⟩
private def x181 : Box := ⟨(66,⟨[73,127,283,8191,126943,1572511,3135487,6152191,16777183],[],356811934314828785421134543834690210465793773,149,16777184⟩),u 77 0xc4cd1daffa0ad389709990d05ab255d423923a20865ff587ff912a986b12e31835e8c04cb801c19d6eed3⟩
private def x182 : Box := ⟨(67,⟨[73,127,283,8191,126943,524287,1572511,3135487,6152191],[],11150373611953725450934782471137033337150797,144,6152192⟩),u 89 0x11b26712d63878598c30631287ac31776727879a3ead7023c09c2cd0fe2528520ac6bffe843a00e0cffbe5e8efadbede34c9⟩
private def x183 : Box := ⟨(69,⟨[73,127,283,751,1531,8191,49141,126943,1048573],[],41538385441591567032665886450664529,116,1048574⟩),u 128 0x468ff9a039bdfabddebf4b43a41eeb07efdbfd94f870662164b15982ba9122ee4152545dc82a7040a9d5ee422cabe0de8c7bab7f1dd5fafe3e523d3f14e3f7c01c19cc⟩
private def x184 : Box := ⟨(69,⟨[73,127,283,751,1531,49141,126943,524287,1048447],[],2658456667957172841097819105863981467,122,1048448⟩),u 119 0x52674f1dbaf735030e75380383384cf1352a07068a3dd64a110ab071d87eacd1bbfea3dcfbba47e3d87ac12005377a7a2d3752a24b476714bb6334de156764419e2⟩
private def x185 : Box := ⟨(69,⟨[73,127,751,1531,49141,126943,579583,1048447],[],10384598248929448709359738782202241,114,1048448⟩),u 101 0x50c27bbe53427e46c1aaada358f793ddaad306eff4f2ba63bbbf0c2badc4dd88d6d6886b87aeb8455c214703c2cdcf216e1941eb6⟩
private def x186 : Box := ⟨(70,⟨[73,127,283,751,1531,8191,49141,126943,524287],[],20769212527898122405264392283188251,115,524288⟩),u 76 0x402e0cc0783363c3ce9b3c3b176ca90c575d4179e4079228520ac600e0cf76be3fafff0fbb9c3fddf1ef13932bc6⟩
private def x187 : Box := ⟨(65,⟨[73,127,283,751,524287,2096893,67108351,150469741,519962623],[],2923003280972569790829580297293132470126158436213,162,519962624⟩),u 58 0x8d987c0b844d996333f71b0de41f1b8420b6ed0fc9fe6a624489d03a51f1⟩
private def x188 : Box := ⟨(66,⟨[127,751,1531,3967,49141,524287,2096893,67108351,169238527],[],91343852773390251514331237029257081889078195211,157,169238528⟩),u 97 0xc49474dea6784fcff84fec7dfd8b6041ffd2fd5ffe698a54d3dfa612c084e651e923a66ead98efa37ed5eeaa8577376fd371⟩
private def x189 : Box := ⟨(66,⟨[73,127,283,751,3967,524287,2096893,67108351,150469741],[],22300745289567062515993471783378276613145077,145,150469742⟩),u 87 0x48ccba409811069f92b72a7fbd889a21eae0b5779c0f2e8038332c4a1050b9eae02198c052603b840f83ff01909c34e⟩
private def x190 : Box := ⟨(65,⟨[73,3967,49141,524287,1048447,3135487,6152191,67108351,294428671],[],766247772543363790268300065448559700430014692679309091,180,294428672⟩),u 113 0x485bdc711911323a1fbfd5353e9c7cd899a0c1deb8d86e50f9feb3ebbe8b54cfd2aff1b44fbe389d825c726b45dfedbfd07d3e434fdbdb1199⟩
private def x191 : Box := ⟨(65,⟨[73,127,283,3967,49141,524287,1048447,3135487,67108351,196870111],[],2993155356459786353691222883803203112631094507168081,172,196870112⟩),u 60 0x48c77ed27099f1faa03dfabc1c1c66ae23d4e27e9ddaa156d72719bde3f4231⟩
private def x192 : Box := ⟨(65,⟨[73,127,283,3967,49141,131071,524287,1048447,100335583,196870111],[],187072210701885830753866636029515552990497386660209,168,196870112⟩),u 126 0x24b2ca234ff911c2f7a1190427688d306e4cee89f1abc26274ff87288f59aee6cbd7d363ebfe2275b29c6ffee0cdb44d7ecb14efdc27517fffc44bffbf37208fb5cc⟩
private def x193 : Box := ⟨(66,⟨[73,127,283,3967,49141,131071,524287,1048447,3135487,49217527],[],1461501638403563487626189088217217262097456784057,161,49217528⟩),u 120 0x4d99566543304dbab9c7d5ca278e7ad60cd9dd14b3b36beebe110f1367a3b3ef48ae6f6427bc73934d872a433aa3cfc711a9117797b727fad3af4f9adfebf11fbba⟩
private def x194 : Box := ⟨(66,⟨[73,127,283,3967,49141,524287,1048447,3135487,6152191,67108351],[],93536105364484146946521293954713684093473213651761,167,67108352⟩),u 90 0x47cd1ec37af3c201e0cc03833a7f5dd2246f1c9bc773c76d70862faa63142597aed6f826cb7e78a61f76b79f037ee75d43c4e⟩
private def x195 : Box := ⟨(67,⟨[73,127,283,751,3967,131071,524287,1048447,3135487,6290047],[],2854495455673334175532826120554624770485272547,152,6290048⟩),u 74 0x122367879d34a6137913e51890696706a58339b5fd3b1a66f9e318a3ecb047a7377619d7ef8d3003496ce⟩
private def x196 : Box := ⟨(67,⟨[127,751,3967,49141,131071,524287,1048447,3135487,10577407],[],11417982558470241798979162841924653542183895493,154,10577408⟩),u 69 0xa783cd5c062178113b509610b587ceef82044e8b9fad9eae7459e67fc478dffea4fe⟩
private def x197 : Box := ⟨(64,⟨[73,127,283,1531,3967,49141,1048447,16777183,33554167,196870111],[],23384026362721136153537482821531538393982493958109,165,196870112⟩),u 133 0x283364a1c9bafa0f0b71d5374cc3f2768dff9d53fb593e89b67125e9fe2227c6c2b8e335ede8183b7052aed6837afc7cbaaef8af8e30c8b1d1e7acb1bde53577fe37e359⟩
private def x198 : Box := ⟨(64,⟨[73,127,283,3967,1048447,6152191,16777183,33554167,150469741],[],1461501645380828559830752005604788073878102887759,161,150469742⟩),u 81 0x622351fb96ddc5c8eee663c543a232366ce4dcbf2f48277a855b0a85271d5985f3d076198ef0d75ff854c⟩
private def x199 : Box := ⟨(65,⟨[73,127,283,1531,3967,49141,1048447,6152191,16777183,33554167],[],730750827546877897344040812661912588262895597629,160,33554168⟩),u 97 0x25118dbb5608faf78eda8f901e0cca5db0a8f896c59c735d7acb89a4db7d48dbff8f8f4f777ebc96b228daf30cb862e1352e1803833⟩
private def x200 : Box := ⟨(65,⟨[127,283,1531,49141,1048447,4194271,6152191,16777183,37067647],[],11692013273778275752168379174474198622753488500109,164,37067648⟩),u 66 0x1223938b5a198f2e575c0e81f1a5b7461fa2a75b01895aba627ff99fe8f304eca78be53⟩
private def x201 : Box := ⟨(65,⟨[127,283,1531,3967,49141,1048447,4194271,6152191,16777183,38273023],[],47890486410085470976216779440057654337395851950157427,176,38273024⟩),u 60 0x1657efb2a563f0a987c2350e84cf494d6efdc3e1e091bf2a0f1b8dfe⟩
private def x202 : Box := ⟨(66,⟨[73,127,283,1531,3967,49141,524287,1048447,6152191,33554167],[],22835964721972095802067315207092642737615053981,155,33554168⟩),u 119 0x11b1d30be27fbbfbbb967fc6dadd44cdb35f9f66d4f96511ca367638f28d6ba9b25cb27e3f748cfbf8c46446a05483d3a763bc3d4f9f5dbf7e76b6235195b5e6⟩
private def x203 : Box := ⟨(66,⟨[73,127,283,1531,3967,49141,1048447,4194271,6152191,16777183],[],91343856165640205145640701000394161878195437877,157,16777184⟩),u 89 0x10d9817067252499c2cf68b72f6fd66e9b98be3c601e0cc0383305cfcc83238d471337e7f477a93a64a9e4cd76cdeaf1fffe9ddffebd69⟩
private def x204 : Box := ⟨(66,⟨[73,127,283,751,1531,3967,1048447,4194271,6290047,16777183],[],1427247757672546481270528110815373379295620399,151,16777184⟩),u 92 0x8d9d8cff04c44e86b4ea5f55d29b977a1bd9cbfebd62eed0dcecf1804b76b9303ff8462e9fb0f44d4bfe5d5e789dbe⟩
private def x205 : Box := ⟨(67,⟨[73,127,283,1531,3967,49141,524287,1048447,4194271,6152191],[],2854495675317781670212009143930399635542716053,152,6152192⟩),u 136 0x3367bb119e5e0a371e5306a13c26a1f7b5e6f5a2af91713c1285c276ed954ee35341ea6e098bb9ec283a1b8a3117a3efd8c53e5df8fac976fa26f60371ed4ba53eb755ffc03c19807067b5f01ed31f1⟩
private def x206 : Box := ⟨(67,⟨[127,751,1531,3967,49141,524287,1048447,4194271,10577407],[],178405991839428744467894192942959603283222009,148,10577408⟩),u 98 0xdc2cf0d1b3f9933fbebeaed3b286c99d67a744d0fb623ada76d59d175ae0469d169f47f1d09f1d0d124efae11f6aeae2eca19bd8c9⟩
private def x207 : Box := ⟨(67,⟨[73,751,1531,3967,49141,524287,1048447,4194271,4600447],[],44601492481498637742861543339352501383462911,146,4600448⟩),u 95 0x20371d2951363047ed8fce5f1fe8f93f40b9b8f6bea9113ec7037f60e86f74ba2082e8884ebd8b9d3d22424be47fb306⟩
private def x208 : Box := ⟨(64,⟨[73,127,283,1531,3967,131071,1048447,12580093,16777183,49217527],[],5846006675520651528473657751751287282965939816837,163,49217528⟩),u 69 0x173c4185d8bffb1f427336c05326da9f34970b3bbb94f5ce2d77da0653936da8791bfbff6⟩
private def x209 : Box := ⟨(64,⟨[127,283,1531,3967,131071,1048447,6152191,12580093,16777183,38273023],[],383123891260933740695951226624380296826077155301930571,179,38273024⟩),u 65 0x588f52f91edfd9285a46bf299fcbff5fadff57766657ebc5cdbde67f93a8ffa⟩
private def x210 : Box := ⟨(65,⟨[73,127,283,1531,3967,131071,1048447,6152191,12580093,16777183],[],730750849287451452967392712709935707673356043421,160,16777184⟩),u 98 0x9f3ddff7f77325a04595a471de14209c70f6ce8dc3fc53ee6936bacd91a34b56e83b68a994bb7167593ffcd380783300e0ce9bdd7464f2⟩
private def x211 : Box := ⟨(66,⟨[73,127,283,1531,3967,131071,524287,1048447,6152191,12580093],[],22835965401365059910350588842510334563850249469,155,12580094⟩),u 89 0x13e68f76edfdb8d8a5a6d46e98632347f0a39b5955480706726fdd7e06446dd284bba7fdce78abbf4fffe3fffe7ce⟩
private def x212 : Box := ⟨(68,⟨[73,127,283,751,1531,49141,131071,524287,1048447,2031103],[],5575186356399673983284906734201239997228997,143,2031104⟩),u 137 0x10c1b3de514aaf0837fc534e51b3c2cc287e81aea41f34694cca155ca95418b25979b3c29020ec36bace8d250668c9deb19b1d4a9bf77fc27fffacd3e3f30b7f09297772cfb77b1bdce⟩
private def x213 : Box := ⟨(68,⟨[73,127,283,751,1531,3967,49141,131071,524287,2096893],[],21778072041097766547296347507397027573327,135,2096894⟩),u 124 0xcb9c3e643db63f16d5491997da29575d50ba1514ec2e9baad5cb4952bf37faf3101e0cc038332ed984cb13f43ec39869ee7e987369ff17f8110c642a97ffffe1047d86d8e⟩
private def x214 : Box := ⟨(68,⟨[73,127,283,751,3967,49141,131071,524287,1048447,3135487],[],22300749292850008071459340190967542189496641,145,3135488⟩),u 122 0x1973c404e0cc0f833fc62943f50bdffffadc4dfff455aa22fd57df625d3f001d5f83a180b833901e0cc038332e1fdd11e3f4d39241d3afed09af0b5f9bfbfff8ee49b7d39bfdc9⟩
private def x215 : Box := ⟨(68,⟨[73,751,1531,3967,49141,131071,524287,1048447,4600447],[],1393796972356461456018126951508920551111711,141,4600448⟩),u 108 0x34b4a32677e72181d2ec3bc63d217affe7df1a6bff18b43fb7e36dfb6393fb91ba87946fefc5170b4fa5d5e6193d95ffb3a7fc4bba7f11⟩
private def x216 : Box := ⟨(68,⟨[73,127,283,1531,3967,49141,131071,524287,1048447,6152191],[],89203011121498100932523971508779811945918453,147,6152192⟩),u 98 0x31b26643f5ba8c1d1dd5f98ff4cbbbf852e6900e0ccb4a1767073cddfdff7e358f3c7f137e642d7de8d7ddde8ff7e5e86c0dbd446⟩
private def x217 : Box := ⟨(67,⟨[127,751,1531,8191,49141,131071,1048573,2031103,169238527],[],713623849484272260821280242846947830802179467,150,169238528⟩),u 99 0x6830a432c4d1785e7187df91fe66d3cfdb3e67bbb8964f27e639d09f5eeee28d1eeee2d3245f6cf8cfe98e40168546c4db9b66fa⟩
private def x218 : Box := ⟨(65,⟨[73,3967,8191,49141,1048573,3135487,6152191,67108351,294428671],[],11972621447362249159345522118270461930199996415504617,174,294428672⟩),u 73 0x8cb4d220bff1f329a4415d7cf99a5baf8b943e25fc9bb2877585b9781d5ad2eeaee4e6e46⟩
private def x219 : Box := ⟨(66,⟨[73,127,283,3967,8191,49141,1048573,3135487,6152191,67108351],[],1461501646487568450954416088278164568535915685907,161,67108352⟩),u 121 0x27cd10a104e9230278f0cb02fb9bd2bf33f56803833d0fd0ef7a643e9c6d0a94dcdb2230cddaffa1fe0f5823f0b0d5a89d71d51f1ab5b55fd27b7b65aed19b1a64c⟩
private def x220 : Box := ⟨(67,⟨[73,127,283,751,3967,8191,131071,1048573,3135487,6290047],[],44601491500007652462175288262134955996744489,146,6290048⟩),u 135 0x10860e7ed620a4afe98d09b0a4dd7b90782a9d6316c2ee32e6c99a349fc9c267a893eaa36feb040a40f29b9951b6e878f3ac2e50fd862e96c62b1a65f9bc28cc4c38c1a482a46d8e⟩
private def x221 : Box := ⟨(67,⟨[73,127,283,3967,8191,49141,131071,1048573,3135487,6152191],[],2854495445831653417248268715568756981714108947,152,6152192⟩),u 132 0x624989af7db5367ee68f3da131aea6a8b95c723e7d12d346e6854dd7ff4cf925cae3b007066994b4d4fdf90ec9c9a511080a78c3046c6924a546f047c1ff4c1fdf867cca6329333eec69⟩
private def x222 : Box := ⟨(65,⟨[73,127,1531,8191,49141,1048573,6152191,33554167,35925151],[],11417982044467695966777660576380308679236408277,154,35925152⟩),u 80 0x6347856c204e08950fbbbd3ff950f1bbad67bbf1a17429a0bf0a45a1e3ac37b1b645a19c37b193⟩
private def x223 : Box := ⟨(66,⟨[73,127,283,1531,3967,8191,49141,1048573,6152191,33554167],[],356811948821708446591040778098321527504233047,149,33554168⟩),u 108 0x8c03833f2c46c99fada026457948abb78e44a3e9afa2f27b4181ef702ed6a1e5e753707d7eb5f06170b7ad23be6d85377636f950f5bddd8de6⟩
private def x224 : Box := ⟨(66,⟨[73,283,1531,8191,49141,1048573,4194271,6152191,16121887],[],1427247749293889490760829824365100667724909473,151,16121888⟩),u 93 0x94a81326b5fc4d2ec7bf3e81a2d69ca068b5a723a0f757614ae66c741eeaec295ccbbe36eb8c9bc6fd31f76ff876⟩
private def x225 : Box := ⟨(67,⟨[73,127,283,751,1531,3967,8191,1048573,4194271,6290047],[],696898360794378524523515272226161729762157,140,6290048⟩),u 139 0x29b3d0741b52eb74e986b964cf0c217f4af07618b8212b28f3bd4bf0869098dbb1367cbfe1825fac690d46076999c563da852f0333a3352d2ccd8c9b8e41e6c468646b29cfff85e37fe191⟩
private def x226 : Box := ⟨(67,⟨[73,751,1531,3967,8191,49141,1048573,4194271,4600447],[],696898320103288184772056429866933569560957,140,4600448⟩),u 112 0x8743088f8d44a3777a6fb95dbfc69f30a8c04244f1d567c9b36132671a0dfda44f616d8991ac62f759c112889096116a3c5f5fd6a247f75193⟩
private def x227 : Box := ⟨(66,⟨[73,127,283,1531,3967,8191,131071,1048573,6152191,12580093],[],356811959437223511999618019353404482227082103,149,12580094⟩),u 121 0xa5cd1eb9a5debcfce7d2785ff544ff23ebfea1db0f7707350be37a87520a5e6696c0767db76e4e852b99bbb58d59aecce9d6b5dfe66d85c6f775ddfea5d3⟩
private def x228 : Box := ⟨(68,⟨[73,127,283,751,1531,8191,49141,131071,1048573,2031103],[],87112286828728901878866084298731193970639,137,2031104⟩),u 95 0x8d9b367a65242fd75fb9f8e115677a982debc58f076b57826b41cc9ed91b3d41e16c4ccaa77aea53f2e3b03b0521fd698807067fce⟩
private def x229 : Box := ⟨(68,⟨[73,127,283,751,1531,3967,8191,49141,1048573,4194271],[],5444519309282832874477736651644385735471,133,4194272⟩),u 78 0xc4cc0f83365cf4b8843db6c5db4e46cc9f3eb6db0549dd554e8889d668f3e4fc81706603c19ed7ca1eda537003833e885a26267c723e⟩
private def x230 : Box := ⟨(68,⟨[73,751,1531,3967,8191,49141,131071,1048573,4600447],[],21778077695565709909125616422755909166557,135,4600448⟩),u 66 0x36e5427b281eb0de09d9b0a92a3411fecdbbd3f7bad46fcbbbb2090988efbcd46⟩
private def x231 : Box := ⟨(66,⟨[73,127,283,751,1531,8191,1572511,2031103,4194271,16777183],[],1427247735555791923468484290397695901974673999,151,16777184⟩),u 92 0x8f993674aaaaeb6239d799f3ae23b4c9f6eef2e47b8edf75897c77a7389bbef1d0a48f42b6a616744961add611dd197127e6⟩
private def x232 : Box := ⟨(64,⟨[73,127,283,1531,8191,131071,1572511,16248823,16777183,49217527],[],23384026759412321677201204584084669736625550564143,165,49217528⟩),u 96 0x14b9b8c27ddb1c9dcaa531e6ff11a217d019e269d9bc6f387859dff8a30e1aedfcb8eecab7ee7d26ddc82ffffbfe15ff6211⟩
private def x233 : Box := ⟨(65,⟨[73,127,283,1531,8191,131071,1572511,6152191,16248823,16777183],[],2923003404316020402885788146799095541546410540919,162,16777184⟩),u 128 0x2173b36f13f7cde661951f9b9f19d7b7600e0ce8f3b36969f2a413afe9b8fc7493aebc5fa7f6d75a2e9b226a54a634d73826f9a9c9dbeb6f9d3ff0cfb5fffa9eeebf5ddd6d6⟩
private def x234 : Box := ⟨(67,⟨[73,127,283,751,1531,8191,524287,1572511,2031103,4194271],[],44601494394579798061421945696112201396300911,146,4194272⟩),u 135 0x14b9b36722d42cc9025c21d267adadac36f1a636484df626513cdcc9c3cfc77e7cfc7f3af18f7177b792cfc01c19d94f0bb752a761416f2e5fbd50e61ed41eeee09de4b5c589756ec2e11c2929⟩
private def x235 : Box := ⟨(67,⟨[73,751,1531,8191,131071,524287,1572511,2031103,4600447],[],178405981333812964511100458857992724906651037,148,4600448⟩),u 102 0xc309b861d250a4179e3b2c768647ae66ef5bed44cf15023a0a1eb79fecdd306f7726166979557f04d8ef5f809a3dac5fcea3b2e7f19⟩
private def x236 : Box := ⟨(67,⟨[73,127,283,1531,8191,131071,524287,1572511,2031103,6152191],[],11417983431371545176201135231724873852090203551,154,6152192⟩),u 87 0x91973bd4b0a237cd94e38f6dfe7f9a9772e1795ae4601c19eda26f7e65f95aef0a22de6e0952ce536eaa65d6ebb3a1fb5c5c⟩
private def x237 : Box := ⟨(64,⟨[73,127,283,3967,8191,1572511,3135487,6152191,16777183,33554167],[],374144423305961103121176702121056130250071553765579,169,33554168⟩),u 106 0xc99d3df8b8fa28e4aad53520a435f1a133a5f9fafa973fac5da170672fc6cbabb8338cbe385c34fefed5df0e1c6bfff0acbbd5eee86⟩
private def x238 : Box := ⟨(64,⟨[73,127,283,3967,8191,1572511,3135487,4194271,16777183,49217527],[],374144426854568449693455029120608670143820054239019,169,49217528⟩),u 66 0xc4d65cf527879f4a4bd3d4e74d0bd39b6bf8f723873b69cc3ffaf1fb7a76e4bca80b5fa71⟩
private def x239 : Box := ⟨(64,⟨[73,127,8191,524287,1572511,3135487,6152191,33554167,35925151],[],374144435192196131197052456131629809058703158362321,169,35925152⟩),u 139 0x6196ec6d2f8fb1a87f5b45f7ff5f6aaf8e9a321ffd04fba54b85be184c9472c53ae7f218ef250f0a7cf72b26adaba88e958fcbc3dd6e867aaacf736b861c8a11a46ae8521bf9⟩
private def x240 : Box := ⟨(65,⟨[73,127,283,3967,8191,1572511,3135487,4194271,6152191,16777183],[],46768054307052736011868836665859838406362401006227,166,16777184⟩),u 100 0x21f301e0ce9230bfae33924fe2abfb92d637a32601c19d13d2d3afd16cd41751ae96e6feff845b2fd8f9174fb4b875fefc6fa87aa99⟩
private def x241 : Box := ⟨(65,⟨[73,127,283,3967,8191,524287,1572511,3135487,6152191,33554167],[],11692013925210950424281142407813168358503287751531,164,33554168⟩),u 86 0x118070665c3c2cfebb0bfbe15c6bae5f819dac76038ce9018df607b97b9d6354bc589f37670b4b5b5d2fbbde6ebfa7a66⟩
private def x242 : Box := ⟨(66,⟨[127,751,3967,8191,524287,1572511,3135487,4194271,10577407],[],91343867724609674644497185935638457272346638959,157,10577408⟩),u 86 0x6c94e37a4f8a87add59b2b657bfaebbe6ee5ba367be7ad948c057b34595964714531f83d6ddbfb329cf9⟩
private def x243 : Box := ⟨(66,⟨[73,127,283,3967,8191,524287,1572511,3135487,4194271,6152191],[],1461501784207858840513015609893130276909808049203,161,6152192⟩),u 77 0x14665f3fff88749aaaeae9d26efebaf9f35377135d3b5d203c19807067a5a6de16fc3b3b7faeee3eeef78e⟩
private def x244 : Box := ⟨(64,⟨[73,3967,8191,131071,1572511,3135487,4600447,16777183,49217527],[],1496577738921636725350975902260332285038637548224273,171,49217528⟩),u 67 0x2d24f06ab57c214ff636d1e776e078eb0474d785a649c734bb73e65eef913fc7ffc6⟩
private def x245 : Box := ⟨(67,⟨[73,751,3967,8191,131071,524287,1572511,3135487,4600447],[],713624049087306283012628784035437426540200761,150,4600448⟩),u 102 0xf44611c750b671ef0232f5fa9b3258f5fa77b858d2231af5ea8ff635029583497bbb1b7c77e351afdfe803833ffffefcfbfefef1⟩
private def x246 : Box := ⟨(68,⟨[73,127,283,751,3967,8191,131071,524287,1572511,3135487],[],5575189095374183229968064217893969118062083,143,3135488⟩),u 100 0x30f384cd933dd47a4b32891add8d65f03b5289eeee487f5862f9b9b19f54eefaf129ffebfcc02e0cc07833bdbbbf59f7dc00e0cfcbaeed94c9fdd3bfc4f9⟩
private def x247 : Box := ⟨(66,⟨[73,127,283,8191,49141,524287,2031103,3135487,4194271,6152191],[],23384031904856139398043148635320403065885946208337,165,6152192⟩),u 74 0x1e3a4ce42c26654eb7362bb5a6bbcdac1815afe2d93bf4f7ebff58c7f6d95135c9d6e4278e2d577c7cc⟩
private def x248 : Box := ⟨(67,⟨[73,127,283,751,8191,49141,524287,2031103,3135487,4194271],[],2854496546116165881054473865509965913360028257,152,4194272⟩),u 99 0x23a582d6a7fb5dd6fdce30b7751bfdd201c19e1674c3118fdbb6052f185f09b8fb92951e867f57bc7661e0bea84f5fddcffebffface⟩
private def x249 : Box := ⟨(68,⟨[73,127,283,751,8191,49141,131071,524287,2031103,3135487],[],89203038333954095525942635567958470549473857,147,3135488⟩),u 93 0x2300e0cc3f0f3c30adac2e0af84c659b8979579b9b28baf8b48cfe17dffbad75e96c63dde367fb644d4bf6e09ddef0a5d373e⟩
private def x250 : Box := ⟨(69,⟨[73,127,283,751,1531,3967,8191,49141,131071,1048573],[],170141268980237611659015695616158632271,128,1048574⟩),u 132 0x8d982f066c9982706607c19eb1a05193615059b733f7ff87f99b8ddbb19190ff3357fff87ce02e0cc078332b8e133e11cddc23c477f1fedf6e8f8ffbf366d3cbdefb9abe72601c19dd7ccf912befca79e78a1eec6⟩
private def x251 : Box := ⟨(69,⟨[73,127,283,751,1531,3967,49141,131071,524287,1048447],[],10889041213487207045477863512867796004933,134,1048448⟩),u 129 0x10f98470660fc198370670b982f06609c19b3e7c2a21b0401f6119a94e1226207c19e97d811bbb1b59a2679e13f102e0ceebfff203c19807066c7bbb4a53136084478c882d3bbb67c5c4ddd752126f3e29ddcff06fff8d5c⟩
private def x252 : Box := ⟨(69,⟨[73,127,283,751,1531,3967,8191,131071,524287,1572511],[],2722261168685398639854385081997044388879,132,1572512⟩),u 97 0x1878987be37612367863150540ae6c4d060b5d3bf2101eee8470dbfc61c4e46ad6a274640f83302e0cc07833bbab8d8e771f752737d00706651ebe7e9df9⟩
private def x253 : Box := ⟨(65,⟨[127,751,1531,131071,1048447,37067647,50320351,1186985983],[],11417981551701921878984201272636526247090396533,154,1186985984⟩),u 104 0x189a1080dc202fc08c85909e1e76baf1e55d23071f3c71d048c465daddfb803b80bf11934b859dae8675ef7aacc769b1e127ffe1271⟩
private def x254 : Box := ⟨(66,⟨[127,751,1531,131071,579583,1048447,37067647,50320351],[],5575186309238880867548795920531519698550133,143,50320352⟩),u 86 0x5cc03833d2fa0486089fc4fad676cd1aab7eeeebfe3a2cee84aebd7a791df7ed7bf617ebf63a85babae9e⟩
private def x255 : Box := ⟨(64,⟨[127,751,1531,131071,579583,1048447,38273023,519962623,1610251231],[],95780971306841628791841610051603428111935337141254411,177,1610251232⟩),u 61 0x217392775ad1daa956f0a83a6ea1d3623f235bb5ba5be071bee2557f13ebd5a⟩
private def x256 : Box := ⟨(65,⟨[127,751,1531,3967,131071,1048447,38273023,50320351,1186985983],[],46768052475507061197654373490791794970693524252299,166,1186985984⟩),u 102 0x11e947d155fc4355f84fd4abadb285bbfb9771134eecd6a33a2d779a37de95b0b742ff89fff99ffb0eab181e5bdb1d5344ad44e⟩
private def x257 : Box := ⟨(65,⟨[127,751,1531,131071,579583,1048447,38273023,50320351,519962623],[],2993155355197613546936748626029656247718684994597131,172,519962624⟩),u 91 0x13663e2b1d5581ba3d3ae39d427b8327d99c00e0cecad1342694932f61ebac16971eeffbfadfeda7bf8d676ed7ee162329331⟩
private def x258 : Box := ⟨(66,⟨[127,751,1531,3967,131071,579583,1048447,38273023,50320351],[],22835963142044794517274526864327412116120553099,155,50320352⟩),u 85 0xcd980f0660c7f6ac5d7605cf13874ff7bd17d3b6157c6f28a4bed699a1b5ff5e4b4d9f7f6eaff0aee3803833bf35f1⟩
private def x259 : Box := ⟨(67,⟨[73,127,751,1531,3967,131071,579583,1048447,50320351],[],43556144215973480844746453947363945734749,136,50320352⟩),u 82 0x351b960447f7056cabfae237324ec2199f7f7e221bd09f99835bf2bc4e1a8f3a1edb783cb030cfbc7d3ff4f2⟩
private def x260 : Box := ⟨(67,⟨[127,751,1531,3967,131071,579583,1048447,1572511,38273023],[],713623862370514901041804806050545298345252939,150,38273024⟩),u 82 0x5801c19d217321afee3593b8b742278f1ffe4dc7b6280abab04da8a7144465e0de9a5dd788dd69b0fd68d77a4d3⟩
private def x261 : Box := ⟨(66,⟨[127,1531,3967,49141,131071,579583,2096893,6152191,38273023],[],365375416249683271263359276314679713828391768411,159,38273024⟩),u 80 0x528e3bbfd32a3af11bd9bdbbd75dfabc5ddc2d65aeadd7f45bad81bc6fec7dccf7c6f6528ebcf9e2⟩
private def x262 : Box := ⟨(67,⟨[73,127,1531,3967,49141,131071,579583,2096893,6152191],[],696898318855734986029852598028946370645261,140,6152192⟩),u 134 0x10b9faf0d672328428a0f7abe9744c10e6db872507a2495ae9dda5611a5c8c7ff5401c19e1969a5ca362c4f077426e526c8293f1c36e9876355ed6f944a1509a81bbf5f85e7f7c2⟩
private def x263 : Box := ⟨(65,⟨[73,127,3967,131071,579583,1048447,3135487,6290047,49217527],[],730750836003358446601794729611589441114080065937,160,49217528⟩),u 63 0x50bfdf8b827977968c223e2432e74e536b73d3f9cdb5a17e54b6b46ad58fc699⟩
private def x264 : Box := ⟨(65,⟨[73,127,1531,3967,49141,1048447,4636663,6152191,33554167],[],713623873513356589043118797899951192363198943,150,33554168⟩),u 84 0x850de561eb534b3e6134b54d225d09e33c923a7c51fe3177f54e26beef6dda7ee7dc647c78d37775119⟩
private def x265 : Box := ⟨(65,⟨[73,1531,579583,1048447,4194271,6152191,6290047,16121887],[],45671929022268558981347537931418701679276328339,156,16121888⟩),u 123 0x24074db04a3dda3a7ddeda6845ab8414f5bcabc1373febbfff53f85482dd46ad6c0ed5bc1e0f7ae3f99b719c0ba5471f6949422eb7c5d5d844ef14f889⟩
private def x266 : Box := ⟨(67,⟨[73,127,751,1531,3967,49141,1048447,4194271,4636663],[],10889038250370094681659377796672056196599,134,4636664⟩),u 132 0x30b3c4e0f69ba10c563d49eff93f7ebb9752775aa8d8d3201c19f9678875cdd746d1bfbdd93a3cd5385a8e3bba37fa2d3423064e335dd084530ee3c7977e23d3f772502fa461bcc⟩
private def x267 : Box := ⟨(68,⟨[73,127,751,3967,49141,131071,579583,1048447,3135487],[],87112317777329146396846225815246950828243,137,3135488⟩),u 134 0x8eca5b71d0f629faeb1a41f8fe3ed2ad7bba8763e67734877f8d4a1520ac34471b69a8f76d6faa5ff8efc5febc6f77412a5b8dcbbf5b8f8e9f1113c600e0ceff1a6b75aa⟩
private def x268 : Box := ⟨(68,⟨[73,127,751,1531,3967,131071,579583,1048447,1572511],[],1361129533798456102515125362365282898589,131,1572512⟩),u 113 0x9b3d4c3f63f8b77cfb4eb3f57fc79a225fda19d634632017067b4347b3e69fadd53f69300afab45f6d85b739eebd5d69b00277b0bd946180783300e0cf52⟩
private def x269 : Box := ⟨(68,⟨[73,127,751,1531,3967,49141,131071,1048447,4636663],[],340282526454360884172667027759437355799,129,4636664⟩),u 58 0xdbb31386ac69ee8c41cc625a470def421352ddfd2ffac94d3f5d7725df327e5c⟩
private def x270 : Box := ⟨(66,⟨[73,127,1531,8191,579583,1572511,2031103,4194271,6152191],[],1427247848357717335653239705918094958396113773,151,6152192⟩),u 134 0x78dc785986b5fab5f78b5f2ff4c606b59c8f67f8d29b4c4cf7d33fdfabea9333efdaf7a246bdff705fcee2bb844bd64745f9bbffa195a832d9b7fdefbc6fcd6ea0275a8781d6⟩
private def x271 : Box := ⟨(67,⟨[73,127,751,1531,8191,131071,1572511,2031103,4636663],[],43556155786592807640041256699573767296133,136,4636664⟩),u 88 0xf1b8f0b3f359eba2c787ea33a7eef7e11d8cd7d6b661e152dad0a5f6beb2943859a35a9c98c53fbf1bfaf4f4b15f7f9d33cc⟩
private def x272 : Box := ⟨(63,⟨[73,127,3967,8191,3135487,4636663,6152191,33554167,50320351],[],11692013298852487421002299377039869629430095251513,164,50320352⟩),u 59 0x29750a5e347f6cc87d18f4711f97fc2a57cef386da7d94c31ce5d47e27e⟩
private def x273 : Box := ⟨(64,⟨[73,127,3967,8191,1572511,3135487,4636663,6152191,33554167],[],365375422850127254614892229104052601517917641593,159,33554168⟩),u 96 0x1880ff5e67fc2a0897ee72ba37d75d0cc7ca3f610407b2e5b9b6b363577f99cbbbfe9be565961413f5db7d70af007067f8fc6⟩
private def x274 : Box := ⟨(68,⟨[73,127,751,1531,8191,131071,579583,1572511,2031103],[],5444520647556404084238606877771591933853,133,2031104⟩),u 142 0x14b64ccb621ac618507625f6bf04ee1ac3ddb66235510296a6ab18b87bcb45fbb195fb937b4204dd71ea69e09eded5e25c613a7448576dec3541af3ac4636952dd61833ac1f2bce3591dc601e0cc03833⟩
private def x275 : Box := ⟨(69,⟨[73,127,751,1531,3967,49141,131071,579583,1048447],[],42535324980486579320396344084074684959,126,1048448⟩),u 138 0x4f982f0665c3de4b3670ef9da872bb2c475aec748e6466f5013833c45e59b5fac47cb0a8eefb0ba69f2d6bab65db9e2ed79eb01f067402e0ceb223b2cb8ffd6ec63f8c89bffc6d1bfea533b803c19d89bf201c1989⟩
private def x276 : Box := ⟨(63,⟨[73,127,283,1572511,2031103,2096893,3135487,6152191,33554167],[],2923003435470358614408533731212098909876828649791,162,33554168⟩),u 99 0x1e3b3c81435fbce7c3f350fd5c6dec6b28c9983f06ff55dad66f193cd814bf0a4e7e3518eb3f47c3f45dc864e6b77bf575c6⟩
private def x277 : Box := ⟨(66,⟨[73,127,283,751,131071,1572511,2031103,2096893,3135487],[],1393797251988955041191746926806436807462263,141,3135488⟩),u 140 0x52926db3ec1d0c8d1f8fd3273c5973d7540d79ffd21e3ad7f14bd717d7bf9300e0cfdde9feffbf3a1623a44b3bcc469eea737ae36ef2e6e947dbf5a2daba8e23d3ffff755efdf911⟩
private def x278 : Box := ⟨(70,⟨[73,127,751,1531,3967,8191,49141,131071,579583],[],332307543361911065808158594943431327,119,579584⟩),u 104 0x12017066501e0cea33487f8c01c19d8c7c4f4fcf62e2769c22ee65baed13afd3fff73743ec2f617ae8ceac29dbba1b07a0f4efff0ae67fbb909f131⟩
private def x279 : Box := ⟨(66,⟨[127,283,3967,49141,149503,1048447,1048573,3135487,6152191],[],5708990816452021354496971711157305904131550459,153,6152192⟩),u 135 0x4f0470e4fb0cb26e4cb1b15efb69ccfb7d585d4afa8ffc5749a1187707eb691e9c83fc6d23dab3efd615326e9721fa1ef6d2e66eeeb483b44eb48f783ec7dac68ffc6⟩
private def x280 : Box := ⟨(67,⟨[127,283,751,1531,3967,49141,149503,1048573,2096893],[],680564742396421224386337051642412914053,130,2096894⟩),u 106 0x9604b0ac2d5b58c8eb4b9b9b0384cb9b267bd10010d54690415933439ca351ab51a6494aedf00df2e7084356c22460687e946eec6ee6⟩
private def x281 : Box := ⟨(68,⟨[127,283,751,1531,3967,149503,524287,1048447,1572511],[],5444522265643668687474264222114816349463,133,1572512⟩),u 124 0x5376ef5fd5ba04a464eaf6a1a9bd7a88c9de93c171fae748e305cd0eb839d84e8e167f4b3e2f7ec2c307ababdebad636ffedaefe9dcffffebc1fcb3a77b3c6⟩
private def x282 : Box := ⟨(68,⟨[127,283,751,1531,49141,149503,524287,1048447,2031103],[],87112368758082956766508689422358245374877,137,2031104⟩),u 85 0xb28777fdeddb072a6c1e016a6117394b44f1771a9f7f0699fc9440ec2dc6d486d1287d372765093fbb489⟩
private def x283 : Box := ⟨(69,⟨[127,751,1531,3967,8191,49141,149503,524287,579583],[],2722260763519009478521209706541802654809,132,579584⟩),u 106 0x43937b9c3b4d5d65fadb7bfadda7ae78e16720b121e15f023be7dfe9ca7baf5b74fe7ffbc7dfb5b5fc4a7b7674cbf85f81bf9f1⟩
private def x284 : Box := ⟨(70,⟨[127,751,1531,3967,8191,49141,149503,579583],[],5192310249002949679319170047210407,113,579584⟩),u 133 0x7a594dfab4f2eea5675a86bc3ffbf8eb6dd11c7fdf8dc65ffd501ed7f1b80a0e7fa7dd8d7b50fdbf1bffd3febea5577b6c07bd7cc7c1bf7f8a1bf1bdd89⟩
private def x285 : Box := ⟨(70,⟨[127,283,751,1531,3967,8191,49141,149503,524287],[],1329231181859853864625950635114090909,121,524288⟩),u 111 0x9013833478807c19d00b833c2cd9b3d438add07edb77775ea43ef61aef0b3d71c1930e037dd13ffeb480f06601c19d96a36bf0ffef7f6ea27a5ccf5737e07eee11b28c13636⟩
private def x286 : Box := ⟨(69,⟨[73,127,283,751,3967,49141,195967,262111,524287],[],2658456437347485427703243053139600543,122,524288⟩),u 108 0x43c446cc9b392ed5efe127d4e46cff5d75afafa779facb6d2a6b03f63891b64e8f3aeaeb51adc8296b033bd8ebcf81a1b89db35746c997e9⟩
private def x287 : Box := ⟨(64,⟨[73,127,3967,195967,524287,579583,2096893,6152191,50320351],[],365375412419166603901782593027456754466635849659,159,50320352⟩),u 101 0x30c27eb1241c475e2e560539d9dfa90942e1eadf4550e1c9b266fd60ec15210cb1a4a1841cccf9d95a107463432f073b6ddbdc77713⟩
private def x288 : Box := ⟨(67,⟨[73,127,751,3967,195967,524287,579583,1048447,1572511],[],696898752814783975769663789850015569997881,140,1572512⟩),u 107 0x29a5ddeba7651237ddd8afd70bfe0b43fb2c8899487e754d4b39259fcd02020129a04c48e4a2548b1b5e49e7aea877b0daa344038339f7f4c⟩
private def x289 : Box := ⟨(68,⟨[73,127,751,3967,49141,195967,524287,579583,1048447],[],21778099874704405472074311910708170006611,135,1048448⟩),u 114 0x8e9ff1636a3b37febfe84969f6e2fef5f544964081b8c0f89fee3ac699a6bfa00e0ccb41899512fc9e1f19aeff615bf72c7fec4d6bfcbf76009⟩
private def x290 : Box := ⟨(70,⟨[73,127,283,751,3967,8191,49141,195967,524287],[],83077080619711699006593633415867583,117,524288⟩),u 78 0x6e807067b5ba50aad59b54996a37dacbb6aaabd7df89e32fe82d36e1aa85f57070d0308cbf8e99e4f889⟩
private def x291 : Box := ⟨(65,⟨[127,751,1531,3967,524221,579583,1048573,1572511,38273023],[],2854495447846272337415514279259401347111428451,152,38273024⟩),u 130 0xf19f3bd9f67c3f1f5388b8e62040d66eeb218b9a5a8576860c2d55dad89a9ff33662599eebfc187159f8a8542d4e6bf23c35eefabf36f7eb46137bb8534d4feb19a21f3be⟩
private def x292 : Box := ⟨(65,⟨[127,751,1531,524221,579583,1048573,1572511,37067647],[],696898302104731440462393749279271918338717,140,37067648⟩),u 119 0x526cf6c2316ded4e6081ebfe83faffda094a9757652a5d2c4d94f644753fc67e10e3febe2a155ae4d7eb63a1d2c4ac0e9fabe77fdca3fa7ac0ff3379⟩
private def x293 : Box := ⟨(66,⟨[73,127,751,3967,49141,524221,579583,1048573,3135487],[],348449270909635454236148827886118787078187,139,3135488⟩),u 69 0x53f4f64df2c290928961810df96f1460431576347b4f14f72f74cddaba366ae82d5ffa⟩
private def x294 : Box := ⟨(67,⟨[73,127,751,1531,3967,524221,524287,579583,1572511],[],2722261662192885406168591862249876378519,132,1572512⟩),u 100 0xdd198760daa75c7d03bc3cd6da6ba0b59ba236d094487e14815214862e167a9048835ccdf69b71ba88d4b74daeac7edd3f3b659fa5c⟩
private def x295 : Box := ⟨(71,⟨[73,283,1531,3967,8191,49141,190753],[],2475894316711733294566681493,92,190754⟩),u 135 0x51e652ffd6efce7ee79c3c413ea8a11bc42633895df4b12eb52d0ae31226d9d25f4c33234647da5083ea5676f07352e43fdebac8de067f70bbb3f2a8727f6fdc85186d61f393⟩
private def x296 : Box := ⟨(71,⟨[73,127,283,751,1531,3967,8191,49141,131071],[],162259822616296253726746440749627,108,131072⟩),u 115 0x284305e0cc1383303e0ce402e0ce81f649419fcddebfa97a1eb5dadfbaffabe9d6cdb9d9dc627bff777e5832dc6ffde5add4f699a978ddc01e0cf774a01c19d8fff9ff7f7bddd5c⟩
private def x297 : Box := ⟨(71,⟨[73,127,283,751,1531,3967,49141,262111],[],39614365604871193447694501477,96,262112⟩),u 103 0x6fad3111e82e78443c4743809d8cff859ea8f4f0f6301f06605c19ea5b6597cf1fbb1ec2cc2974f7fb0bc80f067bf51f9f5ee5ef8529bb1a22403833f763b91⟩
private def x298 : Box := ⟨(71,⟨[73,127,283,751,1531,8191,49141,126943],[],39614204677777862898115711973,96,126944⟩),u 75 0x180f067a01c19fff4b278bede9b2fc16eedf5f46cbf56a414866c940e01510f9dc2fc69df7e2e7fd3⟩
private def x299 : Box := ⟨(69,⟨[73,751,1531,24571,71881,126943,131071,1048447],[],664614642547904479438775018863987481,120,1048448⟩),u 84 0x374ba10b7e3739fd8349584f1a1d29a66814beff80a0af6c18f5e287fdc27fdb06049f43fbf1b13c4c⟩
private def x300 : Box := ⟨(70,⟨[73,751,1531,8191,24571,71881,126943,131071],[],5192306847279724765374888935267993,113,131072⟩),u 123 0x1e93e6a9a89a7d7758826c2f13d949d3cee5996911edb16b1bd252d6a15a73ba750b1a3a3cc173da3b3bea1edf62943d699634a1614b77c266ad046c30f769cf77ff0803833⟩
private def x301 : Box := ⟨(70,⟨[73,751,3967,8191,24571,71881,131071,195967],[],20769285016189935903964983329981669,115,195968⟩),u 128 0x59d136d39a5a532e225902235baf103fb761578084e082e586ad845a2b5f945feb79615f8ff18d8c1840c2ec6e5186ddcaf9db3220f6e395d44db4e5dd28a6689ed1⟩
private def x302 : Box := ⟨(70,⟨[73,751,1531,3967,24571,71881,131071,262111],[],5192327940290562914744182797298457,113,262112⟩),u 108 0x7eee167e3deba306a7add3ffddb52c0e4327f6c22d414a1d84d8972974db5b726d16892beaefae2b6596596ea16f59f3627d7c63b5f529⟩
private def x303 : Box := ⟨(71,⟨[73,751,1531,8191,24571,71881,126943],[],39614459699550051234635342183,96,126944⟩),u 83 0x400e0ccbb73e5b803932ad0fd283f203db076184458425c6be247be37f60261f7c6e83ad81482b4e667e36⟩
private def x304 : Box := ⟨(70,⟨[283,751,1531,8191,24571,74167,126943,131071],[],20769236294774350817002398505359221,115,131072⟩),u 83 0xa1974b1ff6c2b1afd69a7c4bbba23763772ff72ec7130ac7b827f40521e7960f7daf978beb67b97ee3dc⟩
private def x305 : Box := ⟨(68,⟨[751,3967,8191,24571,74167,131071,195967,524287,579583],[],89203114104259891152984850312184175478148291,147,579584⟩),u 122 0x30f4bba8e4dc3eb5633de2daaecf5e33e7fb9f777f683b38fb776bd491b3b357505ec99dfba7a2a3cb05172b19971ee52f935e314baba1ac60f5f8c58de⟩
private def x306 : Box := ⟨(67,⟨[283,751,1531,3967,74167,131071,524221,524287,786271],[],696899213029655081968893541762092953633453,140,786272⟩),u 114 0x69776986af544975857637d2c9d256354a1eb0da1c60b9e5beffd7af1c2c0b9b1a5a96a5c62d6143b0d51872943b0d51af7ff437eec6de79⟩
private def x307 : Box := ⟨(65,⟨[751,1531,74167,131071,262111,579583,786271,1048573,2031103],[],730750865673774419528407549909926605025310022153,160,2031104⟩),u 123 0x2f0f10babbd6a5d3c955a72e9f664bf5fe047f98a4ddf52ddf52da4cffbadf5aa0a4ef72725352e0ae34e9d75d56bf8d7e585b789153cea5e393bebaf9⟩
private def x308 : Box := ⟨(69,⟨[283,751,1531,3967,24571,74167,131071,262111,524287],[],10889084824462820905952458277659710746123,134,524288⟩),u 90 0xf5d90038330dd8c650981eeb6fd3f50e9e3dad4eda73c75c942a5fadbfa9fab6c766c6230c1bcdebbbf4d19cae8520c709⟩
private def x309 : Box := ⟨(70,⟨[283,751,3967,8191,24571,74167,131071,195967],[],83077175687480390489683380803400593,117,195968⟩),u 134 0x92f4b636856195003833da697c7710ff38a0f52fff09eb196c6ca1fb5062d75bf1a43fb93f94a3ff635ee37fec3fd4bbfedf4fbf777ed57eefff7fa3001d011fdc⟩
private def x310 : Box := ⟨(71,⟨[283,751,1531,3967,8191,24571,74167,131071],[],649043747046862368866723764766549,110,131072⟩),u 84 0x2805c19eed9661ed9214bd43d6bb5b7f76c4f774a3f8b27f0aa1ffc08375c46ebadafac29803c198fff1baba624038339⟩
private def x311 : Box := ⟨(67,⟨[127,751,8191,24571,126943,131071,149503,195967,524287,579583],[],730751119095335632304585606935669449076300933877,160,579584⟩),u 121 0x12529b56eff4c86e2eee635aedffc3de877377b91bc74ffc697268ce38f731ee5d6a98e79f764cb575a854bbdeb8e9ff0b3c7fe33fa3e1c0cc4a6f5130653⟩
private def x312 : Box := ⟨(68,⟨[127,283,751,8191,24571,126943,131071,149503,195967,524287],[],356812685506614210462000656959908165161147177,149,524288⟩),u 90 0x9003833f1da7f435bef1c5d6754ea59607d289ff104fc7fe47b0f85fdaa386d440e383ddafdcd98d97b1f5ef89e32bfe⟩
private def x313 : Box := ⟨(63,⟨[127,283,1531,149503,524221,524287,786271,6152191,16248703,67108351],[],3064991099552313752336602655474291055599441920844699531,182,67108352⟩),u 134 0x465cf22ede4f9777fd7ffd72937f8dfbe3d5cba5ff65aeaff194faaf15673cd4fffe7fee1649fb97d448f09d7c94261cf835628c488ff377833ff54ffebb57d543f6acc⟩
private def x314 : Box := ⟨(62,⟨[127,283,1531,149503,524221,786271,6152191,16777183,67108351,259979263],[],1569275439976843887334305151073818231110059940009290103659,191,259979264⟩),u 105 0x4f1ee9770c58a9ff97c551ad8f74d00ff6d8d6ca86929252a95fe0a633f08a3377e557fadd8cfe23099d2bb7fb6bc6d4e3ae23319⟩
private def x315 : Box := ⟨(63,⟨[127,283,1531,126943,149503,524221,786271,6152191,16777183,67108351],[],766247776373535198420339774533339252184141851977629899,180,67108352⟩),u 109 0x43c44985678ee228f9a366b7791ab77e388e3559f2e9e5c989ed1e12edff7119f7f3f0335772f03d8d646d66f498d6585e3750ac1be900e0cfef1bee31c⟩
private def x316 : Box := ⟨(65,⟨[127,283,1531,126943,131071,149503,524221,524287,786271,6152191],[],46768056241676095437975613762603871096177263213931,166,6152192⟩),u 97 0x239213392932159d5ce43e0980f067330d9b3a51146543331d5d7f31a145ea5faedd79d40a57bbed5085a9e7ccc807067ff0f085ec2c9e⟩
private def x317 : Box := ⟨(64,⟨[127,283,751,24571,126943,149503,524221,1048573,3135487,4194271],[],23384026328273089530379166599973578272868693292753,165,4194272⟩),u 69 0x18643da7df56aa9f7d5aa0696061dbf1f88ea84e143b57cc8e34148441ef5d09c5b186⟩
private def x318 : Box := ⟨(66,⟨[127,283,751,1531,24571,126943,131071,149503,524221,1048573],[],356812124044282532237677667141015929621820789,149,1048574⟩),u 134 0x2c4601c19deb184bb16643d6d06119e0aef5d68c1ff49859ca16850fe88b0cc99c83db1510263772b761176943d61acb02321ac21190ffeeec29c2cfdeac2665fbedff85ff01546f1⟩
private def x319 : Box := ⟨(67,⟨[127,283,751,1531,24571,126943,131071,149503,524221,524287],[],178406232163907287312657593770163659271825191,148,524288⟩),u 135 0x1b479c26643a1d057c779ddf09cc7bf4f9f1d3ae2fa94c62736a4afe9dd8d7f495df1d776e5db9a2eeed7d90b8b2653223f2178bf45daebbb45bf7b753e15f8dec6ee77fdbeb901e0cc03833⟩
private def x320 : Box := ⟨(66,⟨[127,751,1531,24571,126943,131071,149503,262111,579583,1048573],[],365375681597779077293105173501342090752837296699,159,1048574⟩),u 96 0xb29bb60fef3afedb4f5fe792c926dab5ba86e357edddf772e7736e66f4318852b181eb477f7b878c1a4bc0abbefefd93⟩
private def x321 : Box := ⟨(68,⟨[127,283,751,1531,24571,126943,131071,149503,524221],[],340283532042387637520399311388921829593,129,524222⟩),u 122 0x6807067e9ee7efa3ce4dd686ee0b845dd2dffee3a97ebfb5e4eddabf69fdb83db4b11d124e356af5dcdf128c1a5a4bd26989a7f80a51dbf3635eefd3bf6b8e⟩
private def x322 : Box := ⟨(69,⟨[127,283,751,1531,24571,126943,131071,149503,262111],[],170142090582335057271855541665560306963,128,262112⟩),u 94 0x501e0cf764db9b8eef2eddf9a93fec9bad779dff17732b4db42d031de6fbd180fdc5340f9d775d3b634cbddfb79c7571c01c19cc⟩
private def x323 : Box := ⟨(64,⟨[73,127,751,24571,126943,131071,195967,524221,1048573,4636663],[],365375485265673269443008298251112765164540983123,159,4636664⟩),u 94 0x5c38d9647c936a8ee4fffd104ed0207ac10a96dab4344a0c297f1d373e3df02b08ac611b4e9f7752e1b8d2834b03436f71⟩
private def x324 : Box := ⟨(65,⟨[73,127,751,126943,131071,195967,524221,524287,579583,786271],[],730750895646620447888170557126081818096331689717,160,786272⟩),u 121 0x34aadc64d9af347ada961b8e892d52159aa4218357c0858bad8f10bfcfddb0f5fafed6e8416167aa743d6fda10b5909dd48c744905663a6a755f6dfb5d46⟩
private def x325 : Box := ⟨(70,⟨[127,283,751,1531,8191,24571,126943,131071,149503],[],5316960615769297946723978550242471603,123,149504⟩),u 123 0x468dc937dde85b71f8735cbf10ff1f7f4c474fc340f5d3d40a5fae3ad4d0ffb5ffe4f58c3def3033101e0cc3fe836720c29c0f84045c0c67f0b47ffffae4c03833f1⟩
private def x326 : Box := ⟨(70,⟨[73,127,283,751,8191,24571,126943,131071,195967],[],332310565503021704852371567711798961,119,195968⟩),u 97 0xbdbdd01e0ce4f1951f3b1470e8920a43626dab549b8dc77aeabbf751af9b03c6de6bf7de500706775dd6571a901a482905e542ee7bb9f1⟩
private def x327 : Box := ⟨(72,⟨[73,127,283,751,3967,8191,24571,48991],[],19807257136265582414181839567,95,48992⟩),u 129 0x87201f0661f3eb2fa2d9fdd50e195f8c2fc7f8d56300a1eb0c1da08edaea25d8a0d478ec05c1980f06740c8d5fd400b0b3b07638cecfa16c2dae38e7bdd5f4a0f2d616b179e36807067d3⟩
private def x328 : Box := ⟨(72,⟨[73,127,283,751,1531,3967,8191,49141],[],1237953648147158820232900037,91,49142⟩),u 114 0x11b307e0cc1b8339287446378c7333e631e1e6beea298701bee891ff5a41783304e0cc0f833b24094f074e62e329529d0692b128982b89f102e0ce9ff09ea3085b7d6b543695174a7a6bfa01e0cc03833⟩
private def x329 : Box := ⟨(72,⟨[73,127,283,751,1531,8191,24571,126943],[],19807505405622186550326634763,95,126944⟩),u 108 0x91180f0676507bd498cbff95f66a71f3f512f5f013f7ef52e36defdbfeb5df3ae7dffb84ffff9801c19cd852d1255dbf693dffe9bf3ffe6fdf9⟩
private def x330 : Box := ⟨(72,⟨[73,127,283,751,1531,3967,8191,24571,131071],[],81131562269897137834392600794837,107,131072⟩),u 99 0x5b0b6489e9766663e25ddddd40555eac7f9d5d6bba7bef4a866e809b9fee9c6f7df9b4f6bcf9ffdfbe0eca0e46d50b4cdfbf1⟩
private def x331 : Box := ⟨(72,⟨[73,751,1531,3967,8191,24571,71881],[],1237961617640319302740587527,91,71882⟩),u 92 0x2017067203a6e2d0be588bb3bcf11973c87f07bb79d7fff5b0aa334631e49ff196e2e6effdf9901e0cc03833ddff6faeed363ff7d3f1⟩
private def x332 : Box := ⟨(73,⟨[73,127,283,751,1531,3967,6143,16381],[],309488412805678402321201741,89,16382⟩),u 130 0x3101f833d06e0cec2d01783304e0cc31a3075fe0dba74db356285c2ff5369e7cfdff11dfed3d1fc4d6c1f6f8cf9f89700f83302e0cc07833d0c9b4ed34adfc2e02f7bb7fdf9e3b8fbb870a5f8e14803833⟩
private def x333 : Box := ⟨(73,⟨[73,127,283,751,1531,3967,8191,24571],[],618989420008217972201269547,90,24572⟩),u 93 0x27cc1b83305e0cc1383391c607c19d1503b557ffb19dca8563e8c34f1f8e9ed76f6f5fbf50f5bb9ffaf1a5a1a7b6bb0aeec602e0cfdfee00f06601c19dff1⟩
private def x334 : Box := ⟨(63,⟨[127,9343,126943,131071,195967,579583,1048573,1572511,49217527],[],46768053776924464818387677163060934439163498779621,166,49217528⟩),u 117 0x126d01a4b0f76d4d318ac7a909b1bd4a1fe709e1a94d99a75eab7bfa88c3b31952f12f41fd64f6c414aca1582fec3d6bfbbabad5d58deeebec6⟩
private def x335 : Box := ⟨(65,⟨[127,751,9343,126943,131071,195967,579583,1048573,1572511],[],713623997940210874036989821724662471639661773,150,1572512⟩),u 116 0x3e1ffe60070677a5478683c0fc2ffed77e82c2cc18fc3f7bda43d6b29b92450fd86f76359686b79d7636ec8a8f3c14846ec2b28343c4ac6fd10a1f386⟩
private def x336 : Box := ⟨(71,⟨[751,1531,3967,9343,49141,71881],[],38686095595243052646901217,86,71882⟩),u 134 0x5111f6f7a3b162ceb9f2ce1db8788ff105a6d29311bf1b4940f8a7ba11786ffbf4c463e3b61f939fb7e8c37a17daf6bfddb7f4a4c637ef4dfe38cb36ef4fdff11⟩
private def x337 : Box := ⟨(72,⟨[127,283,751,1531,3967,9343,49141],[],19343316895822686873892637,85,49142⟩),u 130 0x2803c19f9bbe7ec9f8f77f03df6d6d46b9d51b86a35a975ab66dde9f29ff7400e0cf43cbbb60520ac1ea5d6dd560761bdd85eb5b28ac4158404b4ba10437b1a46e34c⟩
private def x338 : Box := ⟨(74,⟨[127,283,751,1531,3967,6143,9343],[],2418062222808627530296951,82,9344⟩),u 110 0xf223d1bd97c0876b3752f1686f7a5a5f5bd445f55f29e286f7e87e9e8e3a1633cf033859a353d6a5203490561bff61db1018b7ef2e600e0cec6⟩
private def x339 : Box := ⟨(74,⟨[73,127,283,751,1531,3967,6143,8191],[],154753652969373774092727151,88,8192⟩),u 97 0x18809c19c807c1983a59b622e9642848febaa91020f2de7fd7bbaec7c902e0cfee87eeedf0ed62a27d8dc5f2edae37d332203c19ef604403833b2be666⟩
private def x340 : Box := ⟨(75,⟨[73,127,283,751,1531,3967,6143],[],18893133069145864252561,75,6144⟩),u 63 0x468f741ed035d28e6bc2a66a11c2d24468ddeaf37bb603e0cd302e0ccb4fc7ff0d337203c198070671⟩
private abbrev G (x : Box) (rs : List Box) :=
  ElevenCertifiedDefaults.test ElevenResidual283Memo.table ElevenSortedCatalogue.choices true (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
private def ticket (x : Box) (rs : List (Ticket true)) (ok : G x (rs.map Subtype.val)) : Ticket true :=
  give x rs (useExact ElevenSortedCatalogue.choices_eq_reference
    ((ElevenMemo.test_eq ElevenResidual283Memo.certified _ _ _ _ _ _).symm.trans ((ElevenFastBounds.quickTest_eq _ _ _ _ _ _ _).symm.trans ((ElevenCertifiedDefaults.test_eq ElevenResidual283Memo.certified _ _ _ _ _ _).symm.trans ok))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g0 : ((G x0 [] ∧ (G x1 [x0] ∧ G x2 [x1])) ∧ (G x3 [] ∧ (G x4 [x3] ∧ G x5 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c0 := ticket x0 [] g0.1.1
private def c1 := ticket x1 [c0] g0.1.2.1
private def c2 := ticket x2 [c1] g0.1.2.2
private def c3 := ticket x3 [] g0.2.1
private def c4 := ticket x4 [c3] g0.2.2.1
private def c5 := ticket x5 [] g0.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g6 : ((G x6 [] ∧ (G x7 [] ∧ G x8 [x5,x7,x4,x6])) ∧ (G x9 [] ∧ (G x10 [x9] ∧ G x11 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c6 := ticket x6 [] g6.1.1
private def c7 := ticket x7 [] g6.1.2.1
private def c8 := ticket x8 [c5,c7,c4,c6] g6.1.2.2
private def c9 := ticket x9 [] g6.2.1
private def c10 := ticket x10 [c9] g6.2.2.1
private def c11 := ticket x11 [] g6.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g12 : ((G x12 [] ∧ (G x13 [x10,x11] ∧ G x14 [x12,x13])) ∧ (G x15 [] ∧ (G x16 [x15] ∧ G x17 [x14]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c12 := ticket x12 [] g12.1.1
private def c13 := ticket x13 [c10,c11] g12.1.2.1
private def c14 := ticket x14 [c12,c13] g12.1.2.2
private def c15 := ticket x15 [] g12.2.1
private def c16 := ticket x16 [c15] g12.2.2.1
private def c17 := ticket x17 [c14] g12.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g18 : ((G x18 [] ∧ (G x19 [x18] ∧ G x20 [])) ∧ (G x21 [] ∧ (G x22 [] ∧ G x23 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c18 := ticket x18 [] g18.1.1
private def c19 := ticket x19 [c18] g18.1.2.1
private def c20 := ticket x20 [] g18.1.2.2
private def c21 := ticket x21 [] g18.2.1
private def c22 := ticket x22 [] g18.2.2.1
private def c23 := ticket x23 [] g18.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g24 : ((G x24 [] ∧ (G x25 [x21] ∧ G x26 [x23,x22])) ∧ (G x27 [x20] ∧ (G x28 [x24] ∧ G x29 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c24 := ticket x24 [] g24.1.1
private def c25 := ticket x25 [c21] g24.1.2.1
private def c26 := ticket x26 [c23,c22] g24.1.2.2
private def c27 := ticket x27 [c20] g24.2.1
private def c28 := ticket x28 [c24] g24.2.2.1
private def c29 := ticket x29 [] g24.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g30 : ((G x30 [] ∧ (G x31 [x30] ∧ G x32 [])) ∧ (G x33 [] ∧ (G x34 [] ∧ G x35 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c30 := ticket x30 [] g30.1.1
private def c31 := ticket x31 [c30] g30.1.2.1
private def c32 := ticket x32 [] g30.1.2.2
private def c33 := ticket x33 [] g30.2.1
private def c34 := ticket x34 [] g30.2.2.1
private def c35 := ticket x35 [] g30.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g36 : ((G x36 [] ∧ (G x37 [] ∧ G x38 [])) ∧ (G x39 [x37] ∧ (G x40 [] ∧ G x41 [x40]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c36 := ticket x36 [] g36.1.1
private def c37 := ticket x37 [] g36.1.2.1
private def c38 := ticket x38 [] g36.1.2.2
private def c39 := ticket x39 [c37] g36.2.1
private def c40 := ticket x40 [] g36.2.2.1
private def c41 := ticket x41 [c40] g36.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g42 : ((G x42 [] ∧ (G x43 [x38,x39] ∧ G x44 [x41,x42])) ∧ (G x45 [] ∧ (G x46 [] ∧ G x47 [x45]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c42 := ticket x42 [] g42.1.1
private def c43 := ticket x43 [c38,c39] g42.1.2.1
private def c44 := ticket x44 [c41,c42] g42.1.2.2
private def c45 := ticket x45 [] g42.2.1
private def c46 := ticket x46 [] g42.2.2.1
private def c47 := ticket x47 [c45] g42.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g48 : ((G x48 [] ∧ (G x49 [] ∧ G x50 [x49])) ∧ (G x51 [x50] ∧ (G x52 [x51] ∧ G x53 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c48 := ticket x48 [] g48.1.1
private def c49 := ticket x49 [] g48.1.2.1
private def c50 := ticket x50 [c49] g48.1.2.2
private def c51 := ticket x51 [c50] g48.2.1
private def c52 := ticket x52 [c51] g48.2.2.1
private def c53 := ticket x53 [] g48.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g54 : ((G x54 [x48] ∧ (G x55 [x52,x53,x54] ∧ G x56 [])) ∧ (G x57 [] ∧ (G x58 [x57] ∧ G x59 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c54 := ticket x54 [c48] g54.1.1
private def c55 := ticket x55 [c52,c53,c54] g54.1.2.1
private def c56 := ticket x56 [] g54.1.2.2
private def c57 := ticket x57 [] g54.2.1
private def c58 := ticket x58 [c57] g54.2.2.1
private def c59 := ticket x59 [] g54.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g60 : ((G x60 [x58] ∧ (G x61 [x34,x36,x35] ∧ G x62 [x59,x60])) ∧ (G x63 [x56,x55] ∧ (G x64 [x44,x43] ∧ G x65 [x32,x33]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c60 := ticket x60 [c58] g60.1.1
private def c61 := ticket x61 [c34,c36,c35] g60.1.2.1
private def c62 := ticket x62 [c59,c60] g60.1.2.2
private def c63 := ticket x63 [c56,c55] g60.2.1
private def c64 := ticket x64 [c44,c43] g60.2.2.1
private def c65 := ticket x65 [c32,c33] g60.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g66 : ((G x66 [x62,x63,x46,x47,x64,x61] ∧ (G x67 [] ∧ G x68 [x66,x65])) ∧ (G x69 [x31,x29,x28,x26,x25,x27] ∧ (G x70 [x19] ∧ G x71 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c66 := ticket x66 [c62,c63,c46,c47,c64,c61] g66.1.1
private def c67 := ticket x67 [] g66.1.2.1
private def c68 := ticket x68 [c66,c65] g66.1.2.2
private def c69 := ticket x69 [c31,c29,c28,c26,c25,c27] g66.2.1
private def c70 := ticket x70 [c19] g66.2.2.1
private def c71 := ticket x71 [] g66.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g72 : ((G x72 [] ∧ (G x73 [] ∧ G x74 [])) ∧ (G x75 [] ∧ (G x76 [x73,x71,x72] ∧ G x77 [x74,x75]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c72 := ticket x72 [] g72.1.1
private def c73 := ticket x73 [] g72.1.2.1
private def c74 := ticket x74 [] g72.1.2.2
private def c75 := ticket x75 [] g72.2.1
private def c76 := ticket x76 [c73,c71,c72] g72.2.2.1
private def c77 := ticket x77 [c74,c75] g72.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g78 : ((G x78 [] ∧ (G x79 [] ∧ G x80 [x79])) ∧ (G x81 [] ∧ (G x82 [] ∧ G x83 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c78 := ticket x78 [] g78.1.1
private def c79 := ticket x79 [] g78.1.2.1
private def c80 := ticket x80 [c79] g78.1.2.2
private def c81 := ticket x81 [] g78.2.1
private def c82 := ticket x82 [] g78.2.2.1
private def c83 := ticket x83 [] g78.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g84 : ((G x84 [x83] ∧ (G x85 [] ∧ G x86 [x82,x80,x81])) ∧ (G x87 [] ∧ (G x88 [x85,x84,x86,x87] ∧ G x89 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c84 := ticket x84 [c83] g84.1.1
private def c85 := ticket x85 [] g84.1.2.1
private def c86 := ticket x86 [c82,c80,c81] g84.1.2.2
private def c87 := ticket x87 [] g84.2.1
private def c88 := ticket x88 [c85,c84,c86,c87] g84.2.2.1
private def c89 := ticket x89 [] g84.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g90 : ((G x90 [x88] ∧ (G x91 [x89,x90] ∧ G x92 [])) ∧ (G x93 [] ∧ (G x94 [] ∧ G x95 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c90 := ticket x90 [c88] g90.1.1
private def c91 := ticket x91 [c89,c90] g90.1.2.1
private def c92 := ticket x92 [] g90.1.2.2
private def c93 := ticket x93 [] g90.2.1
private def c94 := ticket x94 [] g90.2.2.1
private def c95 := ticket x95 [] g90.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g96 : ((G x96 [x93,x92,x94,x95] ∧ (G x97 [x67,x68,x69,x70] ∧ G x98 [])) ∧ (G x99 [] ∧ (G x100 [] ∧ G x101 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c96 := ticket x96 [c93,c92,c94,c95] g96.1.1
private def c97 := ticket x97 [c67,c68,c69,c70] g96.1.2.1
private def c98 := ticket x98 [] g96.1.2.2
private def c99 := ticket x99 [] g96.2.1
private def c100 := ticket x100 [] g96.2.2.1
private def c101 := ticket x101 [] g96.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g102 : ((G x102 [x100,x101] ∧ (G x103 [] ∧ G x104 [x96,x91,x77,x76,x78,x97])) ∧ (G x105 [] ∧ (G x106 [x16,x17] ∧ G x107 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c102 := ticket x102 [c100,c101] g102.1.1
private def c103 := ticket x103 [] g102.1.2.1
private def c104 := ticket x104 [c96,c91,c77,c76,c78,c97] g102.1.2.2
private def c105 := ticket x105 [] g102.2.1
private def c106 := ticket x106 [c16,c17] g102.2.2.1
private def c107 := ticket x107 [] g102.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g108 : ((G x108 [] ∧ (G x109 [] ∧ G x110 [])) ∧ (G x111 [x110] ∧ (G x112 [x111] ∧ G x113 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c108 := ticket x108 [] g108.1.1
private def c109 := ticket x109 [] g108.1.2.1
private def c110 := ticket x110 [] g108.1.2.2
private def c111 := ticket x111 [c110] g108.2.1
private def c112 := ticket x112 [c111] g108.2.2.1
private def c113 := ticket x113 [] g108.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g114 : ((G x114 [] ∧ (G x115 [] ∧ G x116 [])) ∧ (G x117 [] ∧ (G x118 [x115,x114,x113,x116] ∧ G x119 [x112,x109,x108]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c114 := ticket x114 [] g114.1.1
private def c115 := ticket x115 [] g114.1.2.1
private def c116 := ticket x116 [] g114.1.2.2
private def c117 := ticket x117 [] g114.2.1
private def c118 := ticket x118 [c115,c114,c113,c116] g114.2.2.1
private def c119 := ticket x119 [c112,c109,c108] g114.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g120 : ((G x120 [] ∧ (G x121 [] ∧ G x122 [x121])) ∧ (G x123 [x117,x118,x119] ∧ (G x124 [] ∧ G x125 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c120 := ticket x120 [] g120.1.1
private def c121 := ticket x121 [] g120.1.2.1
private def c122 := ticket x122 [c121] g120.1.2.2
private def c123 := ticket x123 [c117,c118,c119] g120.2.1
private def c124 := ticket x124 [] g120.2.2.1
private def c125 := ticket x125 [] g120.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g126 : ((G x126 [x125] ∧ (G x127 [] ∧ G x128 [x127])) ∧ (G x129 [x126,x124] ∧ (G x130 [] ∧ G x131 [x128,x129]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c126 := ticket x126 [c125] g126.1.1
private def c127 := ticket x127 [] g126.1.2.1
private def c128 := ticket x128 [c127] g126.1.2.2
private def c129 := ticket x129 [c126,c124] g126.2.1
private def c130 := ticket x130 [] g126.2.2.1
private def c131 := ticket x131 [c128,c129] g126.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g132 : ((G x132 [x130,x131] ∧ (G x133 [] ∧ G x134 [])) ∧ (G x135 [] ∧ (G x136 [] ∧ G x137 [x135,x134]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c132 := ticket x132 [c130,c131] g132.1.1
private def c133 := ticket x133 [] g132.1.2.1
private def c134 := ticket x134 [] g132.1.2.2
private def c135 := ticket x135 [] g132.2.1
private def c136 := ticket x136 [] g132.2.2.1
private def c137 := ticket x137 [c135,c134] g132.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g138 : ((G x138 [] ∧ (G x139 [x136,x137] ∧ G x140 [x133])) ∧ (G x141 [x138] ∧ (G x142 [x141,x139,x140] ∧ G x143 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c138 := ticket x138 [] g138.1.1
private def c139 := ticket x139 [c136,c137] g138.1.2.1
private def c140 := ticket x140 [c133] g138.1.2.2
private def c141 := ticket x141 [c138] g138.2.1
private def c142 := ticket x142 [c141,c139,c140] g138.2.2.1
private def c143 := ticket x143 [] g138.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g144 : ((G x144 [x143,x142] ∧ (G x145 [x122,x120,x123] ∧ G x146 [])) ∧ (G x147 [] ∧ (G x148 [x147] ∧ G x149 [x148]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c144 := ticket x144 [c143,c142] g144.1.1
private def c145 := ticket x145 [c122,c120,c123] g144.1.2.1
private def c146 := ticket x146 [] g144.1.2.2
private def c147 := ticket x147 [] g144.2.1
private def c148 := ticket x148 [c147] g144.2.2.1
private def c149 := ticket x149 [c148] g144.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g150 : ((G x150 [] ∧ (G x151 [] ∧ G x152 [])) ∧ (G x153 [x151] ∧ (G x154 [] ∧ G x155 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c150 := ticket x150 [] g150.1.1
private def c151 := ticket x151 [] g150.1.2.1
private def c152 := ticket x152 [] g150.1.2.2
private def c153 := ticket x153 [c151] g150.2.1
private def c154 := ticket x154 [] g150.2.2.1
private def c155 := ticket x155 [] g150.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g156 : ((G x156 [x154,x152,x153] ∧ (G x157 [x155] ∧ G x158 [])) ∧ (G x159 [] ∧ (G x160 [x159,x158] ∧ G x161 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c156 := ticket x156 [c154,c152,c153] g156.1.1
private def c157 := ticket x157 [c155] g156.1.2.1
private def c158 := ticket x158 [] g156.1.2.2
private def c159 := ticket x159 [] g156.2.1
private def c160 := ticket x160 [c159,c158] g156.2.2.1
private def c161 := ticket x161 [] g156.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g162 : ((G x162 [x150,x149] ∧ (G x163 [x161,x160] ∧ G x164 [])) ∧ (G x165 [] ∧ (G x166 [] ∧ G x167 [x164]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c162 := ticket x162 [c150,c149] g162.1.1
private def c163 := ticket x163 [c161,c160] g162.1.2.1
private def c164 := ticket x164 [] g162.1.2.2
private def c165 := ticket x165 [] g162.2.1
private def c166 := ticket x166 [] g162.2.2.1
private def c167 := ticket x167 [c164] g162.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g168 : ((G x168 [] ∧ (G x169 [x168] ∧ G x170 [x165,x166,x167])) ∧ (G x171 [] ∧ (G x172 [] ∧ G x173 [x169,x170,x163,x157,x156,x162]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c168 := ticket x168 [] g168.1.1
private def c169 := ticket x169 [c168] g168.1.2.1
private def c170 := ticket x170 [c165,c166,c167] g168.1.2.2
private def c171 := ticket x171 [] g168.2.1
private def c172 := ticket x172 [] g168.2.2.1
private def c173 := ticket x173 [c169,c170,c163,c157,c156,c162] g168.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g174 : ((G x174 [x171] ∧ (G x175 [] ∧ G x176 [])) ∧ (G x177 [] ∧ (G x178 [x176,x175,x177] ∧ G x179 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c174 := ticket x174 [c171] g174.1.1
private def c175 := ticket x175 [] g174.1.2.1
private def c176 := ticket x176 [] g174.1.2.2
private def c177 := ticket x177 [] g174.2.1
private def c178 := ticket x178 [c176,c175,c177] g174.2.2.1
private def c179 := ticket x179 [] g174.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g180 : ((G x180 [] ∧ (G x181 [x180] ∧ G x182 [x181])) ∧ (G x183 [x179] ∧ (G x184 [x178] ∧ G x185 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c180 := ticket x180 [] g180.1.1
private def c181 := ticket x181 [c180] g180.1.2.1
private def c182 := ticket x182 [c181] g180.1.2.2
private def c183 := ticket x183 [c179] g180.2.1
private def c184 := ticket x184 [c178] g180.2.2.1
private def c185 := ticket x185 [] g180.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g186 : ((G x186 [x182,x183,x184] ∧ (G x187 [] ∧ G x188 [])) ∧ (G x189 [x187] ∧ (G x190 [] ∧ G x191 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c186 := ticket x186 [c182,c183,c184] g186.1.1
private def c187 := ticket x187 [] g186.1.2.1
private def c188 := ticket x188 [] g186.1.2.2
private def c189 := ticket x189 [c187] g186.2.1
private def c190 := ticket x190 [] g186.2.2.1
private def c191 := ticket x191 [] g186.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g192 : ((G x192 [] ∧ (G x193 [] ∧ G x194 [x190,x191])) ∧ (G x195 [] ∧ (G x196 [] ∧ G x197 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c192 := ticket x192 [] g192.1.1
private def c193 := ticket x193 [] g192.1.2.1
private def c194 := ticket x194 [c190,c191] g192.1.2.2
private def c195 := ticket x195 [] g192.2.1
private def c196 := ticket x196 [] g192.2.2.1
private def c197 := ticket x197 [] g192.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g198 : ((G x198 [] ∧ (G x199 [x197,x198] ∧ G x200 [])) ∧ (G x201 [] ∧ (G x202 [] ∧ G x203 [x201,x200,x199]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c198 := ticket x198 [] g198.1.1
private def c199 := ticket x199 [c197,c198] g198.1.2.1
private def c200 := ticket x200 [] g198.1.2.2
private def c201 := ticket x201 [] g198.2.1
private def c202 := ticket x202 [] g198.2.2.1
private def c203 := ticket x203 [c201,c200,c199] g198.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g204 : ((G x204 [] ∧ (G x205 [x202,x203] ∧ G x206 [])) ∧ (G x207 [] ∧ (G x208 [] ∧ G x209 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c204 := ticket x204 [] g204.1.1
private def c205 := ticket x205 [c202,c203] g204.1.2.1
private def c206 := ticket x206 [] g204.1.2.2
private def c207 := ticket x207 [] g204.2.1
private def c208 := ticket x208 [] g204.2.2.1
private def c209 := ticket x209 [] g204.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g210 : ((G x210 [x208,x209] ∧ (G x211 [x210] ∧ G x212 [])) ∧ (G x213 [x188,x189] ∧ (G x214 [x196,x195,x192,x194,x193] ∧ G x215 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c210 := ticket x210 [c208,c209] g210.1.1
private def c211 := ticket x211 [c210] g210.1.2.1
private def c212 := ticket x212 [] g210.1.2.2
private def c213 := ticket x213 [c188,c189] g210.2.1
private def c214 := ticket x214 [c196,c195,c192,c194,c193] g210.2.2.1
private def c215 := ticket x215 [] g210.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g216 : ((G x216 [x211] ∧ (G x217 [] ∧ G x218 [])) ∧ (G x219 [x218] ∧ (G x220 [] ∧ G x221 [x219]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c216 := ticket x216 [c211] g216.1.1
private def c217 := ticket x217 [] g216.1.2.1
private def c218 := ticket x218 [] g216.1.2.2
private def c219 := ticket x219 [c218] g216.2.1
private def c220 := ticket x220 [] g216.2.2.1
private def c221 := ticket x221 [c219] g216.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g222 : ((G x222 [] ∧ (G x223 [x222] ∧ G x224 [])) ∧ (G x225 [] ∧ (G x226 [] ∧ G x227 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c222 := ticket x222 [] g222.1.1
private def c223 := ticket x223 [c222] g222.1.2.1
private def c224 := ticket x224 [] g222.1.2.2
private def c225 := ticket x225 [] g222.2.1
private def c226 := ticket x226 [] g222.2.2.1
private def c227 := ticket x227 [] g222.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g228 : ((G x228 [x217] ∧ (G x229 [x225,x223,x224,x226] ∧ G x230 [])) ∧ (G x231 [] ∧ (G x232 [] ∧ G x233 [x232]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c228 := ticket x228 [c217] g228.1.1
private def c229 := ticket x229 [c225,c223,c224,c226] g228.1.2.1
private def c230 := ticket x230 [] g228.1.2.2
private def c231 := ticket x231 [] g228.2.1
private def c232 := ticket x232 [] g228.2.2.1
private def c233 := ticket x233 [c232] g228.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g234 : ((G x234 [x231] ∧ (G x235 [] ∧ G x236 [x233])) ∧ (G x237 [] ∧ (G x238 [] ∧ G x239 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c234 := ticket x234 [c231] g234.1.1
private def c235 := ticket x235 [] g234.1.2.1
private def c236 := ticket x236 [c233] g234.1.2.2
private def c237 := ticket x237 [] g234.2.1
private def c238 := ticket x238 [] g234.2.2.1
private def c239 := ticket x239 [] g234.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g240 : ((G x240 [x238,x237] ∧ (G x241 [x239] ∧ G x242 [])) ∧ (G x243 [x241,x240] ∧ (G x244 [] ∧ G x245 [x244]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c240 := ticket x240 [c238,c237] g240.1.1
private def c241 := ticket x241 [c239] g240.1.2.1
private def c242 := ticket x242 [] g240.1.2.2
private def c243 := ticket x243 [c241,c240] g240.2.1
private def c244 := ticket x244 [] g240.2.2.1
private def c245 := ticket x245 [c244] g240.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g246 : ((G x246 [x245,x242,x243] ∧ (G x247 [] ∧ G x248 [x247])) ∧ (G x249 [x248] ∧ (G x250 [x227,x230,x229,x220,x221,x228] ∧ G x251 [x216,x215,x206,x204,x205,x207,x214,x213,x212]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c246 := ticket x246 [c245,c242,c243] g246.1.1
private def c247 := ticket x247 [] g246.1.2.1
private def c248 := ticket x248 [c247] g246.1.2.2
private def c249 := ticket x249 [c248] g246.2.1
private def c250 := ticket x250 [c227,c230,c229,c220,c221,c228] g246.2.2.1
private def c251 := ticket x251 [c216,c215,c206,c204,c205,c207,c214,c213,c212] g246.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g252 : ((G x252 [x246,x236,x235,x234] ∧ (G x253 [] ∧ G x254 [x253])) ∧ (G x255 [] ∧ (G x256 [] ∧ G x257 [x255]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c252 := ticket x252 [c246,c236,c235,c234] g252.1.1
private def c253 := ticket x253 [] g252.1.2.1
private def c254 := ticket x254 [c253] g252.1.2.2
private def c255 := ticket x255 [] g252.2.1
private def c256 := ticket x256 [] g252.2.2.1
private def c257 := ticket x257 [c255] g252.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g258 : ((G x258 [x256,x257] ∧ (G x259 [] ∧ G x260 [x258])) ∧ (G x261 [] ∧ (G x262 [x261] ∧ G x263 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c258 := ticket x258 [c256,c257] g258.1.1
private def c259 := ticket x259 [] g258.1.2.1
private def c260 := ticket x260 [c258] g258.1.2.2
private def c261 := ticket x261 [] g258.2.1
private def c262 := ticket x262 [c261] g258.2.2.1
private def c263 := ticket x263 [] g258.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g264 : ((G x264 [] ∧ (G x265 [] ∧ G x266 [x264])) ∧ (G x267 [x263] ∧ (G x268 [x259,x260,x254] ∧ G x269 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c264 := ticket x264 [] g264.1.1
private def c265 := ticket x265 [] g264.1.2.1
private def c266 := ticket x266 [c264] g264.1.2.2
private def c267 := ticket x267 [c263] g264.2.1
private def c268 := ticket x268 [c259,c260,c254] g264.2.2.1
private def c269 := ticket x269 [] g264.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g270 : ((G x270 [] ∧ (G x271 [] ∧ G x272 [])) ∧ (G x273 [x272] ∧ (G x274 [x271,x270] ∧ G x275 [x269,x265,x266,x267,x262,x268]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c270 := ticket x270 [] g270.1.1
private def c271 := ticket x271 [] g270.1.2.1
private def c272 := ticket x272 [] g270.1.2.2
private def c273 := ticket x273 [c272] g270.2.1
private def c274 := ticket x274 [c271,c270] g270.2.2.1
private def c275 := ticket x275 [c269,c265,c266,c267,c262,c268] g270.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g276 : ((G x276 [] ∧ (G x277 [x276] ∧ G x278 [x273,x274,x275])) ∧ (G x279 [] ∧ (G x280 [] ∧ G x281 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c276 := ticket x276 [] g276.1.1
private def c277 := ticket x277 [c276] g276.1.2.1
private def c278 := ticket x278 [c273,c274,c275] g276.1.2.2
private def c279 := ticket x279 [] g276.2.1
private def c280 := ticket x280 [] g276.2.2.1
private def c281 := ticket x281 [] g276.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g282 : ((G x282 [] ∧ (G x283 [] ∧ G x284 [])) ∧ (G x285 [x282,x281,x279,x280,x283] ∧ (G x286 [] ∧ G x287 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c282 := ticket x282 [] g282.1.1
private def c283 := ticket x283 [] g282.1.2.1
private def c284 := ticket x284 [] g282.1.2.2
private def c285 := ticket x285 [c282,c281,c279,c280,c283] g282.2.1
private def c286 := ticket x286 [] g282.2.2.1
private def c287 := ticket x287 [] g282.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g288 : ((G x288 [x287] ∧ (G x289 [x288] ∧ G x290 [x289])) ∧ (G x291 [] ∧ (G x292 [] ∧ G x293 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c288 := ticket x288 [c287] g288.1.1
private def c289 := ticket x289 [c288] g288.1.2.1
private def c290 := ticket x290 [c289] g288.1.2.2
private def c291 := ticket x291 [] g288.2.1
private def c292 := ticket x292 [] g288.2.2.1
private def c293 := ticket x293 [] g288.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g294 : ((G x294 [] ∧ (G x295 [] ∧ G x296 [x277,x278,x249,x252,x250,x251])) ∧ (G x297 [x294,x293,x291,x292] ∧ (G x298 [x185,x186] ∧ G x299 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c294 := ticket x294 [] g294.1.1
private def c295 := ticket x295 [] g294.1.2.1
private def c296 := ticket x296 [c277,c278,c249,c252,c250,c251] g294.1.2.2
private def c297 := ticket x297 [c294,c293,c291,c292] g294.2.1
private def c298 := ticket x298 [c185,c186] g294.2.2.1
private def c299 := ticket x299 [] g294.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g300 : ((G x300 [x299] ∧ (G x301 [] ∧ G x302 [])) ∧ (G x303 [x300] ∧ (G x304 [] ∧ G x305 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c300 := ticket x300 [c299] g300.1.1
private def c301 := ticket x301 [] g300.1.2.1
private def c302 := ticket x302 [] g300.1.2.2
private def c303 := ticket x303 [c300] g300.2.1
private def c304 := ticket x304 [] g300.2.2.1
private def c305 := ticket x305 [] g300.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g306 : ((G x306 [] ∧ (G x307 [] ∧ G x308 [x307])) ∧ (G x309 [x305] ∧ (G x310 [x308,x306,x309] ∧ G x311 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c306 := ticket x306 [] g306.1.1
private def c307 := ticket x307 [] g306.1.2.1
private def c308 := ticket x308 [c307] g306.1.2.2
private def c309 := ticket x309 [c305] g306.2.1
private def c310 := ticket x310 [c308,c306,c309] g306.2.2.1
private def c311 := ticket x311 [] g306.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g312 : ((G x312 [x311] ∧ (G x313 [] ∧ G x314 [])) ∧ (G x315 [x314] ∧ (G x316 [x315,x313] ∧ G x317 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c312 := ticket x312 [c311] g312.1.1
private def c313 := ticket x313 [] g312.1.2.1
private def c314 := ticket x314 [] g312.1.2.2
private def c315 := ticket x315 [c314] g312.2.1
private def c316 := ticket x316 [c315,c313] g312.2.2.1
private def c317 := ticket x317 [] g312.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g318 : ((G x318 [x317] ∧ (G x319 [x318,x316] ∧ G x320 [])) ∧ (G x321 [x319] ∧ (G x322 [x320,x321] ∧ G x323 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c318 := ticket x318 [c317] g318.1.1
private def c319 := ticket x319 [c318,c316] g318.1.2.1
private def c320 := ticket x320 [] g318.1.2.2
private def c321 := ticket x321 [c319] g318.2.1
private def c322 := ticket x322 [c320,c321] g318.2.2.1
private def c323 := ticket x323 [] g318.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g324 : ((G x324 [] ∧ (G x325 [x322,x312] ∧ G x326 [x323,x324])) ∧ (G x327 [x172,x174,x173,x146] ∧ (G x328 [x297,x290,x286,x295,x284,x285,x296,x298] ∧ G x329 [x326,x325]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c324 := ticket x324 [] g324.1.1
private def c325 := ticket x325 [c322,c312] g324.1.2.1
private def c326 := ticket x326 [c323,c324] g324.1.2.2
private def c327 := ticket x327 [c172,c174,c173,c146] g324.2.1
private def c328 := ticket x328 [c297,c290,c286,c295,c284,c285,c296,c298] g324.2.2.1
private def c329 := ticket x329 [c326,c325] g324.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g330 : ((G x330 [] ∧ (G x331 [x302,x301,x303] ∧ G x332 [x107,x105,x103,x102,x99,x98,x104,x106])) ∧ (G x333 [x330,x329,x310,x304,x331,x328,x327] ∧ (G x334 [] ∧ G x335 [x334]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c330 := ticket x330 [] g330.1.1
private def c331 := ticket x331 [c302,c301,c303] g330.1.2.1
private def c332 := ticket x332 [c107,c105,c103,c102,c99,c98,c104,c106] g330.1.2.2
private def c333 := ticket x333 [c330,c329,c310,c304,c331,c328,c327] g330.2.1
private def c334 := ticket x334 [] g330.2.2.1
private def c335 := ticket x335 [c334] g330.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g336 : ((G x336 [] ∧ G x337 [x335,x336]) ∧ (G x338 [x337] ∧ (G x339 [x333,x144,x132,x145,x332] ∧ G x340 [x338,x339,x8,x2]))) := ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c336 := ticket x336 [] g336.1.1
private def c337 := ticket x337 [c335,c336] g336.1.2
private def c338 := ticket x338 [c337] g336.2.1
private def c339 := ticket x339 [c333,c144,c132,c145,c332] g336.2.2.1
private def c340 := ticket x340 [c338,c339,c8,c2] g336.2.2.2
theorem dead1531_3967_6143 : Closed true (75,⟨[73,127,283,751,1531,3967,6143],[],18893133069145864252561,75,6144⟩) := c340.property
end OMA.ElevenResidual283Trees

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2_H2_R1.H4 :=
  OMA.ElevenDeep6143.registered
    OMA.ElevenResidual283Trees.dead1531_3967_6143
