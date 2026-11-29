import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2

/-! Classification for the minimum-283 balance.
The 14 competing prime forests are exhausted by verified integer cuts. The
two surviving prefixes are 283,383,751 and 283,383,991. This uses the
normalization in PR 109296 and the checked dyadic rows of PR 67114. -/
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

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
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

/-! A normalized 283-minimum solution must realize one of two prime forests. -/
namespace OMA.ElevenResidual283
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenGuidedFullChunks

def parts (singles : Bool) : List Nat := if singles then [1,1] else [2]
def origin (singles : Bool) : Node := ⟨[31,47,71,73,127],parts singles,2218299157881,42,128⟩

end OMA.ElevenResidual283

/-! Extract a short, exhaustive list of possible minima after a verified tail cut. -/
namespace OMA.Eleven283Prefix
open Finset ElevenCensusReplay ElevenReplayCap ElevenPartitionBridge ElevenReplaySound
  ElevenParentRapid ElevenParentRapid.GuidedFull
private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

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


theorem next_in_prefix {s : Node} {a C n : Nat} {S : Finset Nat} {rich : Bool} {codes : List Nat}
    (real : Realizes true a s S) (ha : 262≤a) (below : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos)) (wide : ceiling s≤C)
    (lim : C+1<2^128)
    (cut : (match (choices true s (floor s) C).drop n with
            | []=>true | x::xs=>ceiling s<x || ElevenParentRapid.GuidedFull.failure s C rich codes x xs)=true) :
    ∃p∈(choices true s (floor s) C).take n,p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  obtain ⟨p,hm,hp,least,short⟩ := next_live real ha below gap (by omega)
  obtain ⟨low,hi⟩ := choice_bounds hm
  have raw := mem_candidates real.state hp least s.openPrimes real.nodup rfl low (hi.trans wide) lim.le
  have mem := choice_mem real hp raw short
  have cat := choices_catalog (present:=true) real.state real.nodup (real.first_two.trans (le_max_left _ _))
    (fun q hq=>low.trans (least q hq)) lim (fun q hq rw bound=>choice_mem real hq rw bound)
  exact ⟨p,take_covers real ha hp least hi wide n _ mem cat cut,hp,least,short⟩

end OMA.Eleven283Prefix

/-! Concrete candidate prefixes and their least-element property. -/
namespace OMA.Eleven283ClassChoices
open Finset ElevenCensusReplay ElevenReplaySound Eleven283Prefix ElevenResidual283
theorem pick0 {a : Nat} {S : Finset Nat} (real : Realizes true a (after (origin true) 283) S) (ha : 262≤a) :
    ∃p∈([383,563,743,751,761,991] : List Nat),p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have h := next_in_prefix (C:=13888) (n:=6) (rich:=false) (codes:=[1,0,61,7,13])
    real ha (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have e : (choices true (after (origin true) 283) (floor (after (origin true) 283)) 13888).take 6 = [383,563,743,751,761,991] := by decide +kernel
  rw [e] at h
  exact h
theorem pick1 {a : Nat} {S : Finset Nat} (real : Realizes true a (after (after (origin true) 283) 383) S) (ha : 262≤a) :
    ∃p∈([563,743,751,761,991,1487,1523,1531,1697,2297] : List Nat),p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have h := next_in_prefix (C:=6953) (n:=10) (rich:=false) (codes:=[1,0,0,0,19,0])
    real ha (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have e : (choices true (after (after (origin true) 283) 383) (floor (after (after (origin true) 283) 383)) 6953).take 10 = [563,743,751,761,991,1487,1523,1531,1697,2297] := by decide +kernel
  rw [e] at h
  exact h
end OMA.Eleven283ClassChoices

/-! Prime-forest certificates for every competing prefix of the minimum-283 balance. -/
namespace OMA.Eleven283Classification
open ElevenCensusReplay ElevenGuidedFullChunks
private def x0 : Box := ⟨(80,⟨[31,47,73,127,283],[2],8841952981413,44,284⟩),(unpack 5 0x15f854c4007eb40d06a4101080d20)⟩
private def x1 : Box := ⟨(73,⟨[73,127,283,563,48991,63487,262111],[],309485917362949685326850281,89,262112⟩),(unpack 58 0x11f57a1802ff5e403de1417fb141019f5ac588093c23e71462418f51ef8a26815e843057b180181000840400210100c0b1620108080042020015e8402bd840400162c00b57b08165e84021141e4002cc50052c93c63e2c214b7b0017c63c127cc509c5063dec4103980212f22482bd04520f610a3504040b02c5045208b1050f41010050f41009c402418f58a0852c63e2c2b147c004184001e4407e11f9093df02017e4d610102847c96a0002fc5e802be53e023e7160015e2820017e242143d02414f20)⟩
private def x2 : Box := ⟨(73,⟨[283,563,8191,48991,74167,253951],[],309486581380562976726379081,89,253952⟩),(unpack 61 0xe180fdac610cc20026621282fe93e85208fa9ec0206c212823f2d60501e44a3079116217f97c1004f95e424807e7a08c7a449e07e7e01231e11f57b088f802fcbd0c0be07a082f80f43302fac49efe1083204405ac50427c058a0820702014262c005f11f0c78f819017c3c85202fad160719a7208f7d85f831e7e00017e5ec23b42e41001f9e820e3720a80f21284a28011f2af16f82fcbe80108fa5ec2582fcaf415017eb7b0817c0f4105f123d0cc0be0f42011494b3d01407a0008a4a2d140505a28008f947a1480be1e449017c7a08a08b08808102405f114002fc1ec2017c3c84902f88a00c7847c53d05617e0f612417c3c84b905f1140957063cf60)⟩
private def x3 : Box := ⟨(70,⟨[127,283,563,48991,149503,253951,262111,4194271],[],10633825977586989694318663310414473153,124,4194272⟩),(unpack 60 0x23e902f8c791420bf0529f18f8b18157162101b88420e704018f033f72f61083084506f4023f0bf03de2feb14208f8905f450d60be13183101c44021011c42914790010810803f4914150c79363df18103f2c918f8a08496e3020162c00ff02c50c204081607e04c8020408816e5160051e4207e136f61015e8002bc8920af41141140483fc2c50120be0f41141e826387308084104081617e15e801fe3be0be05fc2fe2c209f11f05f0f6008f811df98a12c1bf85f82fc68851cf601426284e607208c43b9043112f9e18033ee06e410c2bc84b3356280018f11f58a084f9278c7811f05f8c080fee43d8017e5077ee30201624411f2ff017e0bf181017c47c3d0063c47cd7c05f82fc60520be0f40)⟩
private def x4 : Box := ⟨(69,⟨[127,563,8191,48991,149503,253951,524287,579583,4194271],[],356812055762589144098652852066526858649583091,149,4194272⟩),(unpack 79 0x1df48c7847ca9a1847c902fa2840be0228205ac5000bf288a0805f08a0840810047d205f0c7927ce0c47c7bc03336300abe5670601878c7cce88024f959b0001810802cc8041f0dbc63c7be67881af855f36b3a000b121011f1534002d6284053d00077ca18f9a0002702100b33400063c7bd66c40262c001624400b88407182000959a00a099a0b8031f336100b334150abc9127ce0402c50160959a081fdc8134125422c2a09f045082038102407e09902c17c133820bf281341017c112100be02fd340240b340017c2463e684016e6841df0c78199d01278ef863c0cce0002dcd040c78199a0a4509a08a171a1003020517f4847c3de61f38108f85f805f0c7cd0805f04cd08242cd0001664320be584d04047d48c1002f8891940890140890ac811204805f134000bf1161002f9141080910017e0be1734100be13341b0bf017c63c4d04a0bfa5142101041010ad81160011f2a28206208231eb02fc77d1c0)⟩
private def x5 : Box := ⟨(66,⟨[127,283,563,149503,1048447,1048573,4194271,8126431,25083391],[],730750838083112038396883671348171313888998625053,160,25083392⟩),(unpack 75 0x14f85f80f78bfacd082fe120be9a1ac17c31e6de4ce90c0a8918c151420481fa2400901fa640307f8a8a0801fac27d340183fc2a680a43e07bc99b2240fc1121149228213e0a448402c4854128a08058a007bc0c78b3430c7aac27c4d0031eab04f849f54006112210149a202549a000b3140015e400162402af1bf063c59a11607e1ef15f1b7987d60016b84bf24102863ee6802af1bf031e2d584169c63e3ff4410283df35401ef10f8c3c31f31c39507f8f7857d1612813f61ef8c09821042005c40103984042b207e0016b122063c24fb58c081207e990031e127ad670005ac48418f0df8abed674029218f8b0d82be262c4016244482c50418f5249b012059a00058909207f8b340482fac6fc8b10a49142061cc4022010008004201204031e0df96d1a1584a30202a242242a6802927a08c7837e524f7c0ac25f020210a26240b0bf0c78b1400ff23f05f1b782fe17f36104f8bf82f87bed1a0)⟩
private def x6 : Box := ⟨(68,⟨[127,283,563,48991,149503,253951,1048447,1048573,4194271],[],44601498848797585691046394322814801884787613,146,4194272⟩),(unpack 81 0x11f240be31e4d082fc0a53e31f363063d4266c6e00fc18f8a11c03f063e2c218a5cd054098a0824b122016e2c0a04c50400c0841528a08080e00fc18f9b0157923c13e79e49e31f1c34893cb661f182092bd002c13eb1a01813888914f210a07fcc50409589012151200f7807e5c5041ef00fc49f73601255e166c20262c201624200b34000f98788f808efccd8831e2af4ef02fc17e7442a463c8b080731008004202031f48c78524f9b10cfb8a31e4584e208910e2922820c55cd864086fc31f3a1281734114133220059a00a1733610029100e2493400cf8a5c50449fa0f7a63021c2c4840f7b863cb36012780c788facd0427cabc7bcc3c08f82fce04b918f162823de95b11410c79527b0920f62120c7bf04147a0831e2ae340143c8414450017e283bf738100599105fd07c49e91e0bf05f9c080be2fe91ef4584047caf61005f1e44900be7a080812017c8a00f78bfa3f95780bf05f9c0a417c77ec93c8b08a17f93d8463c08fa8f7be04017c7911202fdbd0402c6009017d7140)⟩
private def x7 : Box := ⟨(70,⟨[127,283,563,48991,131071,149503,253951,524287,1048447],[],696899250283484282822540503152678015515647,140,1048448⟩),(unpack 60 0x1a03f4847e6845817ea18f9a2007c480be89085f807f82f8efc60418f00fc17f1801202fdc4882fc63c07f962c4501c5854098a1091ef162c2143fc45840a44880a450005268052463c8b0a8491420291210c0a042144c5806024904706291080ab99080a99b080808fc5fe401fbc60823e17ea1142902fac4501417e59161303a0c562128b116407f8f7c600b255e03fc7be74030b47805038a0a8131222847c4c504482fd8f7a2c5604f8a8a0016d16201512318f9054600a027c8908007e8a08480fee3405013e0ff4d04003f26821203f5ce8003418401408402a64007f231e23e1ef22c0b1413e8a08bfac7bca09f8d04818f11f526c01ef708fd417f36123f5885fe49a1077d2211f4580485890c9878efac2feb1a0)⟩
private def x8 : Box := ⟨(71,⟨[127,283,563,8191,48991,131071,149503,507901],[],20769234660156566285771756514970243,115,507902⟩),(unpack 41 0x3f011f891c831e23e5268617e017d65fe31f362002feb3400148fe668453e031df59d08031e99c148157342050bf2e6800a2242005f9468002c484016680018efacd05600bf05f9b10a08a0880e21281120041040281fe17e458003fc17d31424803f228205f04c48805f07a000be1733805813e2c50477d201f9e2c20bf284505417e08a0801810802cc8241ef17f2987c68447c05f9514205f805f3d800be137141016628217fb12b14200f2103f0c788fc8f6009f1ef17fb0b1605027c8fec2ff1c0)⟩
private def x9 : Box := ⟨(71,⟨[31,127,283,563,48991,131071,149503,524221],[],81129837809764431685447406170723,107,524222⟩),(unpack 77 0x13e0b122b045fe41ef9b20cf80ff05f97c09c03f1be8803908040021081020041c820b27a011fc823ea0c7cd8817e03bef16200b1225058c7c50801408005791144dbd812058a0000bef21b04bd040ad42010008404002f811f98a0802e20b029c590a0771439028c7c584020c202000b14100b1210059a0002e23b02bd8120af41011008004007f207b0241463e28417f506fa01ef17f0198b080589081fac2fc22822417c450463c905f1180482bd04506f41281e4200b88093e41c6382284c484950f41141e4205f127901405f912154823e7b02427f11f5450547be411f18f7d092017de84283c84040143c843072080be0f214817c22c0a18bfd87be2c43bea08fc863e2c20bf00be790b805cc402bc80602e2114348004ce4124f0217e3defe0)⟩
private def x10 : Box := ⟨(72,⟨[127,283,563,8191,48991,131071,149503,253951],[],10384637776222965036174418516075393,114,253952⟩),(unpack 74 0xcf8c2ed82201489201fc9017cf210bf01fe0be3bef81003f05fbe009017ede4417e31e07f95e845037b0a825e4402bd8403720802e20281ec2a037d09413141501e8200b8808fc5fe403f77c1047c2fd43d0a40be0f40505f83d84c0730a80f21501e4201388457ca49ec21706e20141bd05407911423e4bd04482f8f62009c44b292f61144be00b165e80143e85404f8f2003f918f11f0f6023f18f483fc17dfc120c788fa916002fa8cf827cb0bfcd89620bfa493e68603f24437e23e8c08b615f0bf458417c027c8a088f82fc82280918f0f788f9534154863c47c3de6df3610bf987aac2fc49f3e10482f863e6c217f8c794b9e0811f03df336302553410100c780be4da6c6502240504aea8402101102f8f78262c0b20450002ccd0404ace84040901668231e90b59d0005f8b121005f8b34000f803f0890a8c78cf827ca7ed1a0)⟩
private def x11 : Box := ⟨(70,⟨[73,127,283,563,48991,131071,262111,507901,524287],[],170141734741482998718312835943692952251,128,524288⟩),(unpack 69 0x5027c0bf8ffcd0ac01fa49a09408fc8c7927cd0847c02fd43df34205f9278f780bf71e036f05f0918fb9c08abc1e566c41278352af9a1063c47d642684055c59002c508002fc5800017e6c00210100058a1a40b1600c781628258017e70018f0166800263020162820032410101617ea31e450031e23f215342149228602a2c6020101022003020001910008804002002ae304016244006042016282012040003221024b34100a990001811001820000c9000ab8a0863c13181003021120b3402417d60f7ce09404cd0ca04cd01602cd085011f4d500011f1ef59d02c02d504008f927ad6802a418f9d08c78099b124059a10a047c9a00a023e18faa0002cc84b016a80015321047e431e2ce005057c2fee3005027c77c23f180)⟩
private def x12 : Box := ⟨(60,⟨[73,127,48991,524221,1048573,4636663,260045791,295174141,1073733343],[],24519928665723760255598561754566719787178329529627047339,185,1073733344⟩),(unpack 52 0x620e92280bf0b142005f26280143de98d0011f4863d668600be4c5042458a0005f949a105805f9a0002f88b00153734100b121018f1630005fc92bd590017c4cd0807bd659a007090220a05fa284053c80240be8b0031eb64c5085ac8bfbd805a5514107bd72a8d0002f82a4a0dbc7bca05fd580017d24d8000be05fcd08060c9000440845ac85fe280005f13541030522116b22682125268258a26c2141320900be1340012f8634630059910018100027910824b1400d07fc650200b321029120005548540f7ad3360023e4966c00c7849eb29a0020488549093c63d360)⟩
private def x13 : Box := ⟨(63,⟨[73,127,48991,524221,1048573,4636663,8126431,33554167,147587071],[],11972621516562539762183551625372432826348666184104161,174,147587072⟩),(unpack 72 0xb2c831e9a195fa4a5a706ba0911f9b2007cae07bc2fe344188410c047c1cd0800be05fcd04044084b2c91600d032810100915120021c42a2431ef400c412421215e640042042a2418f8a007bdc142fe6c458824f9558c0c783deb23ff560020508ac2431eb3414855a782005f966840200017c9b0289093c63c97eac0040e442a55e48c3ec7be6c0084a6c404d34a0402c48009371600f7b8142feac2082556202063e467eb0200b3200226e6c03020c40820840c0c080180c8801040840824801ff2451df9a10e093e63440c18f58c10185c40015320021c42022080694b4e043947bf638055f22969b12c291a20410201411420a116105133200a09b0093d431e4a7020c7836f58e08513143055be040b73140051ec20511f98a004859a0802cc8092d9160)⟩
private def x14 : Box := ⟨(64,⟨[73,127,563,524221,1048573,4194271,4636663,8126431,25083391],[],2923003290328857070885999454445487202746871421829,162,25083392⟩),(unpack 66 0x5f852d38570153259028c7a6862a564d0405f8b71602cac7a05aa40c7a68452c7be48fe342006040548abd661f3c0081042010a858c78efc780042a122642014e6c20686502003221003020084a244083410402a640084a68070d149047063c531fac01c031eaaa00148b1808002c48000c08820381024059a0014f420110080040603a04207108a0890017c0c7a5382049e61f691ea4bf3e200b1609015344281120081020280990802fd6d32201662812023ea31f1802807a90802fd57b54201533409011f50c7ce0002c584c01821840e20081c40908fc31e55eb380018f153420093d6303202c50c206e20081b880a02642297249e9c01b790bcf3c63dcbca93f3e0)⟩
private def x15 : Box := ⟨(66,⟨[73,127,563,48991,253951,524221,1048573,4194271,4636663],[],178405991610790856407524542640819615176827909,148,4636664⟩),(unpack 81 0x79e23e482f8c787be7440be55e0618f9b200fcabc17c7bd0bc18f3cf99b100f7a9b7c957ce84256a49f362015334024f0f3d5363df3c10c782dc5049047eb1610017dec4a48d60015e8001f02fd826682a2c924f9d100599a200599b180389000f794f34001ef14f540027c1628400fc3de31ef140007e1ef0c7bcd000ff0599b0803f127a5b54003fc0b356000b12300b142005c4000b320010803f0890013e059a0017ec253229031e166c41bf122ce8809f0f7831eb3800099b101c70810108031910002cc8400b54010f92157ace8809f04588044020010008404244002e66c424f07bc31f31c1010802cc80016642012b54009f02fd893c1ef9d0002cd0c01664000b321077c91668202fc1664600be2244005f2280005f134000bf0b341002f8c7a55610061a10005f82d500300c884a47eb1336103bf22af2ce8405f82cc8c017c448800bf28a00017d29a0005f859a08017d2baa0802aa40017e0b540)⟩
private def x16 : Box := ⟨(71,⟨[73,127,283,563,48991,131071,253951,524221],[],324520244008223929251053320074853,109,524222⟩),(unpack 71 0x7fc3fc03f18f98b0a867c27c0bf92fcd0acd03f4934202847e28417eb005f8a0816b142015e4001534114112101662820162422457a00005f890a80890b8a1e8230398410720b421e0c00423f23de9a18bf8b0bf5127cd0c23e2417c63e2c20be0228612a4608045208f9463de80020b002fe2c410204000604248017e64160be0c79314008e64104048a09450802c5080140800140800598a0801810863c1bf5ac60004010204010122000fa88f80bf18f0f7cd042fe17e017d7361017c133410059a0802cc80046fc2fc63e2c2122be0bf714105f009f2286140c7c5842831f7161015e4005f0224431e23ea13140517f48b8a08ff847d52460433e17e291811c522840c3a05448f4070c20c2022042182248005f18f0f7827d1c01631e17ea24f9a0caa7831e23ea24f9e00703f02fe2421c0fc5fc17f1e0)⟩
private def x17 : Box := ⟨(73,⟨[73,127,283,563,8191,48991,131071,253951],[],5070657830707587457380337195063,103,253952⟩),(unpack 77 0x37ed04fae2c4003f4c50c0ff00fc63e62c404f817f58a1127807e908f8cfcd04585f8c7833440bf6cf017ec49e31f3c200a73420efa8591fce1411f058b1004e200059908482f9141029141010047c0a99280be08a0017e15e86017c6a0005f0f41010005f08b0808005f0448802fa5716000be4ae6c008f828c7cd0402f879e18f9ab1001ef2d50000a44008f81463ea8002f805fc48802f80bf8a08002fcd040437207bc5fd62c0017c02fe68008f897b100bf1b0200be6908017cf40017e2bc8402fc58a0017e023f16100be02fe24200be02fe6802ff0c7802fce000598b105f83de28c7c580c028112415e420a3e0404402000302003f90c78b8a0007f82fa62825813e0befa10109c21c82903d84507908508a000af82fcdc505200fc8a10bf96422c028224322d88b00017d3732150b0bf4502c03f2512001f807e43fe1fe0b3411ef90ff87f9afa93be7401c07e98a08c786fd07de40fca9f3c0)⟩
private def x18 : Box := ⟨(74,⟨[31,73,563,8191,48991,71881],[],9444814067421874885213,74,71882⟩),(unpack 42 0x749ac807e2c7908f7851ec00215126a038656b184934800998c46027100084017d640a607a10218442817ed210905f6910482fb5840400bf14d41017c350402f8d2150350404c22053484007e790802e21580bf800a790002f9a42a585f9b00a307908249e42017ea790a9617e31e3def410bf920bf6f61054be0401710029a440a6a09811c42a018f7c094b1f8120efa8f80)⟩
private def x19 : Box := ⟨(74,⟨[73,127,283,563,8191,48991,63487],[],9671471815833447938133961,84,63488⟩),(unpack 28 0x380fc63e5ec60a53f2f611df031e23eaf4302f835084144006620829a422d47a0829a802be23e05f82fb50413e0be2d000fc47c05f9ec402f96d41b096b094935086e09c440200102545e000fc2fc350003f208450ad4251424a83d845908f9e821417f6f40918f514fd8dbe30090423ef80)⟩
private def x20 : Box := ⟨(74,⟨[31,73,127,283,563,8191,48991,131071],[],618979223361732031686390103,90,131072⟩),(unpack 30 0x67c1fe18f38b1b46119f410c0be07f807e31e8a100fd40ff0c7877e66c2a31e18efda77927cf8890a4c882fe502fd12170060c807bc758c0802e4000b120081c40300c08450790077d40bf24f5cd0417f00be99a080bf031ef361005f26e68211f2417c8c012047c6282280bf4485463d208fbe82c37e301f927a6c001f13fa6f98787f8d53e3c221f027d63161b003f4a6821ff2007ef40)⟩
private def x21 : Box := ⟨(72,⟨[283,563,1531,8191,63487,74167,131071,524287],[],166154187271344429735900155547882829,118,524288⟩),(unpack 67 0x915f0447c7bd16118f50ff017e8a0ac13e02f8c7c5085098a1833ed060842807fc50a4003f8a180c3020280e28404d8cd0140448560b314100502201000af402807341500990ac0b334100291100249000b58a00009f8b0893c1ef2af04fc701407f931220ff50f78c784f93fbe00a18fb09f228231e4a837f1425940afc58aca013f1632a43c5866c511612811404ac01fc588047391080919b08013920c8059b00a2ce2c2a0230095801fcd8450b39b0a8069c01201ff1810a027e2820a027e6c03df6282bf1610c7c807fc604b5013f14116a027e6c031e03fc58b005f80b14100b14124f18f06fc38b02463c0fc5c5045b1314111f122c50417e297141017e422820a22421409f4484a11f08b1002f88911215120002f89a04805f11420410204805f1360)⟩
private def x22 : Box := ⟨(74,⟨[73,127,283,563,1531,8191,63487,131071],[],39614854922602622186614040371,96,131072⟩),(unpack 62 0x207f863e2c41c09f45080c07e8a1009f00fee28400fc08fc488152b9a0801f9ca7c67e7460188fc68000bf9cd08002fc581401ef99a18098e01808208cd3a1c049ea098f0002704190017e24207f600bf8c0049463e28636f0598c081671434d857a00afd8f7837c001fcd8228403f9b0f60903fb18f0fa0001f9e4001fe598b080af405013eb0bfcd8522ca3df3431e7816670202ce686918f058a00afd8f781c6000fe6c09a100fe6c22c1207f631e1180000fd12104102036f00ff2ccd8831e0b39e1804e724009f28228401cc2a03c8402c48007e07b100840a989000730a80f2003f48063e704010400a118101080148803de058b0582be31ef03f4e81437e17f24f0ff46806827d714150df81fe49e31f180)⟩
private def x23 : Box := ⟨(75,⟨[31,73,127,283,563,8191,48991],[],4722472731281000615593,73,48992⟩),(unpack 59 0x215f0f7bbd1c0fe3863e5b06917f28f4117f511f4893de820bf02fb5a82056a10983080040304c21245fd4d4100bf26a105ab5040fec05fb50407f22f000ad2002b488255a8231e91df51e80a127a081184200be17ed8002f8e09f358c0fc07908423f224f7d085f80bf63c840be06f61015e8202be5791480be3504a24f602847c63cd82005f5908017dac0017c6912453506401f9a40b017e4f4001f809884007e6a0a82ff23d8140790ca8b3d8003e083fc7b0a9a0ff3d8433e027edec4013721000fcf4150047e282b605fe51611405fbc86ca02fdf0121607e8b0004dc83219f2c0fd16090857c3def80)⟩
private def x24 : Box := ⟨(75,⟨[73,127,283,563,1531,8191,63487],[],302239663408401722628301,79,63488⟩),(unpack 56 0xf21bf2be0c70d8880c47caf4301fd923def6004f80be3c8408c210a350440c20501122287f80bf7a0a863c3fc7bc17efc1011c420a3d04407104a8af823e4500188f8c7b60802c2102b48402c40013088017e5a81600bf2f400e96c0815a44056a0c829e40a03d0420c20505fd6d601c36218311f01fbd0c07e24f2004f80be3c8c1fe14f42007e5bd040f781fadfc00be127a04857c2a284013e51ef8d002f82516102be18dfc501412f4201fe2bd002fc0af41015e8249e31e1bf0dec003f0e09f6c0800fda841207ed613013881407a0a80f21015e80a0bf83fdac001f)⟩
private def x25 : Box := ⟨(76,⟨[31,73,127,283,563,1531,8191],[],147580285186895796013,68,8192⟩),(unpack 80 0x1b215de8c03f00f9e456b103a531686e631027d6231ede1b0a979088fc82bd0417ea2de8202f83d04027100c1308813e02f9a4004f80be790813e67f60be31efe006520a9631eb800d418f7b0867c3a1ff730818e41013e5bd84086e21003f2624209545045fc254afe300750f79b58811ce430cf874731018e42061390c609dc400c2ee415013e5c585600fd3141481bfb58a082f826e342016305202c58000c1040420209d03fc23df18006d398408710a809f0c7a280a1c5fcf61519f0af847c93df4203fc17e31ef81061388463c04f817ee28202bf258b00159ec2a356f41519f0af96f8101fe93e0404f8af415013e2282003f3c84062e210104820c7bd803058c2046208873106541ac0750df9b58411ce42020ff3d854683fdec2a33e15f03fdf0203fc31e13ef81013e01fbd05404f88a0c801f91212815f4c5842fc058a0d8057c62812082bef606c89fcaf180)⟩
private def x26 : Box := ⟨(76,⟨[73,283,383,2251,7873],[],36037689524719567,56,7874⟩),(unpack 59 0xe2ad04a76350820ef87fb590017cd4200b085491a80a0cd41103080105f9a84a2c2fcf82281bd841c2e61030b88458af41051f83206d0841840b64e9e8248a7900017da42b235a82292d4124a6c0060b108007ed42010815a40a03d040579058601fbe006fce0bf84fbd84017e07ef4207f80bf03f7a0a83fc31e0bf45856c4b6284a027c63d716102a62442c63c7bd5e820b27b10098420200956a0031eb2b7a08b596a01229e24211f5038a087bc47d431e5be71e090af87bc23e07f1a00ab6a1051bfb6b0a815f96a11415f96b0803fd5ec2009f3d04107114807e5a281201f96f602815f97a058a43e31ed60)⟩
private def x27 : Box := ⟨(70,⟨[127,283,8191,9343,18013,63463,98047],[],79229608789208092073641644233,97,98048⟩),(unpack 61 0x2e7310af8384fa2c409f0211f8a128f784f815788fce08b03f063c13f3410a4a240b18f03f049e17f3612c8132205f0243fe684063c1ef303f9a10f7925817e685360a31f142141ec201cc20202c82282145c58401c18402c4840166c018f15223f1611efb050bf8b0863e4017e282485c50a450f612811200a262820a2668012b03f8d0003dea13f3611ef0588bfcd84054485363de2bd8463d647bc3d84a48f4301000800a45040416284f88a0a403f112118f284c584a01fe17f1411403fc2fe6c1203f044853607e11412c85c5042fc50890817c013f14124f18f0903f8c003fc027d18104f801fa282a09f008fcd066c07e02ff3412857c15785fce8417c004fcd0402c4801c27cf41004f9ec201390643de00fd180)⟩
private def x28 : Box := ⟨(71,⟨[283,383,7933,16381,18013,18541],[],1208969655275611374623557,81,18542⟩),(unpack 80 0x486fc2bed62140ff6a10e04fb50827c10f22b03f241ff8a0941b12205f01e2c4006088006101200c600040a03d0000c18400c108040a03d0015f0af1410f787f81c684b03f07162021c4201c8402001094017f1405243d85448f60903f2c7a0ca8af8b7c088fa84bf06c2fc15f0031e180fdb02fa08e4148a3c8418f165ec200b900d1cdc821c17e07ef4150af9c17e8a08c792783fc605f8b0a407e112216c945081498918a49142015121144a2800522420120402813e45082040856148a12408c08a08a08504d809045842845041426800903f45040a44854959141054a2c202a282022010800c8800405013e450893e431f607e478431e95077e2c23de9047c8d105017f162000bf1400005f9a005017f141063ca0bf270018f524f1efb09f468024a8909878bf8f7a4b71c0b48c781f893c67e340281fed41067d42be1fef60)⟩
private def x29 : Box := ⟨(77,⟨[73,127,283,383,563,3967],[],576787060847651543,60,3968⟩),(unpack 80 0x896a10c7883df2d61902bd040fcc7ec93c31f2f62067d6d2f42037ea2be7b100ce2301b10427c00bef4001bb9043fc007e714150ff00e683203f026445164cd0804f8b71600bf051321007bc27d6684b0901fcd865618f1493e6c29002fc508125890850f40048b3410a262800481fa646b918f15160918fb1ef0a55f36148017e28401624204388001664204204031e3df649e481fc5826c63c0fc2280073d820007f9ac20362087f8027dec12721f0df9ec651857cf4301d631805884020501e82a03d040421497a00af8188fbe84005f791027c017dec1609f005f8b08e6060800623ed6100b08800bed2050c7927817ef8001f8083fd1410704fa282a1bf05fc3fd16028c6a10a315f6f081cdc840303f7a12c27c31e03f7c048f787f814604a09f08a0ad813e22824d81f88a08b22beb24f8c08293140515f00ff7b00a315f23f7b014615f3d04518df8afa2c048f7ad5e8249e518f4957bd0403f20579087fc8abc3deaf60)⟩
private def x30 : Box := ⟨(77,⟨[31,73,127,283,563,1531],[],18017370917701843,55,1532⟩),(unpack 76 0x241ef5b6a22c37f2b6201feab4201082410004fdb58413e581fb58403f0790811f953d042fc05f59e8405f18f093cdf4211f287b0817c0f22482f83d041537140482f8228005f127a081447de82002fbc840fc63c47c3de0bf7b0242beab41141fe31ed610af847c13ed61027d607eda1b00fd27a0007c31e5be519f6b29855a0d886fe56c21320845248412425124228b4006fca6d4501fe56a1808540d40003f5a0a81a82a0690004fb9e820ff0ef80fcdf4231e09f0ef8316100fc23e4fe0bf8c08017cf20055a1021000cc4100b08541fe0de8014d7420310860c61301f8690287f8358038a9040cc41515f11f83fdb8006fcafd4dec058dfa5ac425568237e255b8014b21050ff6a0031e3feabc02e757401ef595b42346c63031e1fe6f08148237f60bf2b504063ddb00053000a90402c60)⟩
private def x31 : Box := ⟨(78,⟨[31,73,127,283,383,563],[],4507284821345399,53,564⟩),(unpack 35 0x386de31e07ed8302f829a463de631e53509a73311403f3ad8522ac8000bed2270ff8b5900a18d21302a41085108a2c841568004f80fcd415027c11f7a0a80de432b6057df003de08f84f9b80003f3c8646fc2be11f03f4581252d0463d2a5a000fd497c24f90ff7a0833e49e18f03f7a0876a1ff7c1b8233e6308c2906562d800c8df9ec2056a0d82b6000c9ac001f)⟩
private def x32 : Box := ⟨(72,⟨[47,1531,2971,8191,9343,71881,131071],[],39614376217198716150635898577,96,131072⟩),(unpack 53 0x18af2404f82bc8e407f655e1ef1ff8d0007e0f21013eab7a02827c1e8200fc690803f918f6e0057c08fabd0c09f017cf41007f26b0804fab4801fe02fd5e8202bc8863c09f55bd002fcb24f53e800ff017eb1424962c50863c04faae282b00fc31f31a1144ec5894011f8b08005f8908002fcd0002c5002fcab0c7a28205f136f61015e4004f92780be8b080ff953d8037e18bfabd0542be047e6284027c02fc488901f88a10a0ff922801422420bf6128a08a0891480b140003041031040007e114100902105fb124502493c2be08fac58404f80be8a1001fc9ec2009f5790058b1420291200bf0017e24205f136f80b21f0c3beb160)⟩
private def x33 : Box := ⟨(69,⟨[47,127,283,8191,9343,131071,195967,524287,760567],[],340283222443647825855587303544279494371,129,760568⟩),(unpack 54 0x503fc0bfccd0cb01f80bf9a192ab13420063c7bc66812003fb8a086082082e562860522c007e17231f16009f02dc48413e0af60141332200c7833409003fb4504b058c082a51602400bf3410bf141321905f0228250224231e51243f1e05013e08f8c7cd0cb005f99a1800fc7bce2c21817200a935341028c7bc5840c79231c12c162c024166420bf14450018f01f817f73421215f02fc60417c038a081a3041902a2860957a080a8a0802e20d5167c0140f410188203380b0df80bf338111f2455ed59e00b01f82fe2825c805f8a088f92a224320be07a0940f40013e047d668200fc05fdcd0403fc05f8b082f807140)⟩
private def x34 : Box := ⟨(68,⟨[47,127,283,1531,9343,131071,524221,524287,760567],[],170141505755513810417053688485543601293,128,760568⟩),(unpack 63 0x3fc17e17f59a1ae400bf342255626845018f1cd06c0a99b11408a10005f8900084018c88020410460410410408408248172007e31f1412826284a0230201204001628200e0c04a82643617e508a0a417c1141141121902a2825007fc60049e03f017f7363031e79e157ace8807bc959a08f78dbca2be0bf4d8848af410a24fb7d080c610108080a908a08297181011001810000c882401fd914109f02bd0407e90f61055bf0090af80bf162b050bfc604002fc5040598920080057910255ec004ac5800598a08061e59b0812b14000b33400bf145c500b005f99a0890599082feca228024f04f817c23e3df3412c07e05fc6047bc90af817e30217f6282ff1c0)⟩
private def x35 : Box := ⟨(70,⟨[47,127,283,1531,9343,95071,131071,524221],[],40565026755150692673156985437307,106,524222⟩),(unpack 54 0x1bf10bf88fe6304a15f047c3bf334318f027c05f268922c1ef05f9b094924f0c7a6c205b450413eb151401521fe0f7cd01218f1bf36f157acf08013e54c802fc002fcc880be027ed160003f2534201512111f01624605f03c8850790c833e53e005044854098a08058a0818502008f816282284dcd0941369a1838b161019624050926c2032c600a098b0052c63e28011f01668049e3de01f8c7a53804d80fc4504591714105112105f8c7941fe3df18000f941fe4fe91e17e17f9f0127857c11f2c5043de0ff05f96284b901f88a102889012a2e28217e2844854098c08098c1004fa9e40021010063c13e05f2282480fc7a08525e8217f628f80)⟩
private def x36 : Box := ⟨(71,⟨[47,127,283,8191,9343,95071,131071,195967],[],81130103800719024214800888039829,107,195968⟩),(unpack 80 0x2be18b144027c08fac5141417e33f1619093d4efa00282fc67e6c320abd4f1a0009f2a2416005f98a1001f8dec20308120589082fd41e8000fc57c0bf8c0283fc05fe6689604f82cd1063e6c07e097e6c436f54957867f674092ac8a0803b0420027df020c64000a31f1604d80fc6fc4d816c63c13e43e2bf4e881427c4c8059171420284fec504007e38a1008e2030062836031e58a100af43011080e20010020e220a1e4004208018398402f8790802f88a004fa8b0f7c60807e24f81029f82a03c8404003f127b0814f61501e452287b0152114005112102f804fbc504003f38a080181088c7ac4c5055691e821fea31e91ec0901f82682480fc57c3ff1a000f9413e023f3415013e047e682007e2be05fce041427cd9a05a857c0efcce007bc2be196302a31e0ff131422d827c458495171410bf14224123de31e0ff163025b04f87fd1a10a4bd08007e6f610130802fc29df41215f0877ee2825022432507f82ff140)⟩
private def x37 : Box := ⟨(73,⟨[47,127,283,2971,8191,9343,48991],[],4835744746320474267948727,83,48992⟩),(unpack 72 0x380fd2f4403f005f8c7c50437e23e24f02fbd842fc0beb1e8320be0d610bf506b0001fa5ec6011f57b1817e3abd0414d609047cabdab18102dbd8140bf0f40008fabd08005f4485617f1ef02fbe0242fe07fabd8245fe05fd6303231e1df03fd62c202fc07e18f8b00703f4be064085fee3056a098b114089100e304258162460df87f863cb14328262860a3c803fc058a100fc08a08080abc27c031e1281e40016282120c584207102c13e2bd043fd203f1e8209f287a087f827ca3e81609f29e40283d00b2df059b008f831e48c58417e595e8205f247a0830e420a1e429143fc8b00f7890ff3f800e18208bf83de90c58423e0c7a9e8205fb48f420a5bd88017112415e40902c48006740802e21005040017ed2dc05902284282fce8a00a0f210a0bf3c8400be6f41680b900a00bf8a0c943be6de11f8f00c79df9c07e4ff31a0)⟩
private def x38 : Box := ⟨(73,⟨[47,127,283,1531,8191,9343,95071],[],4835792588053655599174807,83,95072⟩),(unpack 70 0xd097f87f87bdf043680fd714301f887cc3be07eb8d1007e437e0bf8b3422af90df82fe59c087bc0ff05f9668618f9b01f89b1054927863e7005ac863c9b088f8c7a4a0cfcd05404cd840266c20201278c7827c0be4d8850b0bf9a18144c802fc0b05f9a10495140b05134100b12200b141010814f1400059a0004810d801fca2c20a3d0404402001012a2e284144c486d43de262c2122c50c147b0804e20052e2c4016280022010008014b8b080ce8101080281008f92a0c7c70031e04f817c9a093603f2282164b8a085f82912102fc82282b2898c04a86fc2fe23fb9a0940ff05f85fe682013e05f08fcd04027cdbc17c23f3c018f09c4cd0560c77cb34118f36fb27f191f9674070cf84f863dec2180fd6f420c07eb7b0d820efcc60463e40b141918f50b8c09641141254228031e180fd7180)⟩
private def x39 : Box := ⟨(65,⟨[47,16381,18541,131071,1048573,778821613,887343103],[],348449144208755421087983161331431077142783,139,887343104⟩),(unpack 41 0x18fb017e07ef4403fb90d8304fa86a082184009f507a0820e2004fa86a1808020c20027d46e02e405f3d0c951ef24f08fc60c093e4b1805093c80c559ec211279012a3de11f7b1a81a44056a0015a4250690051a84106c2008308050c782fdec21605f7a05a546a02e402fa2844a87bc23f163501e4402bd00057909425e40143d08206e20081c402831e0bf8b082c0bf160b4a87a048c7d80be7a08c7adc8d40)⟩
private def x40 : Box := ⟨(66,⟨[47,283,1531,16381,131071,1048573,389410807,607551487],[],2787593155802551661575114623944165030722969,142,607551488⟩),(unpack 51 0x17f0ff04fc616402f88a28819c4203f067c014682fe2861227a0828f41501e82023881459318103f2d27a0008e210017de405093da0bf9b1824514102914150114101102018f0b0e68407e0c7928a001499a100a8a005f829ec0e0238208005f890140f219503c84a24f612453d8063e405f047e38001621000fdac248a790c9618f57a002c0fdec16017e07ef4309f506a0a9235012017cf42018f92c50427c16df01252dac0900be11f8b0c945bd800fc027cf4201f809f3d8409f007e8b0a80d12001f804fa2c0023e13e03f8a08047c27c07f360)⟩
private def x41 : Box := ⟨(67,⟨[47,283,1531,16381,18541,131071,1048573,389410807],[],85070592052941696375543889077089467867,127,389410808⟩),(unpack 67 0x29c8fc6fc2bf16501f8f7822fe1fe09f8a2800fda464807ed420a1bd08287a0804e205063d23def4052463ddac2a069082cb5840ad202401fbd05490c7bbd854079082a5ec202bc825601fb50003e13e31e107f9f0403fb027cf421201fa284a07fcb5162501a24430440840fd649f0000a0c200a080a027c448804450402408431e58b1e04803f2282012082020b24abc07e8d049603f3d06d52d3d06e451e829507a0850f2001fd809f45064b00fd161b549a8a0dc8a228295045042844803de2fe20ff04fc70418f047c27c07f341b063c17e07e4d8463e4b24f03f46803de17f107f827e7c0061fed611579b7927987fb7807bc18bf87fbe0827ec1350813f61358403f90f415123d06428f41281e42053c8013f609ec018f0447c27de820c78223e13f18015f2b86fcf80)⟩
private def x42 : Box := ⟨(68,⟨[47,283,1531,16381,18541,131071,1048573,48676351],[],10633824033925182244136850985292436931,124,48676352⟩),(unpack 70 0x41f1ef29df87fb63460bf007e7920a1a4416e5b02056e0015a465069024b56b0281a4228c7a5a822cad410b66a102ad00165b0005f807e7a1005f1d141b027d431e8b181489004a91204807e31f68e08a25161902a2c20288fc50002f9cf425057ee4f415813ea7a0801f8f410100519e43604fa8f415903d08507a10082414f2092967a09449e425247a0017e00fd14100be3a284a0afda51415813e5450400fc45040401434486c09f2914159022842822840288fc50063c16477e28125168a0942514148163020017e282020908f807e7b005fc11f09f3e0ac17e02fb508a91a84615642021505a00098405487a11853484042a06a0004e20047c17e07e7a0811f05f81fa2c001f)⟩
private def x43 : Box := ⟨(69,⟨[47,283,1531,16381,95071,131071,524287,2373247],[],1329228739113716136155252833232968123,121,2373248⟩),(unpack 77 0x5b07bc98a20a0f21900fc1fe7d08bf801f9ec4003f3d04062810047c04f9f03205f0d4126c57f0127a46fc57ecb1620b0f784fc58402c21015e416a098a1140f142141e8201b984005f79004fa829f6c5826c0b14114262c2031e2c5840c1821141a4202004807f3401df490f8c78b14205f81fea7b0801f8f42010080e2024f0bf07fa8b7c63e306900fc7b1021dc812502bef400c780fc21f98b11203fd62c3207bd48b012057d6284a0e98a10031eb18015f5067e0051a40007e3d08260e2117f01fc87c081f80f82901f4001cc0130710a4a1e84503d0e407d0940f6000e61010180e61281e422822c16507a0a447c1e82285f8790850bf1140141e4203fc27d4f41013e07e3d0400fc7a08861c42a247a081f80f4200dc84002fbc814017ef212802fe2c001b9054079094017f140)⟩
private def x44 : Box := ⟨(70,⟨[47,283,1531,16381,18541,95071,131071,524287],[],10384603900018586721253431598553569,114,524288⟩),(unpack 60 0x49e13e67e31e61e0be1ef8b181087e62c603fb2af48f18f10f963825813e58a182b9e43207e07a02807f827e28a17f287fc17f16029613ed821278bfa40fdb84283c88287a0940f20526c7a0162b50428d4100b08049e2fe481fbf04b0af410a1e820138824580fde8652423ef4300be26280002fbd84057a04823e56a09417e3600a2fe4847e2840017e2c2016281208f8af411ef505f831ef8029211f790c82b48463e42b680a18f07f827e2821609f01fcd042407e11f9a0814890ca811412811411411202831e0ff04fcd80924f01f857e302141fed400130840fc0d4000fac0fd23d04907fa9e820bf604fe9e822867a1014f2128b3d80407910449f0205f83d000fcc0f80)⟩
private def x45 : Box := ⟨(70,⟨[47,1531,16381,18541,95071,131071,579583],[],40564866366178520500436043281587,106,579584⟩),(unpack 55 0x18f09f0f7817cf6295011f7a2141a86013e07ed2005f013e6900313080a07fc9e8417e03fd4f20009f53c805fd4b05fbd08638b08805f04f9ac2003f6a08a1a4002f827cd61001fb50410c200017de4202f84f96f621730c2130318000fc7a0807902546fc57edb80903f59a82292d410bf01fead412407eed411436a088c7c96d420efc8ad6201b210040020503488b625f40506b0821840016308084040386c42017e3684017cd60061620805f85e80146910c78efca8d6148350c10c209506b0942fc1e80286a0850f6009f5a8de0)⟩
private def x46 : Box := ⟨(72,⟨[47,283,1531,16381,18541,95071],[],151117316798077171440097,78,95072⟩),(unpack 66 0x1803fb6918211f4bc9007e01f07f8f782fcaf4348afad8f41023b9081427cf40b1413e7b0027c63cabc17c3def625063c97a201184031e07fc95e802fe58af2202f8358404002bc8820ce21145b00f7c815f57a0942d040a41010821840507fc9b4001fc8d41013ea6a09433506428efb68063c13e05f0f7bd05203f1a822c8d410534840bf21a82928d4007f90f88f785f9f001725ac5238af82b1ef052f6324a3c8c0b6f611407fbd01253b5840406df72518f3f00b61bf918f7b09604fabe842acf80486fed4f61501ff27a1000fda40013ea79029278cb7b10611c44496cf6055c863cf40015e442556f81092bd0240af400656a0a8c78d6d6114348854db58256a350063cc67c53e07f6f60)⟩
private def x47 : Box := ⟨(67,⟨[47,73,127,16381,47533,524287,579583,3135487,4194271],[],348449156712943925164077127655638776486769,139,4194272⟩),(unpack 52 0xa009fb9a2018f2d534101104018f0f78b52df9b1e80504430f1da49e3df1834853d042c63d5f401ef3849ef612417c1ef7e08058401ef15786e62c648ad202c297d04ac13d025408a000812054d085026400be907a0016b16404f82bd00005f792000bef215ca8c79ac007f805f7b0008000c10043e1371a201662c20c0644002bd040840800911f8c0802e41063c3fc2c780a902bf160162566c2025e68402d668659011f8c085342fe30000b3210ff2c8460413e28f181010a407f8f78c584031ea8b00c11c4200fc3c8085e3cf097af00a17140)⟩
private def x48 : Box := ⟨(68,⟨[47,73,127,1531,16381,47533,524287,579583,4194271],[],170141244064324664534154369780765465397,128,4194272⟩),(unpack 56 0x14017f32505f855c508057a18900fde8002101018e0b90404002f9279731a100b14100b12005f8a1efb4d0c05b8a200af42905bd8848af419146a0141a42283d00097a0808404090b58a08a0f200410210027ee2c216198a01600fe6282007f84fc7080358b081f83fc04fbf80009f03f8d080d59a10018308082402cd040166820c440800951ef9a187f863c00fe284016282091668003f48790031e2553611ef2c50c7cd00050ff18f9a0863d61666c20a224043e55e0be2e630201628201624201628200b3400bf96c49e17f16008f9527a058ef9463c49e17f160)⟩
private def x49 : Box := ⟨(68,⟨[47,73,127,16381,47533,131071,524287,579583,3135487],[],10889038743448449853426436488951770181969,134,3135488⟩),(unpack 53 0xb2b0c7a68a01f480fc07f8c7cd14054cd1545863e63003de58a8b000c7859a0685cac58017c48f400f7a809fb8b10058a00a01ff1600c7a84a684014e70201c63e6840b4c6840fc07b080fc08a004f817180b0c7824f54d04018f959a18041080400200355342005d243162be8001410401a700005d440025e8006aa68201b9016a099a112a1e2c2145c58401c10402c50256031eb3412a407fe6820a5c58404c50402c500901f88a007bc59228224f18f07fa91812d497908549e823de0b6fe0009f2bc85b63de13e57d028f782bf368a0947bcdbc57e6d1c0)⟩
private def x50 : Box := ⟨(68,⟨[73,127,283,1531,16381,47533,131071,770047,1048573],[],85070597489255481091736600692646096363,127,1048574⟩),(unpack 68 0x4f818f519f9c180a71621404f92fc504281fef800030210a07fbd807be04bee32640013e0bf3430a2e30261aee8101082070200a07f8c7c581418f027c47e30031e021f11ef9a21413123056bd840373100584000b88400c10063c4817de82b147b0921ac214690828f4054ac7c0240b1421ef2a457c93dec20357b0a80f21021c40a9590f92fbd81201fe0bf1412893c09f450854857de82a242bef416b809f7a10600fde840437210018208082408f80020e083204b8d01ae04fbf02424f01f8bfdc505224f01f8bfdc701640890cad83d0019f1a3061005c42021013085449ac000bc1044072000959a10058a0a8013f1210507fbd84003f7b1000fcf41005c40001fa28200604031e029cd85218f0b160)⟩
private def x51 : Box := ⟨(69,⟨[47,73,127,1531,16381,47533,131071,524287,579583],[],5316915144671171248866882326281422997,123,579584⟩),(unpack 64 0x18f0abce0be3bf346010aa40afbd005137124015142001fc88fc51003feb31420067c63d6742031f43f17950a8243fe2c1602c5052005f8a000a17f143281e440569000c5c8006aa6892d0519f9b08604bef3610067d63401808cfc900035890006b121120be007bcc3c142fe340003f97b081ab16150262c0001fc88fcd0008fb040007e4a2841038812058a0aa411210a1f0201cc03de2c863dec1228afade8003f00f920c788f7c508595863e304a03c88062080d94001b908017208038c0002e41003060009f2bd0c9007ef410a1e8201c820210102c03f04fbd88512f40141e405813eafe00ab979024b7c3de124f11f9c10b631e05fc500524f20)⟩
private def x52 : Box := ⟨(64,⟨[47,131071,1048573,4636663,25083391,153064063,386356351],[],11417981568716390733967631954732833242299076853,154,386356352⟩),(unpack 45 0xa3d10260e2303f48c78d415096b0007f2b3d0003f92d160081c48903f07a0007e1a4632d9a82a06a10085251a80020196c7a0a80f42015e82503c800413651a8217e50d4202f8348820c20494690017c1a4214690c8a18f6c01c4c388492ad14111f149450417e0b7141017c26282482c50003f044801fe28c7927bf840fc13e1a8404610a81a4217ea0d80007e1e42a03c842fd40f8009f0ff06b080fc1a4201f84fd8f40)⟩
private def x53 : Box := ⟨(66,⟨[47,73,127,16381,23767,131071,1048573,4636663,25083391],[],696898295462980180137736251277433217796177,140,25083392⟩),(unpack 64 0x14f8f79278b3ea9de57f38252c1c51003e524d422ca31edc2914690008802c20005c400a6b08c3b204042143c8049e9063c63040f7a968b100a8919215e860ff2a4f4007f94924f8b02a41e4202bd80b0a8a0892d93410255361014990031e0a9a001f825e8403f2d2f4106fed258a0a925a2820a945040598a0808007e5931400a5a28213e0b7c080fc25e8201f84c5804831e31610a5a2821fe1ef2863df0011f590abc93e34602fa47c0806e62501e4002101000be91e840a3d0810c211613e57a0020e22007e1e4000fc22403062082184200fc3c8063c0be93505629a8228691051a8208388405790050f40)⟩
private def x54 : Box := ⟨(67,⟨[47,73,127,16381,23767,48991,131071,1048573,4636663],[],1361129537590306749399546364617636059377,131,4636664⟩),(unpack 65 0x6de9de13e397a87f8c7cf9003eb003f98b00017ea9908b2097d3450b224f18f8e081a706100302100599002b47be2c41bf14e31f182027c16286063d228b0828f21053504040063c914d841438a0828f4101001f813eb3d8400fcd4110308417c0d41010013e15e4202a24202cc58402c50037e29c63e2c204f85790809f1516018f1647b0ac51e822897a100af21029e4000a08200a080141ef1ff4d0814ef42005c4400b90404207e03d0000c100063005063c67d34100f7cdc6002c867df80002fd6644281c482431e3de017d3410b22284053d0820711007e0f2000fc1120081c44083884581f9314000fc1120011e08200e0c206fc49f731c0)⟩
private def x55 : Box := ⟨(72,⟨[47,73,127,283,1531,16381,47533],[],37779379801674406533961,76,47534⟩),(unpack 54 0x4f96f431bf05fc47e58a1057c11f0ef98facd0c07e24f03f00bfd9a1007c1ef005f79a08bf92b08f7cd0c23e2a463e28218f0bfb15e8249479112a1f8201c812507a1140f40281e4201c8202101002889058ef957a431e318004f923c17c23e4be6df362027d60be7b0007e02ff6282002fbc50477cabc18782fbc6802be08f8b121481f8d11f8a08a1c2fe2823be61e50c7b85fc6000bf81fa5e8416c7fcf60902fe1df58b08c7805f8cfac5085248910f7809fd630122acf802831e311f8b1802e41015e4031e1228b0a41463e282905450459033f1410110080014080062e41029e42056a084184000fc97a0c80b1411ef9057e47eb180)⟩
private def x56 : Box := ⟨(73,⟨[47,73,127,283,1531,16381,23767],[],18890087302429798668139,75,23768⟩),(unpack 50 0x2457ca7a280fc04f96f421bf007e55e98b0a8af80ef95fccd0a47bc0fc5893e686585f863c3deb344005fc0fe6684281ef18f0ff9c100af22015e8001628005c81fcd080b903f9a08061f2b7561900f7dacd8005c81fd50005448003e03fcb28b0804f9463e2c2003f9450405f0c7c9e2c1a07f82fa5e805908f8f411df2c88f863df00918f03f1df5957c58003f00bfd99087fe3be2af15f05f79b08ef823e18f09f0cd8823e02fa463e24011f017e4890a85fc0bfb7a0001fa5e832017f58a0da80c7cc584b61314012a31ed8121f0ab7d080af2150af811f98a0809f00bf141007f69450403fe4b1200a1fe31ed41004fdbd04007f2f4190af82c5047be42be163002457ca3df140)⟩
private def x57 : Box := ⟨(70,⟨[47,283,8191,18541,47533,131071,195967],[],633829252572322872016686092227,100,195968⟩),(unpack 77 0x3995e86185ae4400fd23df6fa1007e1e42021503582c153122003f4a244021501ec0007e9460047e40b14105fa8b45040bf50fe0900fd67c0a809f1f040be9031efa0302390001f8790c803f1ec1215f38893e30431ea0ff191824807eb450c483fcb1420bf07bd478d08288900504f9e2829003f45800c2821080d04105112018f2af027ca8e05a463c07e460163de09f0a2c4480fd68c1004f95141143a2c600a08607e03d0c20710040810284f81e8202bc8416af40030a102021016d340048538001906203f01e841038840171004081081a3040048c78f7c7003fc06f8104f80bd0409f018b02804f918205f5a44680c048202463c07eb45064b6114111f524450417e2889080be08a08c41020283fc6450543de0ff1a2c2007e2244007e94504024086431e0b1a09003f22c1a7189c827184e2150c783fc6f40)⟩
private def x58 : Box := ⟨(74,⟨[127,283,1531,2971,8191,13723],[],4722664688886033383441,73,13724⟩),(unpack 68 0xcf84f8c7a9b06017d2d225b0f78c93dec62d863dac4056a2008005fdd5e80355702a0b6018f047ead8002b4841ba90401fcac8400fe5a80286a103ab582452e02d20b6852a3b6045168206a4058a13ed4318f2ac9fdb0028b20480fc3ded81145a006a2be6b2061eb64feda1007f2b2206ab61592d700007f2d4023f1aad8006ea62015c0aa435000544400beb2050c7817ed800e33909a18bb9080ff00fe5e841817110f7867e382fc5892007ef210bf2877a0d85f946d00efd80a2840bf507900a0de42a11f91b01604f8af80503fc1ff98a0c8c7807e5c5853601f9f4161bf0c0fc63e2c0a43e0bf87f8f7bd80703f21f30f6e0812c89c0a9074c3b1841fe63de2fe6f08c4310540790a813e1e8200fc3d0407fc82f9e80032d40)⟩
private def x59 : Box := ⟨(74,⟨[47,127,283,1531,2971,8191,9343],[],151120107909955830749107,78,9344⟩),(unpack 67 0x3b51bf1e8805f3556d44062fead43005f35043128814047e5e8600bf57a200af21051e8018f91ef15f032147a102e5e8224ad41051f005127a02c63c2bd84c385c845247a0a9696c080fc4b5080ad41503500057a0aa41e80503c864a5b5016017cf411656d800017de4408c710d809f518f7b09425ec0043886c09f518f3d8247bc08fabd8400be7a1009f53480005f790803f4b50402c2105f03501425a445017ed4155817ed610230840ad211c3620809f03f3482d417f96b000fc6adb70412d6202b5080ad60015e84503c8024afa002b485412f41081c420a97a048a18f6b0007c190af87be2c2067d43fc31f141913f9457c3df1e0)⟩
private def x60 : Box := ⟨(74,⟨[47,283,1531,2971,8191,18541],[],2361377055843307725367,72,18542⟩),(unpack 56 0xcf84fa8d411e46fc93dac4083fc63da840cfe91f84fdbd8803e1c07f2f420df9c5fc0fe5ec2a15f188f91421ef2af07f842fd1622d89450c28448c040003f22806024100483fcb1420bfb14d8c08a08a02ca09f6c5049007e8a00bf96c9468031e09f0f782fa303250af823f163b5013e458817e408b00c0904011f5005fc5880be079002fc00bf140281e8201388007f842fd141013eb05f4506c04f817d16090df9c5fcb14124f50af8c47d1410c781fe10bf8a09609f0c782fc50463cb04f817e2c03427eda823427edac2007f2d21b1a07f2f60021fe31ed41033fa13f6f61001fcbc881c0fe5e83215f1cb16118f507f97f8cabe302900fc448803fc2fcb1420bf005f3c504044080027c17cf141001f9140b48c780fc77d180b0df9a07f3160)⟩
private def x61 : Box := ⟨(71,⟨[47,127,283,6121,131071,149503,380383],[],19807111069944942613157641501,95,380384⟩),(unpack 79 0x2c2bea1df3d0ca09f18f08fa288918f5a9143005fce28320ab8c2014f40019d00e037208c05c82180c18093d438c7be8460c6005f240cfc508018f58a107bc2af162c6582c48c2817e8a0803f2e62820161084ab580287a00b059a01215e44b590f811413e3d004858a0063ce7c3de4c684524f21009f2a282162c48000bf05f8a100710280f41063104611842494790050a7f62826de590fc77ce2c4035c6080298b100af4002cb3415092e6c49003f264030140800172081c30800017de402c83fcf4158a09f7c0240b123051dfb46802fcb635f24f4604156f42015e420b2c5007bc2adf802c83fcf400902fdc50c63ca09f23f3e005a931420bf01dfb58c0817c0bfca300013ea7a00bf87bd283e0bf71a00c7a827d6f4018f907fa8f62289b7a104a9e80053c840be9067dec05127a1008e21501bc8402c4101b10427c170017e5b0f605857d43befa0)⟩
private def x62 : Box := ⟨(72,⟨[47,73,127,283,743,97927,131071],[],302232994810737488818157,79,131072⟩),(unpack 75 0x10f807e4bd06487c1bf1630363de13e0b16316463c57f71802d8f7817e8b085f831e02fa2c255e48a79f1810151234863d4c3c8bf1640284fbd04042a06a0005dc88001fbd0c003f7b00003f8b01805c82a03d0540d200110080040010ff7a08003f8a098007f141501141501e400087fc5004a92797f9cfc58c0646fde860509f7b1003de07f1803001fbd0820710280f415035000ad21015e800191bf8d002ae04044020010018c7887e2c409b7c0814f21016628002e19f820806cabc6fe6c02a47bcb7df8031f2a3df63d0031f225f2bd0495b3500b20f410a1e4261e0be17e18f5bf0449e1df92be880579114b18f3d0c0ad4101011f94b2af7d085fc285fbd8405f098a080af6009b17f7a082c9e82059b8b00c7da417cabdb0031eb00bef614943d0450d61011005840020)⟩
private def x63 : Box := ⟨(71,⟨[47,127,283,743,131071,149503,391711],[],2475895094934017162421321011,92,391712⟩),(unpack 52 0xff10f80fd2f615057c1fe0bf8a1d809f017e2869b00fc8a081489008fc8c780fc45080544843fc01fa516101fac97a008f8a4bc8c17e0af40001fcbd0806902415e8250b7b100af41017c2624002bc8405f858c00df85f8518f7a083fc5fc03f97b1007e17f66b0480fec3d04a0d2150358806310084602e20010808006308084040900fc44845fd201f927be80a07f827d14117f013e03f450417e005f8a104f817cb3d042fc0fc35f4017e05f045040be079081f80f41021c4201ba08017210730ba040401c61840002e4100306023f50af83fc17f1a0)⟩
private def x64 : Box := ⟨(73,⟨[47,73,127,283,743,12241,131071],[],37779510139984249498331,76,131072⟩),(unpack 75 0x83fc18f7b10b7c7bc13eb7d102bf21df57a1ac07e0bf18f7d0063c13e28f7c50ca31e91ef12fc500a1731432c13e57a08017cf200bf01628562a4f41902bd0cab49ec05487a0140f211030800be4863d14102cbd80504f8f400c7c805fb8a08bfad44c50423e951e8031e3de0ff51e822897a192a35844abb5940544002002b50c14d20010008014d410100b916c100aa800400be03c8014790007c4fe31e13e5bd843fc03f25e83613e1bf0b14118f503fc98a12d431e13e45045fd2b03f228205f1609f8a182f858cfcc586c17c0dec003df24be07f16002a6242162c50ec5063dec25097910a25e820162822c545805098a00591e84018f0bf7f180af20005c4000b8840b05f8c00951e8203104042020b2a44504a90f61051ec201cc202101011f8c7a8f787f93180)⟩
private def x65 : Box := ⟨(74,⟨[47,73,127,283,743,12241],[],288236987128993061,59,12242⟩),(unpack 57 0x182f8af86a2863c95a204f9435081fea31e96b000fc2d00b2ad8446184049564410a200a348850d2048c7a8f79b8013e15643613e15ac0027ed6861fe504f9a8603f069000fc1a8220a2001f859084288405f168209944049564610a22145a002f895a082ac8441440b691a84b721ac0b929b022a4d40b18f4aae003fc03f95a0d84f837ead41b5017ed424a86a085f96c6a008fc805f6a082fd434844144004f96d4301f803f4b50a402fdb50240af95e836a017ef81281e4202388003f25a43649e03f25ec001f083fc31ed41013eb6a087f807e96908c787f92780fd2f80)⟩
private def x66 : Box := ⟨(70,⟨[47,3061,8191,18541,380383,524287,579583],[],649038139091226796882433156980927,110,579584⟩),(unpack 66 0x163df222df23f7c1936a15f7a085704fbd85218fb2bd040fd2b1ec2152da15096a080af21009c405b48f4316c67c17ef41093d205f7d00502fde4218f928f622d431ed821496909413e1e40046114803f3480147902d431e3e04107110a0f200a112012a11f7a081817de82d04ee419056a09418f76b0825a820161080af402a43d0801fe0bef215a80bf7a18a1a86026112453501214f400194402001080800cc61013084027102431e02fbe080485922f4000b08001710890316000c60400daee6201308814d20029e4004388414389012017dec21477b0b81b184042083880283fc2fde823413e0bef40)⟩
private def x67 : Box := ⟨(72,⟨[47,283,3061,11887,18541,262111],[],604465349534429782076149,80,262112⟩),(unpack 35 0x1856a248418f6b0941a42286b00437621cb42bd0c1817da82152d4100b10642da8250b211526a0146350406101402fdec20202456a08a05fb5040944048ad215096c028cb18f7f12d22bd04a702fde84026109213700005f7a08605c402457909215e82283c8404008690941a43250d60)⟩
private def x68 : Box := ⟨(69,⟨[47,127,3061,8191,23773,131071,149503,524287,579583],[],5444527506566687884652133905675416367407,133,579584⟩),(unpack 75 0x31e04fa84d0cb20af86fee6841520ff1ff9c005f8a0ff0afa683602a684b02c582463c0b1804d816686284a6485802fccd04483deb18005f00ff0f785fce04007eb24f9b10c783de482fa68292c58d0816de8204bd04057908058a05818f1628015218f8c00287f893c2fe68230f027c0fc31e55f36207bc03f0c7c606450f40063c03f4c58427c7bc31e162c218f04c68402c50059162ff3410bf0a047e682015322502d34201ef262c4022044059790002810058b141058b38003de2536116153410b0aac04a8114011f2c80bfcd0423e59063e30090166842815f911f9a082f803fc17f32118f04aa688a58abc3de17f382050f7dc6080958d080a890012b122025628200b320012b3400a1ef5a704092a646e0958c0024a9a08009d08540268004927aaac033e018f98d08058908e059b04a9622803204504524f415093d040a7a08b28c7bf026c0b14011f49443e6de2ff380)⟩
private def x69 : Box := ⟨(71,⟨[47,73,127,283,3061,23773,131071,262111],[],79228818223902826655567114371,97,262112⟩),(unpack 48 0x87c7bc13e5c68418f01f9314190df8c7853e59a0927a857ec4cd85604fa89a08a0dfac27e684090ff81fcd002fc057c03f990927807bc6668624166840262c401cc2021010005890802cd0000f7ccd8804c5840420032200059908016a8007f2b031e9c22561ef2c5840171002831f163501122281141001910802cc880682fcd00040504dcd000b98c0805890802cd0014b8b08084166d1401523d06c63c51f42283d005488a0d851141481bf5c6845045042924d806c25140)⟩
private def x70 : Box := ⟨(72,⟨[47,283,3061,8191,23773,74167],[],151116670082074655955037,78,74168⟩),(unpack 37 0x31ee03f96b1122b50c52dac031e296f80b142fed6095887a10c7aa43d09228f221641fe7c0804e201413e0ff7b080af2124a6a10a1ac6007e690008004402001058a350520d410430842879028c7923d04b285fdec20617109207e1e8604621051b0161463dbc004621051b01614dc0041c836287e01521e432558f60)⟩
private def x71 : Box := ⟨(73,⟨[47,73,127,283,3061,8191,23773],[],18889838450131650671581,75,23774⟩),(unpack 78 0x41fe0c7bd10315a8448ad6203fcafe417db45601f96829156c20510a809f5a0800fda8202101510013e524f6c0803f2d84a164003fcc7e417df46172af62015e84027cade0004f962800631eaf4118f0363def615896b05803f3505215ac203485425a8202bd04003f7a0808004f9493df02007e6b0941a412b10f612a43d05448f410504fbd0448af80fde4005f127e827cb8b1057ecc2c50c09f505fd141037e1fe3bf05f8d0801f8a7f62c255e049f67181025e8202bc8402c50141ff2077d34301f941ff205fe6c20c7827d411f9a100df87f8efc17e742003f14fecd84c3cf3c093ece70455e496f863cb364281fe13e7902c15f2a280b087c57ca9a02c1bf15f2c504007f68b1002e200151201493c5c5840c796f893e63822c2c5042c7bc59b01603f1bf02fe6c224017e68217e146cd02542bf611f957ce007bc1ff222282027d44485431e0ff918fc68003e6827d6f41063c13eb7b0801fa5e8360c780fd3160)⟩
private def x72 : Box := ⟨(75,⟨[47,73,127,283,743,3061,8191],[],590381944577790621671,70,8192⟩),(unpack 71 0x12a7a21c17e37e24f7c08605f350408ee61071b905493c6fc5be0087c67ca936f7c1819f05f27f18f7a10428840400c1fed410151069c07f2d4415f1ff03fcaf4301fb863cda8401f99681a03f32d0013e01f9a42034801fe04f817de8201fa4d4110510c885c0017c63dcc56a12d983d0c07e4887a1050f230a63c8563de51ec22acd6101100584002bc80b591ec21647a0496a3f0050790c8a15f3e015661e8248831ef81164b7a0a825e8202bd0063ecc46c0ae446a092a348895b358540d4201000984164a9b417a315ec231f2e10f7be056a61e82ab1ef31ec2143c882c8f410104851ec001f6847cad4136f017c3fc7bdbc22be007f6f41515f009fb8a0cd81f8f784584b2b1e8223e2c8f40077ca31e7a092f817e2be3ded80)⟩
private def x73 : Box := ⟨(76,⟨[47,73,127,283,743,3061],[],72076906919520281,57,3062⟩),(unpack 53 0x956a208fe4a6c184f9278af947bda865a5783692ad05641a84b549a80950d402c0fe5645692ad09641a87231eab360050d2105348050d2102b482e4a5a0a54590852c82c92b506e4535052a1a822869016f81f8f787f831ef810dfac0fd2f6202fc857ca1df450863d41fe90f7c589201fad14201662440be0919f8b002ac7fe28259018f8a00f7a6c07e7d02403f2e282122c50817c128a0009d040283fc1ef98a08a09f0c788fc70007e1ef0bf15f2d8402fa504194820ab21918f0ff15ac001f013085c098821dac410288406c40b063d4d60)⟩
private def x74 : Box := ⟨(78,⟨[47,73,127,283,383,743],[],9018443433576043,54,744⟩),(unpack 52 0x3f166a0927b8abe4da2d1ef24f29b42283c9417e09f07f927947bcf4325457c7bda862ff215a820bfb15a8007f0cf941fe31ef41001fcbc88380fe5e8320dfb8b18118f24f03fc5316248c7807f63df1a10a11230bf0162c20200027d6282001fa282082042032100004fac504602820820810a92b2300b027c63d51619282284503d0817c0790002e2011f509450417e0a89080630420240fe282002fd32150922c00240fe681621fd00fe62c005f027c9fca7b08b9350414d2138518f7a000fc4bea91ef3d043fe3de518f3d04d21f29ec21e47bdb0001f)⟩
private def x75 : Box := ⟨(71,⟨[73,283,761,7927,8191,98047,131071,524287,770047],[],1361131563746463574840468988344250041843,131,770048⟩),(unpack 49 0x9f054d0cb003f18f9a1809f059a1001820003f07bcf361003f187c957cf8028448402c505c018310b13161121624202be13eb59a10027c0fd120001fa5e64200b34109f00b320081c4023e480cd86417c17141280f7cc6047bc17e2c62c49019f18a08a0f4048162823be093c78b085fc1ef0e28205f962cd0802f928a004f80be11400007f7342060604200c7ac5040578a1852c63e304009c08c04002cc50002ccd0003984042020081c4026072082184228690aa566a005f8019a0c82f82e280584f83deb1e0)⟩
private def x76 : Box := ⟨(74,⟨[47,73,283,761,7927,8191,98047],[],1208940780572548981237859,81,98048⟩),(unpack 77 0x1a04f8f7dbd0c57c25ca28809f0a2af8a0807e0f210108148202102b481457c2e53639b03f0268628af894d800ff0abca3ff3401411222c2cc504057a1805840918f1607f141015e8201388240af40b048c58640a8909645bd0801721012f810108080057d0057d646f0007d41fe249a1013e1455f342007e1121010851a8202611029a40053c8027f007e3de9b1009f1512017f007bd6682a17e0450018f09f151412c0fc4c58428790802e20015122584f82c584903f08a08a1fe2630200c7ac5040544892595e8002bc846561e822a4d2154ac93db41231e1fe151800af84b98f00e01fcbe8812af810104825a2c52a04508a0448166c114101014131415026282016282020009f18fb7d0801fdcbd064063ed62836a128a0a40b141141120)⟩
private def x77 : Box := ⟨(76,⟨[47,73,283,383,761,7927],[],576544144673599261,60,7928⟩),(unpack 79 0x2456a10815f5bd0c03e19f01fe49f3142341df09f58a102be05fdac5100ff017e5144b00cf81fa68411c6820880704202f809f127c782417c063d1a023f90d2cd06c2fc05161482f85c5864a08b0da82fc22c2502240027c57b04807e3a282a027c448004f9ab1410007f142081c420be907b005fd800fe300a0af817f69c1863c09f162c13601f9a9b0c940ff13400c7813e0cfacd081c149080166462818f1ff4d84057d2b141063c1fe54504027caf400089058120bf341281e40a013e1ef8c0817c08a08517141063c262c22c2c5042c2cd009001fcd0828448417d208b0808028264320bf608a0952114102fd4228202001fe01fbe0063c0ff02fd6301621f305fc7bd66c490af897141b2827c45056c04f91412403f228228228220c4084c08820dc87bd455e61f1c01ef90af8823e9b0863d41fe02fe683218f03fc05f9a095609f366c21203f26829141fe4e0417d204d805be11f87f8f7cc584077c27c63d628231e2df08fc27c7bd670019f01ff2f415047e2bf6f600a37e49ed60)⟩
private def x78 : Box := ⟨(71,⟨[31,47,283,761,6121,8191,149503,67108351],[],40564819487306194619816257532021,106,67108352⟩),(unpack 59 0x18f8dfc77d628c0dcd41005c84013982402f60061fa33e05f8c18255e45a16e5e42164d605096a000af23005020015e80a06a0018f48a28800b890206fee62c2086c60081b8814c35ec0a60d400b2a66860916682201a444006040b2078a02892478ffecf892018a08a0f2001d628200a040a1245002c4dfe63c12063d5714195167a01b78a3de23e7d1ad2360049e7925f3f1051642a0b60146b20053488156420a69080840402cbaf402cd4d4138c4730808e2151d27b001ad00287a0850f410108080a0c785fb5804ef2bf31f0bfac6040cc40)⟩
private def x79 : Box := ⟨(67,⟨[761,6121,770047,1048447,4194271,8126431,10577407],[],348449166174672947890043233889155759117471,139,10577408⟩),(unpack 73 0xbf05f07b1024f0cfbbd800be0790818f38bd1058d5ec80a944940a79101ef903f3d014079002a6e2861fe1578c7a9f400c3c63c3fd5181018f59458457c2d51a018f0abd643fd16129723de31f1810ff09518f8c080fc1314100b14150112003f04bd0404490c7ac0fde8224a7a104f851e8403f03d8020720808028790802e21015f003de13e18f581fbd800a98a0d81427e282063d613e07f1405095c500245ac20a690815a8231e5c81fb58048463df0407e12d415035045c1b080152f21029e8200b88564a9e8213eb14f4101fa43d0404013e02d6010f96358b181fe48be040a790d809f1ef57b08240fde4207f207a104f941f00283d001bf496f88c7c6080fc0ff25e82a027c7a0c803f1e40054c484027ca8a0801f889081207f14103f485c68027c2be05ec02acdac02c6af4109f0af82d60)⟩
private def x80 : Box := ⟨(71,⟨[73,283,761,6121,8191,131071,253951,770047],[],5192304513177862586219845265480851,113,770048⟩),(unpack 72 0xe13e1ef2a284284c4882fc0ff0abd62c202a24433e05ce410c78b6d8050918f7a02921fe24f7e01690628800fcc7c6fe718200b14219f0e63fee405019fb7a000841a33e49f181058afac5140b7ecf3cf7d6686009f18f19f8a0015d1410017de4202bd02c057c7bd62800a97a08080254c3ee2c52007eb8c0014f21010014afee286b013eafc002ebc855604fb500dbc0af81f8ffcc704007eef2051367b00915f5b7a085f80ff2bd0817e02f6349637e31efa0010da8350240be0f41b518f07bdb00007e37b0808540ef6011f25418f8a1285f82e2c401f4ef11f05f0dfcabe63c2019f918b080af21093ca33e7b095f87bc49e67c11cb26c080584205690031e1ef13e042a6d1430ff0a31e7b0a849e8320ad4000c7a85fc5841207e89000af42018b880062e20511f247a0817e29e8202f83d04041610fc83160)⟩
private def x81 : Box := ⟨(70,⟨[47,73,283,761,131071,262111,524287,1518007],[],5192298568522063198998104325418109,113,1518008⟩),(unpack 44 0x24f913f83deb143003f93d08040021028c7bd04136fa102b484057b002fd84a30802bc800358b180cf987acc6081258a3007bc93e566c205709f890014f40029e40053c800a4481407a080800b0bf59a280281180af21083080054481407a00120bf14202417e2c12005f7b00120bf14202417e2c12005f7b001617eb360b005fac580019f4480042a03df6fa014350a415a8002014350440c209b50af8f40)⟩
private def x82 : Box := ⟨(71,⟨[31,47,73,283,761,6121,131071,262111,524287],[],649037748624103850689153142147837,110,524288⟩),(unpack 38 0xc3c13e49e5b217ce100d55f05f9b18c3c31eb2e5e79e9f0920ff92f866c03de054cd15231e51e8204e7209619f020c272084851602c863e4505650f78c7bd080a7d13809c4002014b97a10255e8402a284020010014f4102b6800958a080a8a082fc15f40503c8020c209b02c500005f7a05c857d47c0242bea5c50c00fd2f61005c820060800be04c584097c7fdc60c1690afa9f4001f)⟩
private def x83 : Box := ⟨(71,⟨[31,73,283,761,6121,131071,262111,770047],[],20282441991015449509225287061651,105,770048⟩),(unpack 30 0x7f82fa463cc3e30406fc198b20065ec402bd040412057a0944b50806210058400210100c1882286a08525fc017e061e0be49f18100c7abd840a7915a435852a1a82283d04040170c4124350450d210a1e80026102825e82a06a0808001f8d20)⟩
private def x84 : Box := ⟨(70,⟨[47,73,761,8191,131071,579583,759001],[],316912977325762151689784778281,99,759002⟩),(unpack 60 0x481f83d0807f94f801093d0d406f44093d683e6fc11529fe57efc209350027c59b021104201f8b400118512785fbd8412af4402dbd0c40c20127855e598d0925962c018f0ad8002b4880407057a0015a8202bd800958a000ef2052449ed6095817b12545a0040e21143484591ef30f6f0142c802fc1467de820c78aef830a590020e22505a0808027c58efb60807e49a82053d0641467de8003f0b2100fc3500044119440b2b1a8007f8a33ef41027c5d7b1003f2d00602e4305a3fe6e401183888a92d00a91a4216cd4103310414d21029e8008a20)⟩
private def x85 : Box := ⟨(71,⟨[47,73,283,761,8191,131071,379501,524287],[],40564907161027243484723465270447,106,524288⟩),(unpack 74 0x283fc92288950b89108f9477c925f8b082fc1467e2c202bc5880400062845241ff8a00080a2fe37e492fc50407f8a33f141013e2ec58400fcd400f784f8a55e8b0a487c0f7ac689409f1df04022070b9000ad20005c82203885641a8004f85d8a2803f0f41005c40039c514044020011c400a6a0019f346042043de31efc101b100063cafc31811019f1c100c028210418413602f60013e56b08085425b0000fc690803f1b4004f8dbd9fd763c01ef18f09f1493e2c024f18f09f29142149fc1ef98b102451421a2208a4947bcf801643de7c0808e20031e22284164449024b59a104ad534102cbd800544800fc24f40055a280a247b002c899181f825e2c0055ecd014248b00d11041085e31e230f4e8034449000ad2091457c7c007bec0fc318f8d092a1e4217e28bfd9e820bf16cfa0)⟩
private def x86 : Box := ⟨(71,⟨[47,73,283,761,8191,131071,759001],[],154742931699498931004203181,88,759002⟩),(unpack 50 0x10ff247a1013e29e4400fc37d1002e42049ed1ef7a0280f2229a6a0892b58c00be790029b00a0b410102c818f6b0018b083413e28f7bf84da05c84512d200bf50b790a88fc86b0283fd23d040fc1fe930f3e04605dc863de27f065f44901f8d4200b08050d4150348017c63c49e8a036100a1a820569080af4024ab420100a2d000bf22d84040053d06c0d5ec25347bcf4005ccc4105f12690829a84020010825a820161080af401df0849f2f41911f08d40)⟩
private def x87 : Box := ⟨(66,⟨[31,73,761,6121,579583,770047,2096893,4194271,16777183],[],178405970606594282787842148232000542824714779,148,16777184⟩),(unpack 74 0x285fcd8c024084040206710002cc88022436a12f44482bf0c040000fe24000b88417e00bef40482bd88040283d84107102543504507a080816a131600c783de7be58a0ac18f37f2c5080a33e31f162701ac594001fc4802038210018108058a058007f14148017e300102046b0482fcf845045016213160b18f100bf8c0a400bf140180bb841038200c021ff3810409109820920808420244006ac58403182080359b0149b2af450c3fe28cf8c7bd880f2f8301abd8c044103881640f2000b3040400084fc6040422020400357b080283080854b08b000d9c00cf9aafc10e357a08185061009021501a2c0d525ac2056b080c61010840e20293655e6df1c0)⟩
private def x88 : Box := ⟨(69,⟨[31,73,761,6121,131071,524287,579583,770047,1048447],[],87112357840431586479205102683095969976649,137,1048448⟩),(unpack 81 0x51ef0c78f343b0a2be98a00927f5127dcd105fc42f153c7bd6744031e0ccd8831e05be17e9b30f7803f5bf000b58a101f82447e3c002bd80057c09f05f30fad0818302000b1200076082020015f02fd6688007e2241200fc4480007e4480027c05f4d04046e2002a4c3e6842826682061244012782c5845858a1028f210291400b0b34000f80df831eb3432811219011df7d19404fb60540d602811420030205002fe3c0503d05407a0940f200f7803f1dcd90504486e463c1e8295b0f4115222820a2282016240610710860e43009c40143d024a0f214940ff46809031e318152418f45006de31e00fc7be674036f03fd57d3bc17c5fe742180c109651b140524224252433ef410c3b90dca0de8402159b07d00c0306104102150c2300083721002e200a0e2c02477d00487fabd81449714102a62820060820319f183014f8b928c7cd0447e4a8abee68208f92af60)⟩
private def x89 : Box := ⟨(70,⟨[31,73,761,6121,8191,131071,524287,579583,770047],[],680565944745871870348400058445719325897,130,770048⟩),(unpack 63 0xb2af09f02f831f36312093c66863be1424f99a100518f9a2141314009f503c80204084507908a2de823fe033e6e420cf818f57a08e54a304052240046730024f0f7cbf007bec059a09878c7c81ef58b0a42d628600f7ac6080545000b58a100af20016b3a025f509458c33e063e51641c2be8400c08016a8a1002e200149a08018101a5aa284043904042a06a003149a1000c880044100304e21062a24019f057b100af23010008002c50070af2202308404750070b14000f7aa2c2018f946840271080a8900a251410a4be8017e14f600a43e0f7ccd081427cf4051ef24b8d0028f2000f9207e1ef5927ce86407f8b120)⟩
private def x90 : Box := ⟨(71,⟨[31,47,73,761,6121,8191,131071,524287,579583],[],41538502718737918472995547995055897,116,579584⟩),(unpack 80 0xf7a8af8047e68601f5827c1668448f781fac55f382050ff4c500289b9920ef8a9e2a674205f0f3d224f9c180af2018f0951ef8d094077e628604ac60804acd8402c5000598c0d8017df0004ac58804acd1002c50400c100504480301810850f607180c084a07b0808000bfb8b08080501df99b004f817cb1ef7d0010f953343281bc816093d47be34042f057d659d0800fe5e800a3c8144ad140240fcb43f24f9b0804f8b120b1ef36f15f30f0f3c2fe6c2481f8f78b9a1854ae284006042a4d95f91400bf055c50402c504a09890052514202562860a1c48005448428d4118318410c210a1e4002a2425069005f80b1211ef4854608a0d20584ac5081a2f04305acc58c0ba8a080af20017534100b12003f04be00031e3716102d666c207e04c600018f1b9b02d643fe45802c18f39a111f892863e6821df152b9b0820e41041c40065618f9b0814f20)⟩
private def x91 : Box := ⟨(71,⟨[31,73,283,761,6121,8191,131071,524287,770047],[],332308163564289738154150857668597197,119,770048⟩),(unpack 74 0x146fc0c782fe68403fc902fcd0812784f957343021f0666c800cc58c9058a08288910283fe62c00507fccd8001711140f40023085651ac120b58a09564bd08287a1802e22000fde80a03fc13ef60051e44013e03f7a00027c07f14004b70402c21015ec0b147a08a0f220a93d040545802928a002faa7861f30f9b9d10031eb16118f02dc50863d6a3de3e0c02c2028350c0400201436812ab1e844ad8f610a92302055c780955916028c7c87a096a31e3d8495857dfc21647a082c83fe3802be0be12f60009c40a04c505407a08082c481f9ec2021015ec202bc800f781f9a49f3610b03f1ef458004f8ab9a0801f8f409057cb02fcd08a0ff2af4863e6c4007f27a0814f2105f483d04040013e54504e683042242bc8017c09890a85fac3d80a04f8f40)⟩
private def x92 : Box := ⟨(72,⟨[31,47,73,283,761,6121,131071,262111],[],1237943623671965642270651651,91,262112⟩),(unpack 70 0x37e0c780bf127513f83df2f4203139086965f442457a282889102a5e82056a100800400b6d410596a0051a441469001288008c2200b08004214b40015e812b15b001878c49f71a2011c440205035000f79863df8002a20950af8d8000fe46a082ac8404009f24f2d8f3e2c720ff51a800afc82f82007e358402c41038b98017c12f6024f13f832f82007f26a10080042a06c002fd893e0c0ad20145a14855a000805168220a2001fc80fc7bc5c508a48f410bf0a3c84057a09881c405097a085f815e423de914f82285902c4abd0812af42015e840162000af2002562c095063cf4000f81fe91b7ac58401f8d20)⟩
private def x93 : Box := ⟨(72,⟨[47,73,283,761,6121,8191,131071,253951],[],316913528809747381071977070851,99,253952⟩),(unpack 68 0x604813027c31e52af3df8c00f789618c7cd09624914117f4d947bc7fe282a23e91878c78ffc68423e0be276284029c508042639ae40003041081021141e42123d84147a0017e15e2c2017c1c584017c448a40f780bf1412831e5c60470ce61009c4202a240480be7a08a0f402ff18f2af4837341b29f18f2861f334118f91dfb291409703f0c787bd161143fc94588104085361a822869096b23d0004c41010851b0001f384f8a450412df2179dc70c04f87bd5163010815a4202bd0002c2101b1080420161000584202bc80166b162014e28161228b0a42b50028791008140afc9ec03be0c78589128bf893e79e3df31c205f82f83d0804005f03d0640be0cf9e8011f05f12f41015e82203881447c91e40ba1fe49140)⟩
private def x94 : Box := ⟨(72,⟨[47,73,283,761,8191,131071,379501],[],77371567788305343227513681,87,379502⟩),(unpack 48 0x1278af9acaf8302f9841c4603f4d81f87a080bf0ff2bd040445906fc47de88143fc25f8a1d809f03f18f7b0941a4003fc0fc55e33f162015e4035c2e4203f123d0814d6002b50004c2018f01fe07e33ef612834840fc49a8048af817dac0480bed2204f80fc690c80fc5a084fa85902813e348800fd6825b4ad0001f9da82242d410a5a012017de441427c33ef419007e6a084fa834840fc25b04020503484040243fc0bef800a34843de49e3b584b18f0b5044d95ec213e1463dac0b631e13e1e8001f)⟩
private def x95 : Box := ⟨(72,⟨[47,283,761,6121,8191,149503,253951],[],4951778545377284559921542891,93,253952⟩),(unpack 75 0x1c219c8a013891c185c82b212f927b58024af80029e8024a7a08525e82016102b831e946105038a1580c7aa28a31e4818c1a400fde80b207908058403017106800fde4402109b57c01c901fbd04c21880053c8402f86f610534800a790805f0de820a690140ff490fa6c4005f0e6c400322104a93200151401492280012042a9097cf40589245849b15ec217e287b1040e40005c40b1098a08b21e4217e28ef61005c801ef359516158f79498a1050f4200e200104ac162c211f2898b1017e51ec202000b1410050210631004c0e2329967b014c1e805358f410523d0463c291f8000b88830af410a1e420be03c840a79082af953d84147a12849e8002053863d2f40009c42a724f40)⟩
private def x96 : Box := ⟨(72,⟨[47,283,761,8191,149503,379501],[],1208931883833640486238921,81,379502⟩),(unpack 51 0xc56a1a80f2495b03fefa3005c42283c8002f8791127815e8202bc8850d210a4bd00b03deb1402417c1ef7d016e43d80463c49f064857b01629e844857b0a80f43010004e20285d01215e42146c0014f41015e82a037a10080b22e80a12f412e457a092a1e42142fcda1018412a31e59ec0608c421906b10a1a420205486a0881884a0690008540d600830855363500c2b3684225a82a12d4103f096c0841882020)⟩
private def x97 : Box := ⟨(71,⟨[47,73,283,761,6121,253951,524221],[],154743229032009156927609911,88,524222⟩),(unpack 50 0x9595e84a7248a1a8c78ec450448a8c080a890dc835892a1a449b15a809b063d5e802869092a5bd0018a8910a92e28417e02c5080544887bc14f414856910a2c8428d60242bd01412f4002f84a2840b57a1004e4100d160db067a0b6c1a2c1205f031efe05093d840a7b00b90628412b6f41504be0417e02f62281e442813e7b00a027d160015e4231ea3de93582c4831600652242043b8d0828f215093d024ea1e82118710809dcc20a979082f8c781be040bf20f40)⟩
private def x98 : Box := ⟨(73,⟨[47,73,283,761,6121,8191,253951],[],2417876790516188791357181,82,253952⟩),(unpack 67 0x6d80fd2f232c07e97a192b2bd0c548f431ef2ca2af8a0280f20029e4202bc8404122acdbd3fe3c4a0224205ac5056a12f9278f7c5045fd20ffabe8ac0d5e88903af83141e84020101b880504508040201c08050790a80f41081c40902d42143488287a048a358050790c8a1ec0b06af6114112202104150116128112091407fc501606b16002f8797a100be3cbd04586b1610050414960c70005f0f314001512214262820200b28c7c602450f41081c422897b0007ec33f218f2c586e5aa2af46852a718f157c60448431f1810a95c50417c63c093ce30205f904501b603f4bd0463cf21ef2c58463ec6a2302b908c791812542282a4845041498b00f792fed80fd3160)⟩
private def x99 : Box := ⟨(73,⟨[31,47,73,283,761,6121,262111],[],9444832370791141001981,74,262112⟩),(unpack 56 0xc7827d67b19807eb6a1044b50a4595e852a07a1140f22029e80292cf42b18f093d4f810953e04abc28c79f820a690814f401493d05463c24f93e8810710852d80040503c8402fcaf41060b88428d215896c1922b509651ac0b287b00228882964201610051a4048ad21122bd80d4b30f3e840a791014f4070c78a7a08c7ac51ef7c0015a42760f7ab782c418f4bd8520af413b507b0820e220a1e421c17209215ec204be04057a08058b001fa463c3d00b04fae04901fac86455b506e453681603f49e8231eb01fa5160)⟩
private def x100 : Box := ⟨(73,⟨[31,47,73,283,761,6121,8191,131071],[],38685885832708549339168931,86,131072⟩),(unpack 61 0x2df79157945fe2ce063c23e87eb14400b10c01711858afabd82c495ec0026c2000b08545cb60140d21505a080a88017e005f77a084fa9a6c080cf420118831c40043881491a80203888207102c83500017eaf411655e0be7c08399cc009f03f817c2be6ab6b1283fc4bd0e463c07eb3e0004f8af42141e4004388140ff25e8200fe47a1003f0f2002b484041609f118f3605203f1a42286a0881840a43e07bc0bf9a200fc03e51bf063c0bf9a0c82beb16684507fa418f9a159413e3f00027ca8a08383042015e4017e01ef18d01409f1e403dea4fe127817f34024f1bf35171610c787f880bf8b08621e042a584f831f160)⟩
private def x101 : Box := ⟨(68,⟨[47,73,283,761,24481,524287,4194271,8126431],[],83076753498477847376528089105673387,117,8126432⟩),(unpack 36 0x17f2c358a18f785f942af450c0fc063ecb7e2c8001fbc8002c2103f126d000fc5b58007e0d601efb027cda05b247bcf421493d08c14f62083080200ff8c0014fc1029e8402001512024a31e7a087fc28f7bd88724fe20653e8404381080a890808008c21011c806936f8202308404720032b4840caf4005f8a22823de027c63d3bcf3e340241450414d20)⟩
private def x102 : Box := ⟨(69,⟨[47,73,283,761,24481,253951,524287,4194271],[],2596148866297141736528210816836427,112,4194272⟩),(unpack 65 0x2feb30f07bd62cc01f05f96c93cfa2051e800a3c800be128a2808004be6b18106a6280056b1005840206c20017c358404002a28361468d081493c7be3420318fb8b10255e800256684092dcd040a45801258c0815314002f84bd0d40d40092af57d1028c79e8121493c7bde822c27c0bef430290f87fc58401c48014d200593c8404202facd424856a004f851ef6d102ac856c95a08080255a840205136d42010002fac8024af41011c42b0a3def80b0bf287a1140f2200e20101c42143d0120be2d84516800bf524f2d1620956a1029a42056c0009842907bd5b4002fa4d410130840ad20)⟩
private def x103 : Box := ⟨(70,⟨[47,73,283,761,24481,131071,253951,524287],[],81129671414754236087388993218027,107,524288⟩),(unpack 49 0x31e55e0ff0c3e6288287fa4f43003f1e84013720002e209007e6a0941b5040ad410a1ec0027ed4f81007f22af7d082a5e8001f5927f03df7144911f515f0f42285f83fc7b1008e41029e8405224002388002f84f8f419018fb7b084fa8b690827d45bd80a09f0f41007e1e420a3c8547bc92af24f7b08255ec402a2c4020010014f41010077d487c18f98b1023ea2be97d0804f95e8202002be5ac50407f8a8b0801f9a8203080b237e5bd0463c17ea1fe6a0801f9a42286a0a85b50093d646fcb7c05c8c78dfa8f40)⟩
private def x104 : Box := ⟨(71,⟨[31,47,73,283,761,24481,131071,524287],[],9903563340397877223200770187,94,524288⟩),(unpack 80 0x921f07bca23f16118f50ff2df13161480fc87cb8a0804f9712411f049e18f58b100b71430a93d0040d84001624292caf412863e4abcf42025ec802bd0c04c20005c4000604002bd080424857a0008490a8a0019902021005c4002bc8402c50097cb524f3d88172f6404abd12c929f0002201000800a7a100281000840ad40015141010814f401693e840a7a0964aa3000a6c00255e8204ac501a2e5ec63927d08329e820654580729b006927ae5fc120be16f612835000af96b1442d92d410736508084013eaf205957a4dbc5f0214b7d18080057a100800400318404202000ff02f8f7c584902f420c79647c02925bc8493d47bd36d6124358804c200a3484147a05809f2bd80027d5a816027c31ef40)⟩
private def x105 : Box := ⟨(73,⟨[73,283,761,12241,23311],[],1152935145109213093,61,23312⟩),(unpack 80 0xb027cb4402510ac15a0164348c13e29a44382c420851092a5c10084017cd20029880544002101308017c63c4b581a0588604f956420200bf056b0817c2d800ad21504f8b4007f952791ad84bd0490af2102f9697a1029a42292d2104b59002c2100b088040056a0a81a40056a182288010c20041c4030a81010805f1a800569080af40092bd0418f2827de8018f09f14f42015e462d449ef422d4b42010052c802863da8014b20524b802457c17b11203fb6c002f863c4bd8448ff85f0009f0a31ef41027c518f7d0051a42903f0d2114350440d84224ad4149469026c07eb4203f12b439056a0282c8015640a4ada85214d42143480a0d400a96a0815a420210a5900afd827cba0)⟩
private def x106 : Box := ⟨(73,⟨[31,47,73,283,761,24481],[],144117188594747531,58,24482⟩),(unpack 80 0x1fe5350c01fa4f4304f8a3c900ff093e5e8601f8690829b486c29b6002fc49e292fbd9429279b680026e42031efb7b0826d62842463cb7140021b888287900902fb600040046112891ef6b0947bd66d0028f7b60140da42a069081fc87fc97d70025568204a2102908040021010483fd46a000fc20ff063de84027cb791047e493ca7b182fcac3d04507a0b831c823147a0821904102d342800a7a18a2c8090af40242bd0240be1a8250690a818fb6a085cb504255a420957a048bf803f3d842fe17e29e8205f8f794fa0013e5bc86c4fe13e18f3d80e13e43e530f7c003fc03f5a0a83fc96a0a41fea6a1009842056b0003f1a4001f007f269138956a1829a4030a7910a908fbd80292f221434840416292f60130610925350a429a80a06a0817c1a81600fe4f60503fc31ed80)⟩
private def x107 : Box := ⟨(69,⟨[31,283,761,9343,16381,131071,16777183,36829951],[],21267648026387005992135775712778552649,125,36829952⟩),(unpack 36 0x121df863cb1a2005f1144063d617c10915ec00261002819f9900088108705cc40215034814b25e8204611051a4014690caac6a08081407a088184005fc6b8c197f80be1b78c7c6080be0f7a5ec401610008023e50f20002fb50402710002fc59b10017c31f7361029120501142009c42062710002e210831e97b0809843214d60)⟩
private def x108 : Box := ⟨(70,⟨[31,47,283,761,3061,9343,16381,131071,16777183],[],83076752358758755640771763298580333,117,16777184⟩),(unpack 53 0x1279431f3344048fd4acd9c4849e0bf1607143d0005791008140d8001ae2ca03f06b0820e40015e8404f82c5014079080584002d6688083882c0959b1893c031eb3a000b14100b12028114104308015f02cd8142be13161021c4003f12dc018f05ac5096058a048c782bd8005790812b1400b2cc5042c599c0042f1ca31f5a105cac58003e053d0063cb2df96674691431e6df163140ff6b00a25f0401f0004bd805098a08058b0801820801ff03f9b024157abd8122971411493d0406720804e41005060)⟩
private def x109 : Box := ⟨(70,⟨[31,47,761,3061,9343,16381,579583,4194271],[],324518564926184076626727984419351,109,4194272⟩),(unpack 66 0x3de5b98a2120c7a987c58c01411093c90d7c0fe300021091628002101102000a9a0024b14302a62c204966c448a5cd08040142282020041020015e420162800496680146a02c818f27f45100903f8a28013e0bf182103084040206200009f8a00007ef6100b140000fdec20162800142fe6c2a004fc4801613eb1440288f8c7c51000bf2f42055900080015f05f99d08080005f7a04828c7be800a23e31f1420017eb3622c127ac58405790c815e804816684144c580283ff31a0905b7b0000fede82001fdc5800903f1ef9a081207f1a02c86c00a59ec20518f7c082447df02021005c412b29879b7bd84a9063dec202bd800ad40)⟩
private def x110 : Box := ⟨(71,⟨[31,47,283,761,3061,9343,16381,131071,524287],[],2596148665954025280563090088754637,112,524288⟩),(unpack 39 0x7f818f02f8f7cd201af8c7966342028f7c5040598a19615e8002bc8018f0599f00929122029e82702721821842017c3c8010c2100be1e4008f834502451714148a18f7b0007c03f0c7a5e84026200595ec001fac98a1028890a863c263822422c2020009c43363de29f4001fad2f41092bd06455e55bd8448d4004f87bd605f8d089291225093d040579059250c7c68009f2af58dbd66c249e01f8c793160)⟩
private def x111 : Box := ⟨(75,⟨[31,47,73,283,761,6121],[],36033712323371171,56,6122⟩),(unpack 83 0xbed441ff1ef07f94f46049ea33ed610a35040fc92c8407f6935001bedb01fc9ec80bf243dea7b2029a40160bf7a2043f30f11f02fc580292f40125b7a002863de800b05fc5112297180592518f8a02c287be28024a450814790808005790964360000bf791140f21103080a0790808013f635127863e2c43df2124f05fe344b500bf8a112a063e302164b8a0818f07bd62812b1ef02f91610a922442038800a98908058a08018102d4262832b18f0b1612a45c60404090831e23f161144a28322968b001fc0be7a03f1a423de7a03f5bd803fed19f1621831e09fb6a090f9603f97b0c8df8a18fb8b10c7a87f83de98b12463c0fcb450404fad51604d81f84508084080590f41051e4205f03d0420710143fc26282027c2c48401f845040420be097b00164237e5a5ac0127857c7bc5e80a2dfb6b59007e01f386fe493dac21c7588201fea31ef402ac93d7000ab40)⟩
private def x112 : Box := ⟨(75,⟨[31,47,73,283,761,3061,8191],[],147600178617592634201,68,8192⟩),(unpack 78 0x2824f05fbd8833e0af42009fb1ff7b10af85c8c59407e21f502ff314300f9e784f8abd63deb1a30c79257a094027de82000fe2820017e242a03d0055e18f2927cc50c0a7a082931401434840a41010808243deab18f458ca90f6200e42005c4000b884001fc580143fc63dfc2021004e04054acf4105b3d0406720814f410151c02ac18f98a084863d62c20ab4584097a080af601ef18f03f5987cbe81520c788fbd8007e0b8a101f961e84027d4d41007e96a0815a8023ea90f6000fec3e0013e0af4007f8917b0000fe5e8430f007f2fa102d6286147bd617f1610b2cc504057c1002e4401000800400162c000b90804001628095858b00a248fe2c2043884044020005c4123fe03deb141b682c508b6611404b82c5045318f1f01a11d88218f081fef40285bf2da0)⟩
private def x113 : Box := ⟨(68,⟨[47,761,7933,9343,131071,195967,524287,579583,1048447],[],5575196865700618679621083935443742046302299,143,1048448⟩),(unpack 40 0x1231e3de0ff0b3622407e13435009f2284009c084b30f033f163091f460a3d800a7a0028f2102916003de0e308031e0c58c0a790058b16202899001fac1f000b166c207eb018f8c0048f61011c42052280123d84047108048200d03041018f03360019f0e104093d840271080a890068304100c7833607013d8200504f914105f011201409a08806910c83de55a6c202018f5b1ef04f9180)⟩
private def x114 : Box := ⟨(70,⟨[47,283,761,7933,8191,9343,131071,195967,524287],[],21267745218698098432882959025438236647,125,524288⟩),(unpack 61 0x4887c20f787fce0c7bd42be013f3635a827cabc24f9f1496c2be26c223ea484d0463c2fc5587be7002c826841413e31eb9b008f8b2063e70031f604f859a12e463c07e26c42a41fe8a105f818f55c6801413e8a081ef0b162120c7ac58804acc840b2cd0802c500049eb59f001f825ec00a3c840a98c015209a105f8509a0817c249a0859653400a09f13410c79413f63de9c02e407e13411409f22842020800120421415fb8c18007e8a200801258b001259b00085412f40011808004000a0400ab7c0007ca0ff099a10c7941fe26682a31e1ef07f933a11409f1342000fd12005f0099080a4c824a15f173802857c5ccd0647bc15f2d6682518f07f929a08b04f962822407e4504147a082f80f20)⟩
private def x115 : Box := ⟨(70,⟨[47,283,761,1531,7933,9343,131071,524221],[],20282528496207397142711781184823,105,524222⟩),(unpack 70 0xb7c1fe47e03f98b0c89fc07e3be24f18f9c112782be08f80fe6869b01f84d045904d0447c7bcb2063e7003de31e49e09f02f9362281fe02fe6860be1226c0003f2240007e132109f02a2422d898a1829716300b1420100082c058a11408b100af2000b1202809b101830400059900058a1016b1e0016b3e016c2af98d08f78a2e30450945100b68a000b69a0002e2000302058a18f7f015796c30f98e0256c22842a41fe8a105fd852300b1413e8a0a542e2c20162c401628200522000b142005c40000bf34011f2a4450417e288a0ac2fca27f24f8f0063c13e02f934292822845013e4508a04486d455e31e936f8d02401f914011f92863c8d01203f11610a114105f011202857c0bf5cd0463c07f817d33414807e13421409f1342000fd12005f009908a249a0c831e295fa70008641042fc52d180)⟩
private def x116 : Box := ⟨(72,⟨[47,283,761,1531,7933,8191,9343,131071],[],316916321384368024165289447933,99,131072⟩),(unpack 61 0x73e19f15f2ff04fdc608384f8b14306fc07e18fb8c2013e15162007e1e42053d0402ee4100ee2c00437100c7813e187aa7045027ec63d1c1015141005e08400b884071820003b9a01409f0c7dc502403f08a1280f22009c4228b7e1008404004be0c057a100800400210100199c0e04f5c80503d0417c0790009f0b141501142009c400be0224205224003f24f0df8c0fc31f1615827c24504308810a8c7ac13e450007f807f314200fd8b7c13e47e2af59a0987c887c07e3be18f9b0863d41fe05fa68231eb027c0be9a0ad203f134124a13410bf14134102f8099084859a1001fe05f9a0004cd88020c2021010002cd0400b540)⟩
private def x117 : Box := ⟨(77,⟨[31,47,73,283,761,1531],[],9012843255527081,54,1532⟩),(unpack 81 0x1279656c10508fb511459a800223007e6a104ab48c18f90b50809440240fd6c120f7d85ec4524d600903f6b0815ac2026102890ff6a0942d82440c7dbd86d425e82b612f411490ff7a10480fdf0201610054b6000d44203620017c07e0a6910c7d8a6a08ffca83d0c237e07f8c7bd8c111f0c7cbd8c93c05fad62c6504c4816058a2002e4002562860238800c78a8a101f823f92af7b081c63dfc2005f3c8014d40015e804818f58a01218f2be800dbcb31820c78a49e6fc002d624031e02fcaf42281e82203881602f8f6201015605fbe8404000be9790a80bf5be8003e0cf8af827ede82057c13f6f6101fe03f97a08c780ff01fcc581ab621f6c08637e15f6c0813b1846fc3827dec270172103fc00fde82a0ff098b0941fe0bf22820162820b18f98c0804dc4202cc48242be007f18028c7967a0824f4100ff53d0401fea31f140b1ef18f14f60)⟩
private def x118 : Box := ⟨(78,⟨[31,47,73,283,383,761],[],2254682538776533,52,762⟩),(unpack 14 0xc785a840a6a100fd490f423a3f9487ca7dfc0704c4134e6c42017e03f6a0a80bf0c7bd066c31e05f3d840b2f40000fde4324fe0bf847c0fe2c001f)⟩
private def x119 : Box := ⟨(78,⟨[47,73,127,283,383,1487],[],18049024745259187,55,1488⟩),(unpack 1 0x11cc80)⟩
private def x120 : Box := ⟨(67,⟨[47,6091,6121,8191,9343,63463,524287,579583],[],664615645854909001652909831700817531,120,579584⟩),(unpack 69 0x5892940891091514290525fb8a00288a080841258a0012b161b24f15263f16048c78b58b189151410090215b097a000af141b120c5856c49e802c87c02c818fb450c52e514207fc37731819f09b90c2467db42026108b2ebd800f79cdf0216145880a790a825ec0a1245054128b080a8a08185e04003de738c00b6358019f04dc8207bc738a0038c608405224005224231f6017ef625c805f79112a3bd889058e0051a820a690829a820219286a012a1e2c2143d0414790828f41010d944bd80900bef212e402fc5005b25e842457b00915e82382721011840053c84040591ef0c7dbf812063ed62822897a080af41005f18f3d81640f20)⟩
private def x121 : Box := ⟨(66,⟨[47,283,6121,7933,9343,131071,194911,262111,524287],[],5444536310876692943693390006933604725431,133,524288⟩),(unpack 80 0x1235f1bf01f927863e70631e49e29f0ff07bc0fe7084847c57c59a105f802f89a1017c129b081f8c79213612417362009f0b3200a133410c78b09f0f7ad6000be124d04054cc80505f87f8c793613809a484482a6c02be49f600fe53a02c847c57c4e0447c49ea0bf1ef27412a31e1df2d342002f84fa2842401fc580014104419b0401df5585fd29a0847ca0bf134202fc05f18f26c4015321121628325858b00e0c3241b24525f4d04a078b1005890067c070c10030810059b0017e017c9a083de17e02f8c7a74090bf81f969c1000fe5140005f09f228200a08220204212a4508b288b12a411420a262c201624014266c200b3200210220511210019100284c82c31e511414ac22c22a444842a44d00a04f84d08908f81f89a04863c03f5a68200be13e2684b007f233e9c0063c02f84fd927ce8003fc01fcd0a431e01f9734200bf0ff166c2003fb18f39b084f863c15e68203f581cd842418b08c7852e30207e03c8807f20f410a112191422c003f9045012b0bf81fa34005fc27c2cd86408f81f9180)⟩
private def x122 : Box := ⟨(67,⟨[47,283,6121,7933,9343,131071,194911,262111],[],10384648695994165302007087734263113,114,262112⟩),(unpack 66 0x21f07fc962860af80fcb8a21278a7c3fc18f01fcd90a0bf0ff031f341005f09f18f5cd84007f699c0860192089049e3de3560282fc3fc18f4d04505f87f8c7a380a31e1df25734117f4847c2cd8817e02f84d0c05f1639d084f8149a000be25141015120017cb0e682011221506ae6c400524018f03cf74ce0560659b08a120ffaa1052e534152af090f7ce0520a18f9a048a1278f3c3feb4011f282fc4d840bf00bf716100be262c207e58458017f03f30f4927dcf0063c47e1fe0f781fc58c05f8589105f805f114102f84a2c207e31e488b09231e1fe1ef470428450002f84f88a0800fc8908afac03f94680a0bf08a085f805f1140950bf968a1002f84f9e822403f7b00bfa823e9450423e05f9514102fc0be31e458405448448af4192c57b0009f01fda2c20c4410007f803f8a0c803f11214823e07e7b0007c7bc15f01fae284b027c07e31f1612403f2282242c50031e07f807f14118f5877c27cb1c0)⟩
private def x123 : Box := ⟨(69,⟨[47,283,6091,6121,7933,8191,9343,131071],[],10141349213282849385157684940893,104,131072⟩),(unpack 73 0x3fe37e31e09f25f8b10b7c33e2bf607f316200f8f7a3f96fb43fe4b3e12afb10f8c0fcc3c7be70418f907f849b116a09f134218f2d413e4d85648c780fd342b0916680916c5fc6fc93e78223e050bf4d08c00c8854026c202100c1a1002fc00be9a080be099a0802cc814b027c9a08480fc9a08285f89a085f8017c990817c129a08054c80b504f89a0a8c7ac09f2682518f591f84f9878f7cf803dea15f013f342063d41fe4cd0647bc31e07f96682518f58ef84f938116917f03f8c08502fc3fe2840200007f14109f52c458063c49ea1bf027e6c0057ec07e33f14202bf603f19f8a08c78b7c1ff20cfcd8493d437e073430c7c83fc07e4d04b504f89a0d923de03f0c7cd04a01fe99a105f816b3812c928cfcd00009f2cd056007f29b007bc15f03342004f8b3220c7ac13e1ef59a096901fa2c22809f450817c0448001408402c48552b11610291420110080040010810108081463d604fa2800c783fc01fcd054b04f914019fd1c0c904027c2cc854b04f91201ef19f857ec07e3ff360)⟩
private def x124 : Box := ⟨(66,⟨[47,73,6091,8191,24481,524287,579583,1015423],[],332307577700050466624494599042009421,119,1015424⟩),(unpack 44 0x18810234a9278dfd9141031e1fea3de8b10594e288b0a17e8a024017d1211ef04bd0d66c350450d2048c7857e10080902f60083084507902c81e82a90d615a86d00288911228ff8f7c601431e488fbd0048f780ff63440b728c1008404c50402c484006480a03c800538a08018208084017108b15fc0951bf591404a83c84a18f0ff0f7bd04584f863dec202bc8c507902a43500047108549e8201c82021003020)⟩
private def x125 : Box := ⟨(66,⟨[47,73,6091,7933,24481,524287,579583,1048447],[],332307588008088885248857591055401447,119,1048448⟩),(unpack 39 0x16c0d1441457d2448c027d6f62092bd0012af4001fe518f4508438dc861c47210b956a00dfae547fcfc02893d800172080840ad202af1e78c79c0fd1c20c792545801617e31410151210a93d04507a004f8a31f67b0123df617b180584028c787f87bdf036255ac217e16dac205f24d601463c3fc3def61b12ad4200b084a18f4b6802fc29a8205f06900a0f21172a7908953bd84147a08082d64abc87c63cf60)⟩
private def x126 : Box := ⟨(67,⟨[47,73,6091,7933,8191,24481,524287,579583],[],2596155507502292494588083640217191,112,579584⟩),(unpack 51 0x63c0a13f14559578f7831eb183507bc57d249f1611613e0c7c5883de518f2630605224224acf61051e420a3d05407a08c0e4101080809033e3160501e400a4c50802c5044805f8a04ac53e800c787f95122b12a7a1da893d802fc28f4202f81e420b57a0017c0f21009c40b093e55f802c27c18f8a0848f780fe2c20f78a98c00a2be48f7c586c495e856a48f600bf0a3d040be079000fc03eb1ef063cc0fe3044d82f6201308050ff063de8207e24d810130844a9a82146a080c6101080805079048c79578f78af60)⟩
private def x127 : Box := ⟨(68,⟨[47,73,283,7933,8191,24481,194911],[],77371347515801772292042153,87,194912⟩),(unpack 41 0xffb81d72205fc3fc1ef97d1017c4bbd10485ac2a25680071731014f22700be31ed41086a4110820140bf24f78b0007fc5dc260610092b5040fc91a820310440c21281e41202d4110308b42352124ab6b0a82d025605f590944908080047c17dac2a0691082d0001720804e215096b0282fc76a0805f1b6047bc05b8017f0ff1278f7cbd894b1b58428d20908fa8dc014969048efd82d40)⟩
private def x128 : Box := ⟨(65,⟨[47,283,6091,8191,63463,97927,131071,149503,524287],[],10889090317729436158330701068861511099127,134,524288⟩),(unpack 39 0xa0ff01cd0ec09f019a1ad413e063e6c248c780fcb9a10027d49a08a04d005b099a088f890c79668205f0926841012211409c000a4d04502640b604f84c88b609f063d3610a11431203f22c20c44080013ea8a0080d02101514108102105b22c4011c1001211f8d08148908063d417f36055813e45049b01f9141164228217e1444840be128a0a4151615011610108081609f1ef04c7e7c0907f824d82d42be07360)⟩
private def x129 : Box := ⟨(66,⟨[47,283,6091,8191,63463,97927,131071,149503],[],20769331144448434079675256241069321,115,149504⟩),(unpack 74 0x1bf1c07fb16304102324f027d4d8d08808120167162b028afc58ca04490507908c7bd42ff68e001f957c847f6fa104f80bfac50403f18f047e62802809f7908505fc27e2c028584fcd006073001f80f2101fc85c50004efc7bc57e38201c80a13f602ff14001f81e40a13f60f4005f80fc63cb8b0047c07e262820bf02c48417c5a47fe2c4053d0840720080e20092a2821bf14e8b0ac27c2bd84501fefe15004fbc84a009f8c001fe0714300fc1121030b88417c5a5f4000fc1322037e31e5b99c08434f24118f01ac50831e06b1612c0463e6c21422420a2282013408031e0359b014089082f85a63420060820017e2c1201f84488027d48a083fc55e30f18f05f8b0807e1ef2afb458493c3de31eb57b084f8c7aca7b0804e21029e42056b0140f42009f53d0040ce21029e821038840390828790d8596c0008404001f)⟩
private def x130 : Box := ⟨(67,⟨[47,73,283,6091,8191,63463,97927,131071],[],10141342806129212710221826355311,104,131072⟩),(unpack 75 0x1a09f0cfc50c03e0e07e98a101fe01fa62c404f8758a10c7877c0fc1dcd02403f08a02813e1d3429b00fc268201fea0cfcd0804acd103a60f24004f81532100b334301207f341281e40050ef8afcf84002fc0feb0002877c57eb8010204295a83df1620131645482286092c6840400e92cf0404410028790808002c50c00c08450790090b1600f7a4167000162440162820032200059a0005890802cd0063c5171625863c4c6889058a10508a1090f7d967402547d00504d044a88d0120b141093e562ce016098b0920b121120b340500990943fe463c2af8f0000fc99a08301920a804c84a5c9141517245842548b0804188040021010001f839908325f19f38c9042fc02f9631f321511f017e31e8b05818b34118f907f824d0431f247e1fe61e12af9e006fc04fb62c2003f3c506c37e00fdb360)⟩
private def x131 : Box := ⟨(65,⟨[47,283,12241,63463,131071,149503,194911,262111],[],2658477751940115899706254105002605763,122,262112⟩),(unpack 80 0x581fcc50c3fc47e15f01fcc68813e07f8b1625077c13e5cd8c017c13e4d04e301920a804c84a24890ca863d64601208f80fc31f36005fb0bf81ef99a08bfa423e0f7acd0487c2fc05f2d36204f82f8228401f822c001f822401bf05f09d9e08df83fc1538118f0ff01f80bf24f9d0a40fc063e2840262c6a04c504c04e2000b14204dac60001664000608200b360b500c7c586d41314248162842813420149900080104106c548c7bf016a099a04801f91224823e03f45802fd423e114117f0bf508f88d0481f80ff1362b5009f26c49b05fc07e9c005fad85fc26822fe0be908f89a0847ca0bf134115f05f80be26c23700c90827c504d0640fc018f9a0940b9a08c78099b0ac059a09602d502c07f209a08d9222c369288a0ae4a22c295045840208402202ca2400032200108080a013e4d042fd600fc9a0802f83fd3341300324201fc82301607e005fcd0427ec0fc63c23000b03f98a0c815f59668231ea03fd29b0ac63c3be09f2ce84505f83fc31f3610bf005f2e681606fc31e07f3360)⟩
private def x132 : Box := ⟨(69,⟨[47,73,283,6091,7933,8191,24481],[],2417867014784945924195293,82,24482⟩),(unpack 81 0x384f8d7a200fc0a13ef465a4231ef4103f5c863dac049eb48463e2823de31e955bd056525e8211f90af4102fd43d0405fa9b80a03c8804fadac424ad400956a004fa863ecd6007bc31e57b080ff50c7bd0804f96f62013080063caf4090a6b0941a820308040ce21283690809f1a44027d6d81015104855b0487bc56b0012314500f94131429283c5056455e3de31e78a0807fa863e2c4013e5c588027100063cb1409053d84a12f41021c41202c504a1ef0c78e2c212a7905a869c585404488b23de31e745042d8de84013eb7a100af2201d19f720808810d840086710281a80a06a08080027d6f42009f24fb7c080584120ad6095b1af40b0284fc509655e24f284fc6064a3de3bd84a49a820a6905c82bd000509f8a0c815e800917a1863c93c43df2f81041c42b6921f18f3d01cc05c82a03c865463ec6a058f78509f7a0dc8f78ad40)⟩
private def x133 : Box := ⟨(70,⟨[47,283,6091,6121,7933,8191,9343],[],77372944536036570905522083,87,9344⟩),(unpack 59 0x487c7bc1fe57ef431e4d7b20495e822562f4207f856b20128800ad4000fc590013e559001f92348449d5b0852c85416425b1efd5c000af2612a31f6f4018f12a3df716051727a081bb20804d8c4021010004e4200b182560cf8bf000a40031388024af4102b48140d20500e28803f281142144a28202a242243deb718092831f68b00018a1480b1422895c50805790014f20955831ef800186082a03d02c018a0a40b14192967a03805c869047a0820e21524b7c01c05c832b0af419558d80b18f017a0007c1ff1bf18f09fb7a0a843e3de1fe31ef60)⟩
private def x134 : Box := ⟨(66,⟨[47,3967,6091,9343,12241,16381,579583,1048573],[],332307197318019959221396066946069251,119,1048574⟩),(unpack 46 0x16c922860a09f7a005b0e28407bca31f7160052e24424a3fe8a10956a30202dc5880238200087043010048b14302827e28801204204f802fc58140791808140d210104a835800903f8a2802e20015120902bc8401710002e210102825141500bf3d04005f79000af601ef0a49e09f8b14a81e86002fbc8140d210104a8358404090a7c028027de8021698a0c8807fbd00a7cb9519f7e0482dbd000a790850f20)⟩
private def x135 : Box := ⟨(68,⟨[47,283,3967,9343,12241,16381,194911],[],4951760418711262150811170927,93,194912⟩),(unpack 59 0xa3de1bd0c3fc509f0c7bd0c057b1480ef81fbd8423f023e07f14200be1e4200b884c559e82022010008540d8005fc02fdc588040017c3d00003f791142d016003f8a0027c03f35842fe07e1b42a069080bf017de42043885407a0027ec07e6a0807f23506c29a832a59a44950d41009c40952cf40093ec57c2f610a13e3d0400fcd42511f06e0a81a42503d000620a81a42503d00063c5a842e55b06003f6908007ef400a5910128880400a6a000a88804005690014420bf0bc007f92ad41027cab41504f8b61029044144205f02fcd60)⟩
private def x136 : Box := ⟨(68,⟨[47,283,3967,6091,9343,12241,16381,524287],[],81129904196284008096038144797669,107,524288⟩),(unpack 57 0x503fd3144b1ef031e07f316526c545041641ff14129a19f45080fa8b158063c630450228400322102c07f340501141005021504a240504a684a0228202100502050133410059a08024884a026400b145080141840420092219001f936002c538024f29a19f8d0007cb20f43063cb21fefe0526c63cf601643c8463c2c87fbd01231e59628424a7908591ec2b0a13ef6092c63ca8a1028f42015e40013880a9b24f6c60416463d16102da28200e082024f30f09f8e0140f21b28c78f7927cbe002813e8a08240fd141029e240287bc3fd31619003f3d84a0ef41501e4162827cf40)⟩
private def x137 : Box := ⟨(61,⟨[47,8191,9343,131071,194911,579583,1048573,12534271,16248703],[],2923003319826970630572692786974982965329336294829,162,16248704⟩),(unpack 63 0x3fe2bf70497f648600324314133210a262822c2c5056293144144bd0052e516200b120005c412507a08a25f00a9168a105251410030200a1e820200a13321512228014135215122e6c037f2b5114200502007f8a230408208600fc2284021c080041c88001f84504041c88001f8268004f80c7c60408410400fc268018f127d947be282b0f7c8b16203df25470c0140801c6841808c0271000c502001852200110080014080042018a440063d568e0b831d420210050204863d4b8c0828f62025f0402204abc80125890008402c48003984042020)⟩
private def x138 : Box := ⟨(63,⟨[47,9343,24481,126943,131071,194911,524287,579583,1048447],[],2854495832601920349479624078234313410512520497,152,1048448⟩),(unpack 63 0x142fc3fc93c7bc9b1049e05f09f18f1ef4e0b4302f2422d40e6c0b2458a0ad9222c22ac45881b830210ff8a1ef98b0812b1411ef049e31f2b1a0009022029121063c90ff2cd800526402c59d9a1018f2d33420a073430a1fe1354025422802457c0cd84041c8840a44802d259a082d25aa0048b14204962c205228270c41840a44842826420c792faae53c05122282055c5042c98a080589081259a0002f84f8c79341026c668360594d052063ed62844863d6b161516945880b68b180a8a000a8900098b0801810802cd0024a8a082d91810050220151212400fd34000a9904a818fb4504a0c7ae628216958a0849514102da28200e0c200604200b320)⟩
private def x139 : Box := ⟨(64,⟨[47,283,9343,24481,126943,131071,194911,524287,1048447],[],1393799198089563460113104791100344032131797,141,1048448⟩),(unpack 59 0x495783fc93c63c59b083be07e31f25cd0808f8afcaa28217e017c45080be1ef26e3420b958b101417f1420b613e7a005b04fa2800282fe68416c13e3df1400b604fa68005f0945043fc0b314005fd6a4cd0447c0bf509a102fc05f09a100be26e2821fe0598a000be2c734100491081569c1c80a9a18b039a004805f9a00581d50002a64601534000a9a0002aa8002538100a990802aa800bf017c450405f128a080a890d81f8c783df28a11525a3036054588a0448c5044880a45000a2680282242029340149134049622c2282242149268095831eb1611ef2c968b0863c5262c24822c41422440a224201534005493400a1121010d240)⟩
private def x140 : Box := ⟨(64,⟨[283,8191,9343,24481,126943,131071,194911,524287,770047],[],178406235835633326248509600035757248819260741,148,770048⟩),(unpack 56 0x523f09f18fb13a1063c77c0fee49c0805f09f593430165321b02c957ce00007f369a081f8c7807f893e7420047e66c80017d342030a0441654501424f41284bc8463c0af8000ff496682003f224000b340501122001f91410c0a040004f966c0002fd66420017eb540003fb918f4d040fc01fe17f9a1812b9b148059a10027d45480a0268203140800421012200027c31f381b00bfa66c49b06fc63cb361000fc7bd75610031e49eb54095b045042894c8404acd8824a4c8640a8b00001fcc800ffcf3c47c27c93e78231e091dfb9a1ac0b33425011210027d6282001fdc604040480b5410a12aa080319105c816242b902cd8063e4023f180)⟩
private def x141 : Box := ⟨(65,⟨[47,283,8191,9343,24481,126943,131071,194911,524287],[],10889066620965689540612392752235370950741,134,524288⟩),(unpack 55 0xa0ff04cd0e47bc07e31f6268607f017c27c1e684007e31e1cd080be37e127a6c3361b1bf0b24d0521fe0c796284509f0c7d927a2c40954589204608104080042141320b18f0a4684a044885908a00b209a0025463e2840262c6a02282012042053c58000c1080958b001259b0005890802cd0063c1571615818f4c6849058a089059b00a13e18fb45041bf01fae62c2057c958c0d831e13e230492c0fc8b10a4da283250b8a09408a00a4d93419285a68250266809007e450492c0fc9b006de0be13e3de49e79d01463c77c87ee51611df2c5fe551811ef0bf017c63ed1c3482a30002a240095448007e01f)⟩
private def x142 : Box := ⟨(62,⟨[47,6091,9343,24481,126943,524221,524287,579583,4194271],[],1427248092057310204750674475085132081530757551,151,4194272⟩),(unpack 68 0x17f5a54c3c33f3a20b918f0cd0d4055ee3df38210bc91e1ef1b9f106de3cf5cace880c7854d0002c4801b78b95ac100c78555000166400052420345261016aaa082ca9aa000d1518007bd5b73431ef00c7dacd0d20518f548c00644000b322580fc134000b12101081830212d202fc4849288a0c8a08fa3036a908a00a48c7ae680b0958a087bc95228458b2f60063cb245016c129a08a13120085eb1ace881655e13eb383003020015161101c4005684fcd0802c4824003f89000a4d508052682021b90518f4d84a02681200b5612848ab080599a000c78f3361058d66c2049278aac202ae6832031e5b9c004ad9321063c95b8a087bec518f98b09720f7ac5844a88b080410850450004204122008fa4a31e4d840bf2ac63d36100be25340)⟩
private def x143 : Box := ⟨(66,⟨[47,283,6091,9343,24481,126943,131071,262111],[],20769313265547583135723586461837543,115,262112⟩),(unpack 62 0x1fbc5082be038a1013e059a2063cb92a68401f5857e5419f9b0920ff513410a09f1341000fc9908054c8556483df3610a173420099c0802cd041216ac00133610019208016a801ef01f8c7da5340027c93c63d659b084a91210bf0a228205f0228200a043360c7951605027d6450009f058912407e3de31eb8a02d827c3d02437e079b0d813e0b343492780fc7bc63d73410c3c1ff2a49e7bf3c1001f8991058b334024f15787bc07f373805827c93c7bc31eb36114b94508027d48a0800fc890805890ad831f245045248b100924297180010008004002a2c201061010808047c25514105f85228202f89b8a0a849142041020029161008308084040b604f863d140)⟩
private def x144 : Box := ⟨(69,⟨[47,283,3967,6091,8191,9343,24481],[],154746432427075937926408537,88,24482⟩),(unpack 74 0xd42be7a10107f8ffbd881c07fb1430af832c58c03f18f92e28208fa54f210bf017c3d080be24f810285fbd8410c2002f893d040a79000fc02c489203f0890923be07e31f68c0811f15f95450817c24f5c8c7c60427c0c7927dac58807e2463d142334e420420408001c18a418f07f963021203f0c7ce8002c48401668003f1728b080a8a119c10622a422805022422a4268001041010808488000fc4489216b1414a8228208208200e0c20210019100256e243637e31e2927cc50522bf616282287fc88a0804fa9161003f114100820a8089094489a048c783fc2c50003e31e4fe1c07e33f3600d09fb7a08027edec2003f97a0d8d7cabc7bc07f31c0022df0ff1ff8b086827ee28210f837e13f718100af81fcc50641bf057cb3411ef5057c93c1ff33615809f00fe6824807f64d06c50bf8dfca6c22ff2023ea9b0817c1373422ac4a7020a1e70202000b3320)⟩
private def x145 : Box := ⟨(72,⟨[47,73,283,6091,6121,7933],[],73805497189402722043,67,7934⟩),(unpack 65 0x9056a1ac87bc31e7b181fce929e4805f39a8df8f430d457c3def8201f8d04f8cfbd088fc684fdbf04007f2f420bf803f97d0a808a1014f142282e28013f6058b08a01ff1619003fe2c25004fc50431e011f03f9b092582f93610a4dc600a044824058a0ca811412c847c4501403fc67df0018857c4bf1620233e0ff1ff8b100f7e84fdc58803e1fe1a07f314118f09f06fce59b08f7d81f82be34d8431f203fc334117f5a813e4d06477c31ea53e0ff4e81412783fc67e2822be10f813e33f16107f801fec50463c1fe21f15781f8cfcf0008cf87f863e283227f08af87be38018857c97de820467c3fc63de8320457c7bdec0748dfa9e82393fc8dfa927c601ae921f54501aab21f6b00418432518f27f3584287f8c7b50800fdda84292d20903bd8640af2329697902431eb57c0829a80b259a80057c13e33ef4100ff03f97908c789fc0ff03f98b04d95794d80)⟩
private def x146 : Box := ⟨(74,⟨[47,73,283,3061,3967,6091],[],18456715016433142837,65,6092⟩),(unpack 68 0x93588c29ac407f902bd08a48f4150cf8c7c8f425837e37a2017c027caf4518f121ff58a1147be4afdcfc10e13988007e790008402c21018820210102cac6c5885488a1014f42015e4002bc801445041258900a91e82026720804e21049f2bafc091657a1809842286c1002f9a40021005c400a690851a42b0c7a84fb602d431e55f27e094935845cab580240fcf41021c44046710289350047c18f03f4bd880be0d21023088284f9a400ab21029000be0d2192d4d412a46a0827c53502401f9a8003f2af58c3c6fcdf0001f952af18f1279ec251ff59a823c86fdac4246fc57db020a1fed410287fbd801a9a4206a2bef4018f2af24da0)⟩
private def x147 : Box := ⟨(78,⟨[31,47,73,283,383,1523],[],4512327866697319,53,1524⟩),(unpack 58 0x1c19f0b10423e1ef0b584c17c31e23f6c101f8b358803e604c4218a6a0cd82bd08b20f4150cfc87b0944fe1bf24f7b1187807e24fb7b18f7d9578a18f8a10525e4432c63d5f00790c795e821ad897df020a6a100840171000c804a957ac63df022cd9b40b624f442d46a0854b500495a420f7c95b40286909e546a0164b6b00c05c422d957c9f04152d202d47bc7c0809f0f4100dc8402105962c0a0690804e20041e4403772093f8027ee2c0040ff18f8a04ad83d04a91a824a8d4103b10406c2100dc8031e614f60096b81095a09855a0c883504a0d21928f78d60)⟩
private def x148 : Box := ⟨(78,⟨[31,47,73,127,283,1531],[1],4512343338181101,53,1532⟩),(unpack 20 0x13ff457e93e2c42033e1620983de56b081f8b3505c49b02314d41b1ef124f81281e4325b0f60187fcf7dd8c66137fd1ff631688dfdc7fd8c44bfa07e59e80d03f59a803fe21ce400daa41d09d48233ee0d8804be2abe33e7be6c612bfd1c2e40)⟩
private def x149 : Box := ⟨(78,⟨[31,47,73,127,383,1697],[],2256315737032729,52,1698⟩),(unpack 1 0x67c2c40)⟩
private def x150 : Box := ⟨(78,⟨[31,47,73,127,283,2297],[],2256662888700629,52,2298⟩),(unpack 1 0x2c20)⟩
private def x151 : Box := ⟨(79,⟨[31,73,127,283,563],[1],35305103039259,46,564⟩),(unpack 9 0x629fe63eeaa509f05f0b2002f86b41902f87bd6c1a2e25f52100be2c8005f164010a2002f86b20)⟩
private def x152 : Box := ⟨(79,⟨[47,73,127,283,743],[1],70640549088063,47,744⟩),(unpack 7 0x621486e233e2bf521a40fc31eb4000fc590007e2c802144010a20)⟩
private def x153 : Box := ⟨(79,⟨[31,73,127,283,751],[1,1],141283121043429,48,752⟩),(unpack 15 0x1c435220c15119b4467d486928c7ad0061d52080d2001a4008a200c2a2019f3115fa984c3a510816403112fa904041ae26fe6a40)⟩
private def x154 : Box := ⟨(79,⟨[31,47,73,283,761],[1],17660698737153,45,762⟩),(unpack 2 0xc1520e847fca40)⟩
private def x155 : Box := ⟨(79,⟨[47,73,127,283,991],[1,1],282657271115493,49,992⟩),(unpack 1 0xcf988a40)⟩
private abbrev G (x : Box) (rs : List Box) := checkWith Rows283.choices true (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
private def ticket (x : Box) (rs : List (Ticket true)) (h : G x (rs.map Subtype.val)) : Ticket true :=
  give x rs (useExact Rows283.choices_eq_reference h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f0 : ((G x0 [] ∧ (G x1 [] ∧ G x2 [])) ∧ (G x3 [] ∧ (G x4 [] ∧ G x5 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c0 := ticket x0 [] f0.1.1
private def c1 := ticket x1 [] f0.1.2.1
private def c2 := ticket x2 [] f0.1.2.2
private def c3 := ticket x3 [] f0.2.1
private def c4 := ticket x4 [] f0.2.2.1
private def c5 := ticket x5 [] f0.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f6 : ((G x6 [x5] ∧ (G x7 [x6] ∧ G x8 [])) ∧ (G x9 [] ∧ (G x10 [x7,x4,x8,x3] ∧ G x11 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c6 := ticket x6 [c5] f6.1.1
private def c7 := ticket x7 [c6] f6.1.2.1
private def c8 := ticket x8 [] f6.1.2.2
private def c9 := ticket x9 [] f6.2.1
private def c10 := ticket x10 [c7,c4,c8,c3] f6.2.2.1
private def c11 := ticket x11 [] f6.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f12 : ((G x12 [] ∧ (G x13 [x12] ∧ G x14 [])) ∧ (G x15 [x13,x14] ∧ (G x16 [x15] ∧ G x17 [x16,x11]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c12 := ticket x12 [] f12.1.1
private def c13 := ticket x13 [c12] f12.1.2.1
private def c14 := ticket x14 [] f12.1.2.2
private def c15 := ticket x15 [c13,c14] f12.2.1
private def c16 := ticket x16 [c15] f12.2.2.1
private def c17 := ticket x17 [c16,c11] f12.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f18 : ((G x18 [] ∧ (G x19 [x1] ∧ G x20 [x17,x9,x10])) ∧ (G x21 [] ∧ (G x22 [] ∧ G x23 [x20,x2,x18,x19]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c18 := ticket x18 [] f18.1.1
private def c19 := ticket x19 [c1] f18.1.2.1
private def c20 := ticket x20 [c17,c9,c10] f18.1.2.2
private def c21 := ticket x21 [] f18.2.1
private def c22 := ticket x22 [] f18.2.2.1
private def c23 := ticket x23 [c20,c2,c18,c19] f18.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f24 : ((G x24 [x22,x21] ∧ (G x25 [x24,x23] ∧ G x26 [])) ∧ (G x27 [] ∧ (G x28 [] ∧ G x29 [x28,x27]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c24 := ticket x24 [c22,c21] f24.1.1
private def c25 := ticket x25 [c24,c23] f24.1.2.1
private def c26 := ticket x26 [] f24.1.2.2
private def c27 := ticket x27 [] f24.2.1
private def c28 := ticket x28 [] f24.2.2.1
private def c29 := ticket x29 [c28,c27] f24.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f30 : ((G x30 [x25] ∧ (G x31 [x29,x26,x30] ∧ G x32 [])) ∧ (G x33 [] ∧ (G x34 [] ∧ G x35 [x34]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c30 := ticket x30 [c25] f30.1.1
private def c31 := ticket x31 [c29,c26,c30] f30.1.2.1
private def c32 := ticket x32 [] f30.1.2.2
private def c33 := ticket x33 [] f30.2.1
private def c34 := ticket x34 [] f30.2.2.1
private def c35 := ticket x35 [c34] f30.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f36 : ((G x36 [x33] ∧ (G x37 [] ∧ G x38 [x35,x36])) ∧ (G x39 [] ∧ (G x40 [] ∧ G x41 [x39,x40]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c36 := ticket x36 [c33] f36.1.1
private def c37 := ticket x37 [] f36.1.2.1
private def c38 := ticket x38 [c35,c36] f36.1.2.2
private def c39 := ticket x39 [] f36.2.1
private def c40 := ticket x40 [] f36.2.2.1
private def c41 := ticket x41 [c39,c40] f36.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f42 : ((G x42 [x41] ∧ (G x43 [] ∧ G x44 [x43,x42])) ∧ (G x45 [] ∧ (G x46 [x45,x44] ∧ G x47 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c42 := ticket x42 [c41] f42.1.1
private def c43 := ticket x43 [] f42.1.2.1
private def c44 := ticket x44 [c43,c42] f42.1.2.2
private def c45 := ticket x45 [] f42.2.1
private def c46 := ticket x46 [c45,c44] f42.2.2.1
private def c47 := ticket x47 [] f42.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f48 : ((G x48 [] ∧ (G x49 [x47] ∧ G x50 [])) ∧ (G x51 [x48,x49] ∧ (G x52 [] ∧ G x53 [x52]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c48 := ticket x48 [] f48.1.1
private def c49 := ticket x49 [c47] f48.1.2.1
private def c50 := ticket x50 [] f48.1.2.2
private def c51 := ticket x51 [c48,c49] f48.2.1
private def c52 := ticket x52 [] f48.2.2.1
private def c53 := ticket x53 [c52] f48.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f54 : ((G x54 [x53] ∧ (G x55 [x50,x51] ∧ G x56 [x54,x55])) ∧ (G x57 [] ∧ (G x58 [] ∧ G x59 [x38,x32,x37]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c54 := ticket x54 [c53] f54.1.1
private def c55 := ticket x55 [c50,c51] f54.1.2.1
private def c56 := ticket x56 [c54,c55] f54.1.2.2
private def c57 := ticket x57 [] f54.2.1
private def c58 := ticket x58 [] f54.2.2.1
private def c59 := ticket x59 [c38,c32,c37] f54.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f60 : ((G x60 [x57] ∧ (G x61 [] ∧ G x62 [])) ∧ (G x63 [] ∧ (G x64 [x63] ∧ G x65 [x64,x62]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c60 := ticket x60 [c57] f60.1.1
private def c61 := ticket x61 [] f60.1.2.1
private def c62 := ticket x62 [] f60.1.2.2
private def c63 := ticket x63 [] f60.2.1
private def c64 := ticket x64 [c63] f60.2.2.1
private def c65 := ticket x65 [c64,c62] f60.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f66 : ((G x66 [] ∧ (G x67 [] ∧ G x68 [])) ∧ (G x69 [] ∧ (G x70 [] ∧ G x71 [x69,x68,x70]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c66 := ticket x66 [] f66.1.1
private def c67 := ticket x67 [] f66.1.2.1
private def c68 := ticket x68 [] f66.1.2.2
private def c69 := ticket x69 [] f66.2.1
private def c70 := ticket x70 [] f66.2.2.1
private def c71 := ticket x71 [c69,c68,c70] f66.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f72 : ((G x72 [x71,x66,x67] ∧ (G x73 [x72,x65,x61] ∧ G x74 [x73,x60,x56,x46,x58,x59])) ∧ (G x75 [] ∧ (G x76 [x75] ∧ G x77 [x76]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c72 := ticket x72 [c71,c66,c67] f72.1.1
private def c73 := ticket x73 [c72,c65,c61] f72.1.2.1
private def c74 := ticket x74 [c73,c60,c56,c46,c58,c59] f72.1.2.2
private def c75 := ticket x75 [] f72.2.1
private def c76 := ticket x76 [c75] f72.2.2.1
private def c77 := ticket x77 [c76] f72.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f78 : ((G x78 [] ∧ (G x79 [] ∧ G x80 [x79])) ∧ (G x81 [] ∧ (G x82 [x81] ∧ G x83 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c78 := ticket x78 [] f78.1.1
private def c79 := ticket x79 [] f78.1.2.1
private def c80 := ticket x80 [c79] f78.1.2.2
private def c81 := ticket x81 [] f78.2.1
private def c82 := ticket x82 [c81] f78.2.2.1
private def c83 := ticket x83 [] f78.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f84 : ((G x84 [] ∧ (G x85 [] ∧ G x86 [])) ∧ (G x87 [] ∧ (G x88 [x87] ∧ G x89 [x88]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c84 := ticket x84 [] f84.1.1
private def c85 := ticket x85 [] f84.1.2.1
private def c86 := ticket x86 [] f84.1.2.2
private def c87 := ticket x87 [] f84.2.1
private def c88 := ticket x88 [c87] f84.2.2.1
private def c89 := ticket x89 [c88] f84.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f90 : ((G x90 [x89] ∧ (G x91 [] ∧ G x92 [x83,x82])) ∧ (G x93 [x80] ∧ (G x94 [x86,x84,x85] ∧ G x95 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c90 := ticket x90 [c89] f90.1.1
private def c91 := ticket x91 [] f90.1.2.1
private def c92 := ticket x92 [c83,c82] f90.1.2.2
private def c93 := ticket x93 [c80] f90.2.1
private def c94 := ticket x94 [c86,c84,c85] f90.2.2.1
private def c95 := ticket x95 [] f90.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f96 : ((G x96 [] ∧ (G x97 [] ∧ G x98 [x97])) ∧ (G x99 [] ∧ (G x100 [x91,x90,x94,x92,x93,x78] ∧ G x101 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c96 := ticket x96 [] f96.1.1
private def c97 := ticket x97 [] f96.1.2.1
private def c98 := ticket x98 [c97] f96.1.2.2
private def c99 := ticket x99 [] f96.2.1
private def c100 := ticket x100 [c91,c90,c94,c92,c93,c78] f96.2.2.1
private def c101 := ticket x101 [] f96.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f102 : ((G x102 [x101] ∧ (G x103 [x102] ∧ G x104 [])) ∧ (G x105 [] ∧ (G x106 [x104,x103] ∧ G x107 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c102 := ticket x102 [c101] f102.1.1
private def c103 := ticket x103 [c102] f102.1.2.1
private def c104 := ticket x104 [] f102.1.2.2
private def c105 := ticket x105 [] f102.2.1
private def c106 := ticket x106 [c104,c103] f102.2.2.1
private def c107 := ticket x107 [] f102.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f108 : ((G x108 [x107] ∧ (G x109 [] ∧ G x110 [x108])) ∧ (G x111 [x106,x105,x99,x98,x96,x95,x100] ∧ (G x112 [x109,x110] ∧ G x113 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c108 := ticket x108 [c107] f108.1.1
private def c109 := ticket x109 [] f108.1.2.1
private def c110 := ticket x110 [c108] f108.1.2.2
private def c111 := ticket x111 [c106,c105,c99,c98,c96,c95,c100] f108.2.1
private def c112 := ticket x112 [c109,c110] f108.2.2.1
private def c113 := ticket x113 [] f108.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f114 : ((G x114 [x113] ∧ (G x115 [] ∧ G x116 [x115,x114])) ∧ (G x117 [x116,x112,x111] ∧ (G x118 [x117,x77] ∧ G x119 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c114 := ticket x114 [c113] f114.1.1
private def c115 := ticket x115 [] f114.1.2.1
private def c116 := ticket x116 [c115,c114] f114.1.2.2
private def c117 := ticket x117 [c116,c112,c111] f114.2.1
private def c118 := ticket x118 [c117,c77] f114.2.2.1
private def c119 := ticket x119 [] f114.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f120 : ((G x120 [] ∧ (G x121 [] ∧ G x122 [x121])) ∧ (G x123 [x122] ∧ (G x124 [] ∧ G x125 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c120 := ticket x120 [] f120.1.1
private def c121 := ticket x121 [] f120.1.2.1
private def c122 := ticket x122 [c121] f120.1.2.2
private def c123 := ticket x123 [c122] f120.2.1
private def c124 := ticket x124 [] f120.2.2.1
private def c125 := ticket x125 [] f120.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f126 : ((G x126 [x125,x124] ∧ (G x127 [] ∧ G x128 [])) ∧ (G x129 [x128] ∧ (G x130 [x129] ∧ G x131 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c126 := ticket x126 [c125,c124] f126.1.1
private def c127 := ticket x127 [] f126.1.2.1
private def c128 := ticket x128 [] f126.1.2.2
private def c129 := ticket x129 [c128] f126.2.1
private def c130 := ticket x130 [c129] f126.2.2.1
private def c131 := ticket x131 [] f126.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f132 : ((G x132 [x126,x127] ∧ (G x133 [x123,x120] ∧ G x134 [])) ∧ (G x135 [] ∧ (G x136 [x134] ∧ G x137 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c132 := ticket x132 [c126,c127] f132.1.1
private def c133 := ticket x133 [c123,c120] f132.1.2.1
private def c134 := ticket x134 [] f132.1.2.2
private def c135 := ticket x135 [] f132.2.1
private def c136 := ticket x136 [c134] f132.2.2.1
private def c137 := ticket x137 [] f132.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f138 : ((G x138 [] ∧ (G x139 [] ∧ G x140 [])) ∧ (G x141 [x139,x140,x137,x138] ∧ (G x142 [] ∧ G x143 [x142]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c138 := ticket x138 [] f138.1.1
private def c139 := ticket x139 [] f138.1.2.1
private def c140 := ticket x140 [] f138.1.2.2
private def c141 := ticket x141 [c139,c140,c137,c138] f138.2.1
private def c142 := ticket x142 [] f138.2.2.1
private def c143 := ticket x143 [c142] f138.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f144 : ((G x144 [x143,x141] ∧ (G x145 [x131,x130,x132,x133] ∧ G x146 [x144,x136,x135,x145])) ∧ (G x147 [x146] ∧ (G x148 [] ∧ G x149 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c144 := ticket x144 [c143,c141] f144.1.1
private def c145 := ticket x145 [c131,c130,c132,c133] f144.1.2.1
private def c146 := ticket x146 [c144,c136,c135,c145] f144.1.2.2
private def c147 := ticket x147 [c146] f144.2.1
private def c148 := ticket x148 [] f144.2.2.1
private def c149 := ticket x149 [] f144.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem f150 : ((G x150 [] ∧ (G x151 [] ∧ G x152 [])) ∧ (G x153 [] ∧ (G x154 [] ∧ G x155 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c150 := ticket x150 [] f150.1.1
private def c151 := ticket x151 [] f150.1.2.1
private def c152 := ticket x152 [] f150.1.2.2
private def c153 := ticket x153 [] f150.2.1
private def c154 := ticket x154 [] f150.2.2.1
private def c155 := ticket x155 [] f150.2.2.2
theorem dead283 : Closed true (80,⟨[31,47,73,127,283],[2],8841952981413,44,284⟩) := c0.property
theorem dead283_383_563 : Closed true (78,⟨[31,73,127,283,383,563],[],4507284821345399,53,564⟩) := c31.property
theorem dead283_383_743 : Closed true (78,⟨[47,73,127,283,383,743],[],9018443433576043,54,744⟩) := c74.property
theorem dead283_383_761 : Closed true (78,⟨[31,47,73,283,383,761],[],2254682538776533,52,762⟩) := c118.property
theorem dead283_383_1487 : Closed true (78,⟨[47,73,127,283,383,1487],[],18049024745259187,55,1488⟩) := c119.property
theorem dead283_383_1523 : Closed true (78,⟨[31,47,73,283,383,1523],[],4512327866697319,53,1524⟩) := c147.property
theorem dead283_383_1531 : Closed true (78,⟨[31,47,73,127,283,1531],[1],4512343338181101,53,1532⟩) := c148.property
theorem dead283_383_1697 : Closed true (78,⟨[31,47,73,127,383,1697],[],2256315737032729,52,1698⟩) := c149.property
theorem dead283_383_2297 : Closed true (78,⟨[31,47,73,127,283,2297],[],2256662888700629,52,2298⟩) := c150.property
theorem dead283_563 : Closed true (79,⟨[31,73,127,283,563],[1],35305103039259,46,564⟩) := c151.property
theorem dead283_743 : Closed true (79,⟨[47,73,127,283,743],[1],70640549088063,47,744⟩) := c152.property
theorem dead283_751 : Closed true (79,⟨[31,73,127,283,751],[1,1],141283121043429,48,752⟩) := c153.property
theorem dead283_761 : Closed true (79,⟨[31,47,73,283,761],[1],17660698737153,45,762⟩) := c154.property
theorem dead283_991 : Closed true (79,⟨[47,73,127,283,991],[1,1],282657271115493,49,992⟩) := c155.property
end OMA.Eleven283Classification

/-! The classification follows from the 14 excluded prime forests. -/
namespace OMA.Eleven283ClassProof
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenGuidedFullChunks
  ElevenResidual283 Eleven283ClassChoices
private theorem shapes {S : Finset Nat} (total : ∑r∈S,cost r=2) :
    ∃b, ∀ j, 0<j → (parts b).count j = count S j := by
  have small (r : Nat) (h : r∈S) : cost r ≤ 2 := by
    rw [←total]
    exact Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) h
  have eq := (partition_value S (fun q h => (small q h).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5=2 at eq
  have none (j : Nat) (hj : 2<j) : count S j=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨mem,qj⟩ := Finset.mem_filter.mp hq
    exact (Nat.not_le_of_gt hj) (qj ▸ small q mem)
  by_cases zero : count S 1=0
  · refine ⟨false,?_⟩
    have one : count S 2=1 := by omega
    intro j hj
    rcases (show j=1 ∨ j=2 ∨ 2<j by omega) with rfl|rfl|large
    · rw [zero]; decide
    · rw [one]; decide
    · simp [parts,none j large,show 2≠j by omega]
  · refine ⟨true,?_⟩
    have two : count S 1=2 := by omega
    have no2 : count S 2=0 := by omega
    intro j hj
    rcases (show j=1 ∨ j=2 ∨ 2<j by omega) with rfl|rfl|large
    · rw [two]; decide
    · rw [no2]; decide
    · simp [parts,none j large,show 1≠j by omega]

private theorem realizes_after {S : Finset Nat} {p : Nat} (pp : p.Prime) (large : 53≤p)
    (ordinary : ∀r∈S,283≤r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat))
    (bal : ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r))
    (no257 : ∀r∈S,¬257∣r+1) (total : ∑r∈S,cost r=2) (hm : 283∈S) :
    ∃b, Realizes true (8*p) (after (origin b) 283) (S.erase 283) := by
  have pr (r : Nat) (hr : r∈S) : 127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat) :=
    ⟨by have := (ordinary r hr).1; omega,(ordinary r hr).2⟩
  have dvd : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    change (256+1:Nat)∣256^p+1
    simpa only [one_pow] using (pp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 256 1
  have natbal : (2^(8*p)+1)*2^42*(∏r∈S,(r+1)) =
      2^(8*p+1)*2218299157881*(∏r∈S,r) := by
    calc
      _ = (((2^(8*p)+1)/257)*257)*2^42*(∏r∈S,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  obtain ⟨b,counts⟩ := shapes total
  have fixed : Disjoint (excluded true).toFinset S := by
    apply disjoint_left.mpr
    intro q hq hs
    have cover : ∀x∈(excluded true).toFinset,x≤127 ∨ x∈({257,331,661}:Finset Nat) := by decide
    rcases cover q hq with lo|hi
    · exact (Nat.not_le_of_gt (pr q hs).1) lo
    · exact (pr q hs).2.2 hi
  have ds : Disjoint (origin b).openPrimes.toFinset S := by
    have old : ∀q∈(origin b).openPrimes.toFinset,q≤127 := by cases b <;> decide
    exact disjoint_left.mpr fun q hq hs => (Nat.not_le_of_gt (pr q hs).1) (old q hq)
  have real : Realizes true (8*p) (origin b) S := by
    cases b <;> exact ⟨⟨(by decide), fun q hq => ⟨(pr q hq).2.1, by have := (pr q hq).1; omega⟩,
      ds, no257, total, natbal⟩, (by decide), (by decide),
      (by decide), counts, (by decide), fun q hq => (pr q hq).1, fixed, (by decide)⟩
  exact ⟨b,after_realizes real hm (fun r hr=>(ordinary r hr).1) (by decide)⟩
theorem finish
    (dead283 : Closed true (80,⟨[31,47,73,127,283],[2],8841952981413,44,284⟩))
    (dead283_383_563 : Closed true (78,⟨[31,73,127,283,383,563],[],4507284821345399,53,564⟩))
    (dead283_383_743 : Closed true (78,⟨[47,73,127,283,383,743],[],9018443433576043,54,744⟩))
    (dead283_383_761 : Closed true (78,⟨[31,47,73,283,383,761],[],2254682538776533,52,762⟩))
    (dead283_383_1487 : Closed true (78,⟨[47,73,127,283,383,1487],[],18049024745259187,55,1488⟩))
    (dead283_383_1523 : Closed true (78,⟨[31,47,73,283,383,1523],[],4512327866697319,53,1524⟩))
    (dead283_383_1531 : Closed true (78,⟨[31,47,73,127,283,1531],[1],4512343338181101,53,1532⟩))
    (dead283_383_1697 : Closed true (78,⟨[31,47,73,127,383,1697],[],2256315737032729,52,1698⟩))
    (dead283_383_2297 : Closed true (78,⟨[31,47,73,127,283,2297],[],2256662888700629,52,2298⟩))
    (dead283_563 : Closed true (79,⟨[31,73,127,283,563],[1],35305103039259,46,564⟩))
    (dead283_743 : Closed true (79,⟨[47,73,127,283,743],[1],70640549088063,47,744⟩))
    (dead283_751 : Closed true (79,⟨[31,73,127,283,751],[1,1],141283121043429,48,752⟩))
    (dead283_761 : Closed true (79,⟨[31,47,73,283,761],[1],17660698737153,45,762⟩))
    (dead283_991 : Closed true (79,⟨[47,73,127,283,991],[1,1],282657271115493,49,992⟩)) :
    R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2.H1 := by
  intro p S pp large ordinary bal no257 total m
  obtain ⟨b,real⟩ := realizes_after pp large ordinary bal no257 total m
  have ha : 262≤8*p := by omega
  cases b
  · exact (close dead283 (8*p) _ ha real).elim
  obtain ⟨x,xs,hx,least,lim⟩ := pick0 real ha
  have child := after_realizes real hx least lim
  have eq : x=383 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at xs
    rcases xs with rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact (close dead283_563 _ _ ha child).elim
    · exact (close dead283_743 _ _ ha child).elim
    · exact (close dead283_751 _ _ ha child).elim
    · exact (close dead283_761 _ _ ha child).elim
    · exact (close dead283_991 _ _ ha child).elim
  subst x
  obtain ⟨q,choices,mq,low,short⟩ := pick1 child ha
  have third := after_realizes child mq low short
  have alternatives : q=751 ∨ q=991 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choices
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (close dead283_383_563 _ _ ha third).elim
    · exact (close dead283_383_743 _ _ ha third).elim
    · exact Or.inl rfl
    · exact (close dead283_383_761 _ _ ha third).elim
    · exact Or.inr rfl
    · exact (close dead283_383_1487 _ _ ha third).elim
    · exact (close dead283_383_1523 _ _ ha third).elim
    · exact (close dead283_383_1531 _ _ ha third).elim
    · exact (close dead283_383_1697 _ _ ha third).elim
    · exact (close dead283_383_2297 _ _ ha third).elim
  have high : 383≤q := by omega
  refine ⟨q,by simpa only [mem_insert,mem_singleton] using alternatives,?_⟩
  ext r
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨mem,rq⟩
    by_cases e : r=283
    · exact Or.inl e
    by_cases f : r=383
    · exact Or.inr (.inl f)
    have u := low r (mem_erase.mpr ⟨f,mem_erase.mpr ⟨e,mem⟩⟩)
    exact Or.inr (.inr (Nat.le_antisymm rq u))
  · rintro (rfl|rfl|rfl)
    · exact ⟨m,by omega⟩
    · exact ⟨mem_of_mem_erase hx,high⟩
    · exact ⟨mem_of_mem_erase (mem_of_mem_erase mq),le_rfl⟩
end OMA.Eleven283ClassProof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2.H1 :=
  OMA.Eleven283ClassProof.finish
    OMA.Eleven283Classification.dead283
    OMA.Eleven283Classification.dead283_383_563
    OMA.Eleven283Classification.dead283_383_743
    OMA.Eleven283Classification.dead283_383_761
    OMA.Eleven283Classification.dead283_383_1487
    OMA.Eleven283Classification.dead283_383_1523
    OMA.Eleven283Classification.dead283_383_1531
    OMA.Eleven283Classification.dead283_383_1697
    OMA.Eleven283Classification.dead283_383_2297
    OMA.Eleven283Classification.dead283_563
    OMA.Eleven283Classification.dead283_743
    OMA.Eleven283Classification.dead283_751
    OMA.Eleven283Classification.dead283_761
    OMA.Eleven283Classification.dead283_991
