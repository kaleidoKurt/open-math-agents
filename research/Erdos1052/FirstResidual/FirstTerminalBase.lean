import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1

/-! Bound the terminal in the first residual of PR 63908, registered in PR 74139.
Only two distributions of the two remaining factors of three can occur.
Their exhaustive forests contain 1,360 and 139,949 states. Both contradict the
original balance, and hence no configuration satisfies the proposed terminal
hypotheses. The graph construction and the finite lower bound are due to
RGerhardt-Pressmind. The proof here evaluates the unitary-product forests
and uses the certified dyadic rows developed for PR 67114. -/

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

/-! Checked dyadic rows used in the 61, 71 and 127 branch.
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

def rr32 : Cache := (r 1531 2281842850 (r 381 8732713379 (r 111 177033196325 (r 37 182 (r 3 581641668016053 (l 1 147573952727157844930) (l 9 2630288)) (r 61 35186562075179 (l 47 1049646) (l 71 1048887))) (r 191 51 (r 141 17592186773932 (l 127 2147483699) (l 183 137707521057)) (r 281 290 (l 213 4466799608872) (l 283 131126)))) (r 849 138412703 (r 563 89130270 (r 443 69665 (l 383 17592190517543) (l 487 34359740460)) (r 751 35321945784883 (l 573 1053207) (l 761 17661173956651))) (r 1149 2684356763 (r 1097 5313567 (l 887 1100854137122) (l 1123 33562651)) (r 1461 149602300860713 (l 1151 65825) (l 1523 1074790699))))) (r 4331 4120 (r 2627 86167851048 (r 1951 593385103917 (r 1697 4296032291 (l 1689 2097178) (l 1739 4398050722857)) (r 2253 68803633440 (l 2251 2085) (l 2257 2204))) (r 3337 34980 (r 2927 1049 (l 2867 84939034) (l 3061 549755814051)) (r 3407 4362080541 (l 3371 23) (l 3547 2147516447)))) (r 5969 4415226380324 (r 4699 2097835 (r 4583 67376151 (l 4513 31) (l 4603 37)) (r 5843 333083 (l 5217 2151679133) (l 5853 542122010))) (r 6143 299067164082474 (r 6091 34930296873 (l 6007 34360262698) (l 6121 11544905785513)) (r 6753 603996440 (l 6673 32) .nil)))))
def rr33 : Cache := (r 18019 160 (r 11467 24 (r 9011 16781346 (r 7881 671219871 (r 7103 1313 (l 7067 68157486) (l 7747 524444)) (r 8977 38 (l 8191 149533581387951) (l 9007 2148008091))) (r 10011 8396954 (r 9183 20503 (l 9017 4261159) (l 9397 32937)) (r 10471 549755944997 (l 10433 293131583522) (l 10631 65575)))) (r 14207 68786606388 (r 13561 8757714982 (r 12241 8796135500460 (l 11651 22) (l 13301 65567)) (r 14097 17189111837 (l 13627 8913048) (l 14171 4294971425))) (r 16381 562949953552428 (r 15583 137438961704 (l 15493 8219) (l 15607 2087)) (r 17907 524312 (l 17263 8221) (l 18013 546))))) (r 24571 36030996579092658 (r 20019 4596882 (r 18363 270350 (r 18047 70390491710506 (l 18021 8618252831) (l 18273 6358291)) (r 18793 549 (l 18429 100671636) (l 19951 2197))) (r 22889 37 (r 20821 661 (l 20021 25) (l 20831 1048597)) (r 24257 1099511890985 (l 23371 33556517) (l 24481 2654250)))) (r 27253 32 (r 27023 1114130 (r 27011 65561 (l 24573 1077936669) (l 27021 8207)) (r 27077 1048594 (l 27051 17367452) (l 27193 2236436))) (r 28191 35684904 (r 27823 536870946 (l 27787 33) (l 28157 68419613)) (r 28411 8796227242149 (l 28351 8350) .nil)))))
def rr16 : Cache := (r 6791 268435488 rr32 rr33)
def rr34 : Cache := (r 56701 2076 (r 46751 4564451619 (r 36857 17105944 (r 36037 2206 (r 34577 31 (l 31413 282897) (l 35941 547889313)) (r 36671 1048852 (l 36067 9345983610917) (l 36723 67174684))) (r 39973 33562645 (r 39901 33554584 (l 37591 34897141922) (l 39903 4194835)) (r 45811 134357151 (l 40037 16793621) (l 46749 134791321)))) (r 53321 268435501 (r 48767 4294971425 (r 46831 34078743 (l 46821 838860832) (l 48641 22)) (r 49141 562952671340589 (l 48991 134250525) (l 49143 4399657124388))) (r 56261 25 (r 54057 138415129 (l 54031 8921245) (l 54101 22)) (r 56379 33554592 (l 56351 32) (l 56647 557071))))) (r 73443 135199 (r 71501 1052691 (r 61849 31 (r 56821 10771013666 (l 56767 34843) (l 56827 8388643)) (r 68667 8388900 (l 62977 26) (l 70211 65811))) (r 72031 153 (r 71881 2147516448 (l 71581 141328) (l 71957 20500)) (r 72187 32808 (l 72073 2199056818211) (l 72223 536870940)))) (r 91697 289 (r 83287 20 (r 75181 137472518185 (l 73713 270938136) (l 79801 10257)) (r 83471 22 (l 83469 8207) (l 91621 533))) (r 93503 5368709148 (r 93487 28 (l 92903 269811735) (l 93497 268439836)) (r 95377 161 (l 93693 1319701) .nil)))))
def rr35 : Cache := (r 146683 35660319 (r 113647 29 (r 108133 21 (r 106783 2097690 (r 103517 21 (l 98047 33) (l 103731 27306775)) (r 108061 134217752 (l 107823 526) (l 108111 41491))) (r 112649 25 (r 108203 266261 (l 108201 405274777) (l 108701 4294967578)) (r 112773 1380196380 (l 112757 275213467681) (l 113257 34839)))) (r 139319 263188 (r 136847 277 (r 125369 1077937177 (l 123469 8921243) (l 131071 570460202)) (r 137821 2147484324 (l 137311 32791) (l 138521 68736319521))) (r 144167 4199453 (r 144061 33 (l 143867 278556) (l 144103 139296)) (r 144383 268517660 (l 144271 33554464) .nil)))) (r 195967 41 (r 185547 20 (r 159329 21 (r 147423 534 (l 146891 68720529694) (l 150343 551)) (r 168127 524448 (l 159963 270799641) (l 183487 142639254))) (r 190753 536870941 (r 186721 134219799 (l 186521 21) (l 187003 536879132)) (r 194911 2147491876 (l 194437 32793) (l 195071 268439579)))) (r 218047 29 (r 216219 34218142 (r 212533 8211 (l 196583 1074005021) (l 215643 24849)) (r 216561 2097173 (l 216401 21) (l 217331 23))) (r 225367 134742044 (r 220853 69911 (l 218111 16781338) (l 222259 139586437792)) (r 225543 19 (l 225527 65563) .nil)))))
def rr17 : Cache := (r 97927 549890064420 rr34 rr35)
def rr8 : Cache := (r 31231 36 rr16 rr17)
def rr36 : Cache := (r 333629 17179869214 (r 287687 18 (r 262111 137573171365 (r 247777 2147485733 (r 246901 21 (l 227291 32) (l 246937 34965)) (r 251267 268435480 (l 249727 557095) (l 251837 81937))) (r 277183 28 (r 274667 1048849 (l 274621 33301) (l 275641 134217882)) (r 285877 23 (l 280843 20) (l 287633 16659)))) (r 293781 285 (r 288767 268697625 (r 288721 2071 (l 288383 273) (l 288751 29)) (r 291463 20 (l 290893 33554456) (l 293311 32785))) (r 320349 1044 (r 303067 32799 (l 294141 657428) (l 319177 32788)) (r 332149 34361868833 (l 325733 268436502) (l 333259 529))))) (r 391711 8598454435 (r 370407 32787 (r 365737 19 (r 336253 28 (l 333841 8390680) (l 364109 278545)) (r 366787 2071 (l 366427 2070) (l 366973 8213))) (r 374723 17043477 (r 373951 24 (l 372641 65572) (l 373987 34848)) (r 388111 34362000031 (l 384977 1078214687) (l 388747 24)))) (r 432437 65811 (r 423799 136317466 (r 393213 68769873951 (l 393143 17179869212) (l 415563 17423)) (r 431009 1073742883 (l 426497 32) (l 432183 537920032))) (r 434591 22 (r 432813 71323924 (l 432461 4563403034) (l 434431 26)) (r 441659 16406 (l 436153 131104) .nil)))))
def rr37 : Cache := (r 638431 144 (r 571511 16842770 (r 499651 8912917 (r 452917 158 (r 451029 1077970968 (l 445183 26) (l 451103 327700)) (r 453631 2149580828 (l 452953 23) (l 499423 8230))) (r 524221 8623489064 (r 501757 8421400 (l 499711 695784710177) (l 504313 131094)) (r 551281 32792 (l 524287 34359740591) (l 552133 139295)))) (r 581561 36 (r 576703 536870942 (r 576571 524313 (l 575327 67125274) (l 576671 4294967324)) (r 577531 34359738526 (l 577459 537395228) (l 579583 8590066214))) (r 606097 2148007969 (r 587563 17 (l 584581 34493956126) (l 589711 32916)) (r 637367 16777239 (l 637033 536870941) .nil)))) (r 769907 72630560 (r 732401 17826072 (r 666777 315416 (r 639781 33587354 (l 639497 4195349) (l 662559 40977)) (r 667729 10518686 (l 667187 67114007) (l 667739 22))) (r 747871 2097170 (r 742061 4370 (l 733529 67108887) (l 746701 15)) (r 749183 1064982 (l 749181 32920) (l 762889 537405470)))) (r 786271 2156003364 (r 780161 4381 (r 776221 40984 (l 770047 142606371) (l 777367 32919)) (r 783421 2181038626 (l 780287 16793629) (l 783487 32))) (r 847471 34078872 (r 786431 33 (l 786333 270540833) (l 846893 67108891)) (r 862457 4194326 (l 854263 536870940) .nil)))))
def rr18 : Cache := (r 444517 28 rr36 rr37)
def rr38 : Cache := (r 1154837 17039385 (r 1040257 8388638 (r 908287 557088 (r 902081 276 (r 883411 133139 (l 883271 18) (l 897509 278563)) (r 905833 539 (l 905797 2084) (l 906943 18))) (r 909247 34359771166 (r 909151 2181038109 (l 909127 134217759) (l 909201 67602)) (r 1000887 1047 (l 999241 34845) (l 1008759 172049)))) (r 1123327 16 (r 1098793 15 (r 1048573 537002023 (l 1048447 8913064) (l 1098437 23)) (r 1106393 1048856 (l 1102567 17) (l 1108097 29))) (r 1149781 2099225 (r 1143889 8519825 (l 1140079 27) (l 1146373 131602)) (r 1153183 536870946 (l 1150607 262160) (l 1153343 4121))))) (r 1276861 19 (r 1173463 20 (r 1155547 34360264735 (r 1155061 8220 (l 1154931 17) (l 1155071 276)) (r 1163263 8230 (l 1163051 33) (l 1173313 8221))) (r 1179383 268439577 (r 1175133 34684947 (l 1175123 1048852) (l 1178623 570425370)) (r 1202743 8589935138 (l 1179421 2197) (l 1271397 3088)))) (r 1334303 1090539550 (r 1279561 2097302 (r 1279349 67108884 (l 1278923 26) (l 1279491 23)) (r 1329817 16 (l 1281337 17) (l 1333551 531))) (r 1356673 20 (r 1335317 25 (l 1334479 8590494237) (l 1335457 134217755)) (r 1465201 173979730592 (l 1358751 18) .nil)))))
def rr39 : Cache := (r 1738749 2115094 (r 1693739 4195349 (r 1568767 8390689 (r 1554607 157 (r 1498269 6291607 (l 1484711 17830162) (l 1498361 18)) (r 1564481 268435483 (l 1554733 8218) (l 1566847 38))) (r 1572861 2181202075 (r 1572607 524324 (l 1572511 8796093032486) (l 1572663 335544344)) (r 1659341 4127 (l 1625119 2097170) (l 1689227 4194328)))) (r 1729747 21 (r 1722247 32796 (r 1699981 2283800731 (l 1695149 21) (l 1708543 30)) (r 1725981 4753 (l 1723753 22) (l 1729713 143633))) (r 1735807 158 (r 1731251 273 (l 1729787 69653) (l 1732377 4116)) (r 1738469 1048 (l 1738151 268435487) .nil)))) (r 1982089 25 (r 1814431 8519702 (r 1778071 34359748639 (r 1744683 33619988 (l 1744541 65568) (l 1766777 268436502)) (r 1804379 18 (l 1804289 30) (l 1812667 18))) (r 1818291 10682391 (r 1816543 22 (l 1816063 27) (l 1818217 31)) (r 1975433 268451868 (l 1972877 16408) (l 1979041 536870940)))) (r 2197297 17 (r 2012921 65560 (r 1994623 139303 (l 1983103 19) (l 2010149 17)) (r 2096893 33 (l 2080387 526366) (l 2197203 17))) (r 2288667 32790 (r 2217401 4121 (l 2209663 21) (l 2288413 20)) (r 2291969 16402 (l 2290591 8207) .nil)))))
def rr19 : Cache := (r 1467857 17825810 rr38 rr39)
def rr9 : Cache := (r 869111 4130 rr18 rr19)
def rr4 : Cache := (r 226477 2290647199 rr8 rr9)
def rr40 : Cache := (r 2996537 1065238 (r 2657191 524310 (r 2350461 578955287 (r 2309721 6442459294 (r 2306671 22 (l 2298811 534) (l 2309627 16403)) (r 2318053 22 (l 2310141 268437656) (l 2350263 5142))) (r 2550113 1327125 (r 2358841 2097683 (l 2358813 2102289) (l 2405791 551903854756)) (r 2562789 4456467 (l 2559121 526352) (l 2607333 65552)))) (r 2717391 2687250 (r 2666071 134250517 (r 2659597 524312 (l 2659351 8589934619) (l 2665147 557204)) (r 2670587 65554 (l 2668961 268435483) (l 2690047 155))) (r 2968117 148 (r 2929603 2097179 (l 2906903 4456469) (l 2930401 8589934628)) (r 2980937 4260880 (l 2980927 32782) (l 2991641 16))))) (r 3319321 671744029 (r 3121087 21 (r 3109213 18 (r 3104887 153 (l 3079627 21) (l 3109087 27)) (r 3120643 21 (l 3120517 159) (l 3120771 1704468))) (r 3145341 151003289 (r 3135487 2071 (l 3128771 18) (l 3145327 32792)) (r 3145721 4122 (l 3145719 655514) (l 3319179 4489235)))) (r 3459389 4457494 (r 3390391 2099220 (r 3378407 15 (l 3324291 16777239) (l 3387431 29)) (r 3399961 131222 (l 3392789 4194328) (l 3459161 15))) (r 3489011 65831 (r 3471613 25 (l 3462457 17) (l 3478361 268435478)) (r 3489789 37782042 (l 3489153 16794901) .nil)))))
def rr41 : Cache := (r 4576339 8399507 (r 3995647 35 (r 3624223 8217 (r 3608197 524316 (r 3533521 10485787 (l 3533507 1310742) (l 3600577 151)) (r 3608323 19 (l 3608229 36175894) (l 3623299 42467351))) (r 3636991 33554465 (r 3628927 8388757 (l 3627739 32913) (l 3633151 25)) (r 3966337 32792 (l 3950971 16) (l 3989017 8388630)))) (r 4394359 2097172 (r 4034291 65552 (r 4003437 273 (l 4002909 139290) (l 4020581 1052686)) (r 4194271 2097701 (l 4034717 17180918813) (l 4391279 278544))) (r 4425571 18 (r 4409989 10905321630 (l 4394641 657) (l 4416781 32785)) (r 4574341 20 (l 4571327 18337563935) .nil)))) (r 4811263 27 (r 4635823 8589934622 (r 4602569 4195354 (r 4596871 526485 (l 4576699 2071) (l 4600447 2076)) (r 4620281 29 (l 4613393 67109916) (l 4620283 16))) (r 4700351 270 (r 4663821 1245198 (l 4636663 8220) (l 4693061 16777244)) (r 4700541 16974356 (l 4700491 8527891) (l 4717533 12304)))) (r 5314193 1114394 (r 5117183 1064974 (r 4811647 34 (l 4811581 2684356765) (l 4849627 549764202529)) (r 5125629 6291992 (l 5125277 16777240) (l 5214453 530))) (r 5338027 16 (r 5334213 1044 (l 5318419 2064) (l 5337851 4294967327)) (r 5937123 18 (l 5380093 33554460) .nil)))))
def rr20 : Cache := (r 3528949 26 rr40 rr41)
def rr42 : Cache := (r 7209409 20 (r 6290679 163987 (r 6160337 16411 (r 5983807 549755813921 (r 5968289 17423 (l 5961367 146) (l 5983231 23)) (r 6151441 543 (l 5983869 4849680) (l 6152191 9135327775))) (r 6241033 34 (r 6233351 16842770 (l 6209773 2097173) (l 6240907 8388634)) (r 6267367 2083 (l 6241161 16810644) (l 6290047 172)))) (r 6952817 67108892 (r 6771767 21037082 (r 6291437 16846872 (l 6290681 23) (l 6638713 529)) (r 6799921 2181071002 (l 6780737 269554966) (l 6914057 15))) (r 7057861 33554453 (r 6961337 4117 (l 6953593 16) (l 7057147 16)) (r 7179881 19 (l 7066121 16) (l 7201027 21))))) (r 8786741 4110 (r 7257853 22 (r 7217373 65554 (r 7216267 524313 (l 7211707 2066) (l 7217029 22)) (r 7250779 133653 (l 7246663 18) (l 7255477 526356))) (r 7995331 536872983 (r 7928863 33554457 (l 7273087 28) (l 7977547 29)) (r 8040313 18 (l 7995391 167905430) (l 8070141 15)))) (r 9147937 2061 (r 8789141 23 (r 8788809 4194450 (l 8787721 32785) (l 8788889 16401)) (r 8819977 16 (l 8789281 2065) (l 8838373 537010202))) (r 9167749 655511 (r 9152191 2148018714 (l 9148661 16777496) (l 9153271 2073)) (r 9170983 131090 (l 9170923 17) .nil)))))
def rr43 : Cache := (r 11874119 4194322 (r 10231313 65549 (r 9306041 284 (r 9228287 20971541 (r 9225343 8220 (l 9224191 32784) (l 9226687 2071)) (r 9239071 32791 (l 9233407 34359738397) (l 9239899 2097690))) (r 9623161 533029 (r 9401023 2105368 (l 9327261 8464) (l 9621943 32)) (r 9698107 2201 (l 9623167 524322) (l 10193879 19)))) (r 10682911 18 (r 10414493 25 (r 10251193 33554453 (l 10235857 148) (l 10251217 32789)) (r 10674991 32788 (l 10674353 284) (l 10675831 2281704091))) (r 11721607 24 (r 11719657 8388631 (l 11702833 15) (l 11720857 2067)) (r 11737183 131095 (l 11737169 1043) .nil)))) (r 12484543 15 (r 11984993 65566 (r 11942071 139280 (r 11889571 34078746 (l 11874881 4111) (l 11922247 23)) (r 11967583 2097178 (l 11966077 8388627) (l 11967743 1052688))) (r 12319217 16409 (r 11986941 536871192 (l 11986147 32795) (l 12302131 32)) (r 12451969 8913429 (l 12436729 538968087) (l 12474367 2155872284)))) (r 13561441 524434 (r 12581357 67108884 (r 12535807 32796 (l 12534271 2156396578) (l 12580093 33)) (r 13543463 344079 (l 12582813 16801816) (l 13549801 131091))) (r 13838681 17 (r 13620223 131092 (l 13599841 2097173) (l 13787717 4194332)) (r 13909989 263323 (l 13906903 33554463) .nil)))))
def rr21 : Cache := (r 9192991 10526745 rr42 rr43)
def rr10 : Cache := (r 5946267 4528146 rr20 rr21)
def rr44 : Cache := (r 18452821 23 (r 15988771 14 (r 14433789 2069 (r 14113543 2105367 (r 13956043 9128902686 (l 13913657 16778259) (l 13959103 18)) (r 14244149 17424 (l 14134591 8215) (l 14359571 16846870))) (r 14548881 1051151 (r 14434943 267282 (l 14434941 144) (l 14493307 20)) (r 15780389 22 (l 15680563 13) (l 15980641 2150137884)))) (r 17730617 1073742873 (r 16646017 32923 (r 16080343 2097690 (l 15990781 22) (l 16137661 2073)) (r 17514127 8388633 (l 16777183 42) (l 17592167 17427))) (r 18387427 32786 (r 18335497 22 (l 18285307 34838) (l 18385231 134250520)) (r 18437941 2097169 (l 18410417 16403) (l 18445183 8215))))) (r 21352129 8388754 (r 18870727 20 (r 18480127 21 (r 18466303 538 (l 18456573 33554452) (l 18478651 33304)) (r 18775423 15 (l 18609881 4121) (l 18802101 1183887))) (r 21256771 164369 (r 19396213 26 (l 19396177 2073) (l 19398619 524319)) (r 21287099 16402 (l 21276223 139790) (l 21351661 2129944)))) (r 23932927 20 (r 23454481 19 (r 21444607 32793 (l 21444571 2155880475) (l 21517757 4260880)) (r 23882191 133148 (l 23766791 269) (l 23931667 16))) (r 24641489 23 (r 24412447 32792 (l 23936383 8212) (l 24638387 22)) (r 24948607 2074 (l 24948263 275) .nil)))))
def rr45 : Cache := (r 28985503 24 (r 27719697 67731 (r 27099823 2097171 (r 25100287 148 (r 25072651 659 (l 25034561 16777242) (l 25083391 2070)) (r 27086317 151 (l 25161727 25) (l 27098837 14))) (r 27601037 14 (r 27333367 20 (l 27240401 16777238) (l 27555761 17)) (r 27676029 166030 (l 27671827 25) (l 27701897 4276243)))) (r 28230841 2097170 (r 27815503 2097682 (r 27803647 18 (l 27798557 327954) (l 27811481 22)) (r 27918311 22 (l 27918123 535) (l 28226893 18))) (r 28865829 8396828 (r 28486559 15 (l 28268431 32787) (l 28491739 2149720218)) (r 28869501 1049106 (l 28865957 276) .nil)))) (r 33548287 35 (r 31959331 170526876 (r 29092027 34359771165 (r 28989019 537002007 (l 28986577 2065) (l 29064703 21)) (r 29097947 4113 (l 29092351 2071) (l 31715329 20))) (r 31981567 25 (r 31977481 133139 (l 31975711 33562644) (l 31981507 2067)) (r 33288097 24 (l 32157107 21) (l 33292033 536870939)))) (r 36613147 17 (r 35459033 1048597 (r 35158971 139406 (l 33554167 2080) (l 35354563 17)) (r 36482387 4111 (l 35479481 4118) (l 36588637 18))) (r 36820787 4116 (r 36768847 32788 (l 36665143 131090) (l 36803071 21)) (r 36896767 21 (l 36823889 16398) .nil)))))
def rr22 : Cache := (r 24952831 19 rr44 rr45)
def rr46 : Cache := (r 42734609 1045 (r 38792539 2130077 (r 37219691 4120 (r 36962047 21 (r 36954737 1048603 (l 36904891 8356) (l 36959743 25)) (r 36977503 24 (l 36962257 15) (l 37093093 27))) (r 37604207 1052687 (r 37224377 4299161631 (l 37224163 2097688) (l 37602813 33554967)) (r 37741471 532500 (l 37604351 65552) (l 38489509 2097176)))) (r 42547069 163855 (r 40943641 534 (r 40769263 2097167 (l 38797201 8732) (l 40793537 65554)) (r 40999589 13 (l 40945913 22) (l 42340629 32786))) (r 42699967 19 (r 42673691 15 (l 42672571 8388626) (l 42697411 8388629)) (r 42704131 18 (l 42703327 19) (l 42704257 524436))))) (r 49282931 16777241 (r 47762431 8598323230 (r 47564813 1045 (r 43040731 549755846817 (l 43032887 4194327) (l 47325407 5243164)) (r 47697857 19 (l 47690449 27) (l 47699563 13))) (r 49209343 30 (r 48892079 16403 (l 47938021 154) (l 49203337 19)) (r 49217527 155 (l 49211527 32) (l 49277009 26)))) (r 50200543 27 (r 50063201 16777239 (r 49930303 29 (l 49747297 524305) (l 49938431 15)) (r 50138623 30 (l 50137111 2284454425) (l 50142241 2097170))) (r 50331549 3225419933 (r 50317313 23 (l 50200573 18) (l 50320351 8590100512)) (r 52003321 144 (l 52000471 530) .nil)))))
def rr47 : Cache := (r 63426721 18 (r 55825241 1048603 (r 55193057 17421 (r 54399391 2228243 (r 54172633 529 (l 54165119 17429) (l 54212437 524307)) (r 54673361 1048602 (l 54673337 5242904) (l 55159813 14))) (r 55429861 131091 (r 55391431 32791 (l 55350223 131090) (l 55398909 8421905)) (r 55623103 20 (l 55622891 24) (l 55627577 1310994)))) (r 57611137 142 (r 56538241 34830 (r 56447779 147 (l 55836601 16) (l 56460931 28)) (r 56983477 19 (l 56898271 32790) (l 57520459 136478743))) (r 58186459 134250645 (r 58006231 18 (l 57973339 23) (l 58182907 134217879)) (r 63216091 131090 (l 58195857 2189) .nil)))) (r 73066529 16 (r 64548017 65557 (r 63926143 8225 (r 63831577 2069 (l 63463297 134217754) (l 63918661 557077)) (r 63963007 2196 (l 63962953 529) (l 64311587 23))) (r 67108351 2097702 (r 66576067 2071 (l 66572383 23) (l 66584449 536870944)) (r 70366717 2065 (l 70300981 40975) (l 70672741 8334)))) (r 73607041 8388633 (r 73337293 15 (r 73217041 18 (l 73141231 30) (l 73224517 524303)) (r 73531687 19 (l 73340041 144) (l 73543177 21))) (r 73801051 524308 (r 73641809 20 (l 73641103 20) (l 73785343 2105871)) (r 73813951 8390678 (l 73809781 524313) .nil)))))
def rr23 : Cache := (r 53191851 66063 rr46 rr47)
def rr11 : Cache := (r 36901001 1048855 rr22 rr23)
def rr5 : Cache := (r 13909991 4113 rr10 rr11)
def rr2 : Cache := (r 2292049 2097683 rr4 rr5)
def rr48 : Cache := (r 97649791 536870935 (r 83305223 23 (r 75196463 17197695005 (r 73919191 8725 (r 73908017 16 (l 73858247 18) (l 73912529 17)) (r 74439737 65817 (l 74177413 24) (l 74448683 17436))) (r 76985287 27 (r 76970827 15 (l 75211831 146) (l 76974319 531)) (r 77585077 22 (l 77585041 32789) (l 81582929 17)))) (r 93747281 20 (r 85406647 22 (r 85394753 14 (l 84680679 557073) (l 85395391 32790)) (r 86081461 671252508 (l 85408513 8217) (l 93014927 16398))) (r 95598091 15 (r 95383543 131086 (l 93751249 536872984) (l 95530447 141)) (r 95874091 33557141 (l 95873801 27) (l 95876041 32791))))) (r 100126211 65807 (r 99356287 22 (r 98434321 8217 (r 97795969 2105494 (l 97778189 14) (l 98400667 23)) (r 98553971 269484055 (l 98435053 32) (l 98554111 34965))) (r 99615751 527 (r 99494467 18 (l 99356671 8210) (l 99502849 2623511)) (r 99856417 28 (l 99776671 2063) (l 99876737 17)))) (r 100646911 8217 (r 100278271 2181070882 (r 100266031 31 (l 100138817 4456469) (l 100268101 8213)) (r 100628483 4379901980 (l 100335583 131092) (l 100644861 4111))) (r 104006641 2097690 (r 100662501 654 (l 100650623 16782359) (l 100663097 278550)) (r 108347521 20 (l 104029271 1048592) .nil)))))
def rr49 : Cache := (r 141336709 18 (r 115785727 19 (r 113072177 17 (r 111648281 4312793118 (r 110857771 2097167 (l 110377097 20) (l 111246137 268505111)) (r 111673131 131086 (l 111655097 335609878) (l 111673343 268))) (r 115066051 16 (r 114880819 17 (l 113967103 35651603) (l 115036219 2261014)) (r 115462177 17 (l 115459129 20) (l 115474369 131601)))) (r 127860223 33562654 (r 116391603 4259856 (r 116372917 134217749 (l 116365813 23) (l 116377617 33804)) (r 127648057 22 (l 127640353 33554451) (l 127836937 24))) (r 133168771 131098 (r 129122193 268 (l 127926013 8211) (l 133152769 133142)) (r 140728319 14 (l 140511911 271) .nil)))) (r 147652581 144 (r 146692747 32784 (r 146378161 8725 (r 141845503 21 (l 141618233 14) (l 141913663 15)) (r 146678131 2066 (l 146658979 524303) (l 146680081 528))) (r 147597997 2065 (r 147078977 278 (l 147057367 524313) (l 147214303 20)) (r 147628029 8594423835 (l 147609191 65556) (l 147628573 26)))) (r 148373221 35 (r 147829207 2067 (r 147730423 27 (l 147707477 1048600) (l 147734401 134744095)) (r 147847807 16 (l 147838939 23) (l 148354543 23))) (r 150184063 8208 (r 148897663 137438953503 (l 148879403 268517399) (l 150177761 26)) (r 150411263 5137 (l 150386783 19) .nil)))))
def rr24 : Cache := (r 108491401 14 rr48 rr49)
def rr50 : Cache := (r 198989569 40981 (r 187795409 21 (r 170664877 526353 (r 153976831 33554457 (r 153933463 2228246 (l 153932257 20) (l 153970591 538)) (r 155188027 28 (l 155170303 8210) (l 163165811 15))) (r 171556531 35659796 (r 170695541 19 (l 170694813 73745) (l 170811161 1048595)) (r 187544977 18 (l 186080527 17) (l 187604617 8388627)))) (r 191748181 32788 (r 191045287 32784 (r 190751503 21 (l 190228021 136316949) (l 190763257 8388626)) (r 191164951 23 (l 191055577 32788) (l 191481343 20))) (r 196870111 2129947 (r 195591937 148 (l 191778429 67248148) (l 196845361 32789)) (r 197108221 134217753 (l 197096191 2129937) (l 197130737 20))))) (r 216654469 2071 (r 200548351 8623489054 (r 200253377 268435480 (r 199721089 2070 (l 199708897 524307) (l 199753347 267)) (r 200519821 2228251 (l 200277443 1046) (l 200523871 2105362))) (r 201325001 273 (r 201261061 41943068 (l 200555743 543) (l 201281407 34359740445)) (r 201326143 16 (l 201325053 262416) (l 208058471 22)))) (r 221556707 4194585 (r 220497133 33554453 (r 217923161 65553 (l 216984961 33298) (l 217923301 524312)) (r 221387681 4113 (l 220745177 21) (l 221400859 155))) (r 223319211 16777491 (r 222183233 4194332 (l 221601791 23) (l 222514693 20)) (r 225809137 524306 (l 223346049 16525) .nil)))))
def rr51 : Cache := (r 266305411 41943190 (r 232731739 150 (r 230774623 13 (r 227898193 17 (r 227603317 18 (l 227593087 8388628) (l 227631067 148)) (r 227932469 4195348 (l 227906383 131088) (l 230045113 21))) (r 231892579 22 (r 230918221 18 (l 230913559 21) (l 230922957 561167)) (r 232175263 131093 (l 232024927 2063) (l 232724867 17)))) (r 255719521 524312 (r 255295627 147 (r 253317121 655383 (l 232783871 4112) (l 255265123 8218)) (r 255327769 536872985 (l 255311743 8213) (l 255658267 18))) (r 255852511 149 (r 255813121 2071 (l 255721471 154) (l 255850531 8208)) (r 258244383 1040 (l 257316901 14) .nil)))) (r 295256063 16 (r 293367931 524304 (r 282256921 14 (r 281472721 2194 (l 281253747 524301) (l 281474671 2281701402)) (r 283690937 4210710 (l 283689871 8857) (l 293302351 40976))) (r 295174141 2105872 (r 294428671 2075 (l 294174961 18) (l 295122943 18)) (r 295202001 557327 (l 295189987 2067) (l 295253983 16)))) (r 300773611 27 (r 296746159 2097176 (r 295460863 29 (l 295424797 524306) (l 296710501 148)) (r 297793241 280 (l 297758947 2077) (l 297793303 531))) (r 307945471 8396830 (r 307848133 17 (l 300834813 66062) (l 307907881 10258)) (r 310377607 23 (l 310339423 33554454) .nil)))))
def rr25 : Cache := (r 226153471 2097299 rr50 rr51)
def rr12 : Cache := (r 150415869 33812 rr24 rr25)
def rr52 : Cache := (r 398982407 1311000 (r 372160927 2064 (r 341599673 66579 (r 340376269 15 (r 327550903 17 (l 327019801 17) (l 338500457 65811)) (r 341359789 22 (l 341323747 32782) (l 341581567 146))) (r 341635969 2129935 (r 341626591 14 (l 341622251 16777238) (l 341626937 1048591)) (r 344284111 531 (l 341636059 524305) (l 344323517 16657)))) (r 383580669 139283 (r 381584383 2105362 (r 375066673 2105873 (l 375012889 8388632) (l 375067423 8209)) (r 382967807 1052944 (l 382074967 19) (l 383510811 2101775))) (r 397425151 133650 (r 393689971 32786 (l 391183873 19) (l 393739537 2147483674)) (r 398011903 17 (l 397425661 524307) (l 398932181 18))))) (r 444983057 65820 (r 402650111 65550 (r 401208331 8521746 (r 400506563 267286 (l 399506313 67086) (l 401023261 17)) (r 402513931 2147483680 (l 402497551 133142) (l 402603647 262160))) (r 436752311 17 (r 416026081 528 (l 402651967 134250525) (l 433699459 2129935)) (r 441172101 141 (l 436805561 23) (l 443191269 4358800)))) (r 461551579 2071 (r 452288567 1114386 (r 446593337 67125268 (l 445047781 524312) (l 446692989 18448)) (r 455262133 25 (l 455178847 8388625) (l 460071433 17))) (r 461897857 14 (r 461800389 14 (l 461777977 15) (l 461836883 4110)) (r 463824859 2193 (l 463768027 21) .nil)))))
def rr53 : Cache := (r 590610333 271 (r 532672417 19 (r 510593689 10 (r 465567743 20499 (r 465463477 17 (l 465463441 667) (l 465534463 23)) (r 507447169 532 (l 505056511 8208) (l 510591253 2097171))) (r 511595011 14 (r 511378561 532623 (l 510655051 2131984) (l 511442941 36)) (r 516389177 290455830 (l 511705021 32916) (l 532610821 8914965)))) (r 586682737 32784 (r 564478309 8388625 (r 562897669 134250518 (l 536866807 8388638) (l 562949273 17825810)) (r 567379741 2129944 (l 566509081 526350) (l 585900911 1048592))) (r 588856201 8213 (r 588315907 17 (l 588247489 131094) (l 588349171 2066)) (r 590512127 263189 (l 590489521 8720) .nil)))) (r 652702361 65548 (r 601534981 16 (r 591283717 146 (r 590938111 10394 (l 590813527 144) (l 591264371 269)) (r 593420719 131603 (l 591353527 32785) (l 593492863 23))) (r 615807571 145 (r 615778171 16 (l 601645053 16) (l 615794551 526353)) (r 620677663 534 (l 615902629 531) (l 620755771 8398874)))) (r 683271811 8208 (r 683244431 26 (r 680253547 2067 (l 656032829 11) (l 683163133 33554454)) (r 683253211 163857 (l 683244857 275) (l 683253247 23))) (r 766992727 8390677 (r 764228161 2061 (l 759943489 26) (l 764230111 8388625)) (r 781233007 145 (l 767113471 131598) .nil)))))
def rr26 : Cache := (r 465400591 12 rr52 rr53)
def rr54 : Cache := (r 893241343 33554459 (r 802285591 34111512 (r 798355423 532 (r 787478323 535 (r 787343497 8421401 (l 782362799 16400) (l 787383697 524435)) (r 795955609 13 (l 788527601 278) (l 798353461 2129938))) (r 801105761 65557 (r 798835969 2063 (l 798489101 1052695) (l 799014911 65547)) (r 802193407 26 (l 802120057 18) (l 802224127 24)))) (r 832234097 12 (r 805203967 16 (r 804978721 14 (l 802668511 2064) (l 805169153 277)) (r 805304831 16781333 (l 805300211 26) (l 832053127 32786))) (r 883641067 13 (r 873451301 19 (l 850934503 17) (l 873610513 8729)) (r 889933241 1048595 (l 886226827 17) (l 893186603 15))))) (r 1022757121 131091 (r 930955231 2147484189 (r 923794951 27 (r 923098459 524303 (l 920290621 524306) (l 923682049 40978)) (r 927570463 18 (l 926278757 65813) (l 930784801 146))) (r 1002061553 13 (r 931132821 2064 (l 930983899 530) (l 931135487 262158)) (r 1022698591 139281 (l 1021186891 526) (l 1022755171 8388630)))) (r 1171025287 134219803 (r 1073602561 147 (r 1023410041 43026 (l 1022883937 134217751) (l 1029268453 33554457)) (r 1131311743 8208 (l 1073733343 2097183) (l 1134625511 20))) (r 1176702847 18 (r 1176624367 524307 (l 1171620217 2059) (l 1176702097 8421400)) (r 1180843903 131091 (l 1177714687 18) .nil)))))
def rr55 : Cache := (r 1528454371 15 (r 1231674187 15 (r 1191032383 18 (r 1182495247 147 (r 1181867207 4112 (l 1181027857 32791) (l 1181876221 131101)) (r 1186978693 24 (l 1182728191 19) (l 1186985983 8215))) (r 1203020821 2097176 (r 1191178927 23 (l 1191172963 19) (l 1191179993 65558)) (r 1231539961 15 (l 1203069783 2113551) (l 1231615141 8207)))) (r 1367325269 1045 (r 1231805221 148 (r 1231764727 23 (l 1231764607 31) (l 1231764991 8590458911)) (r 1241504179 19 (l 1241286619 157) (l 1365480967 8421393))) (r 1500110089 134226453 (r 1377296383 26 (l 1377294031 524305) (l 1377301949 1041)) (r 1528346689 15 (l 1502361697 16) .nil)))) (r 1604440111 144 (r 1576769489 13 (r 1574500777 17 (r 1534072961 1048590 (l 1534014721 655380) (l 1562370637 557075)) (r 1574767393 131608 (l 1574766643 528) (l 1574961151 8221))) (r 1591852417 19 (r 1577045849 13 (l 1576865791 2067) (l 1577046271 10388)) (r 1604142187 32785 (l 1597671811 131087) (l 1604381431 8204)))) (r 1610600421 8209 (r 1610147873 17 (r 1604452351 8388634 (l 1604445943 33554455) (l 1604842507 15)) (r 1610283007 21 (l 1610251231 2071) (l 1610407423 8206))) (r 1779932227 17 (r 1767209947 2073 (l 1695635561 16) (l 1773706777 15)) (r 1786482617 19 (l 1786409983 18) .nil)))))
def rr27 : Cache := (r 1180955761 2147483675 rr54 rr55)
def rr13 : Cache := (r 781328257 20 rr26 rr27)
def rr6 : Cache := (r 326331713 278 rr12 rr13)
def rr56 : Cache := (r 2362046431 139 (r 2045763583 538968089 (r 1855129051 32780 (r 1821048499 8389141 (r 1820745691 16 (l 1806749041 133136) (l 1820826499 14)) (r 1838023751 18 (l 1823249333 21) (l 1847421211 2097175))) (r 2042610463 131086 (r 2042479393 536870935 (l 1861852987 19) (l 2042609977 139)) (r 2045520097 524308 (l 2045513857 15) (l 2045625097 21)))) (r 2147205121 8206 (r 2057970713 16398 (r 2046816223 131089 (l 2045765923 131095) (l 2046820351 524315)) (r 2130702241 134217754 (l 2130434143 19) (l 2147074051 2147483801))) (r 2269112501 13 (r 2147483647 35 (l 2147477503 2097180) (l 2251788359 12)) (r 2269526113 33554456 (l 2269518967 143) (l 2356515281 276))))) (r 2483008987 21 (r 2382345857 1048 (r 2364990457 12 (r 2362179583 536870936 (l 2362048511 15) (l 2363734343 18)) (r 2381928377 65559 (l 2365267291 2097168) (l 2382060223 532))) (r 2463178171 533008 (r 2406580221 655373 (l 2382346423 26) (l 2462768683 14)) (r 2463624613 8210 (l 2463217303 20) (l 2482573237 32793)))) (r 3056918497 524301 (r 2732979427 8388629 (r 2624141753 16 (l 2620247261 30) (l 2731128619 21)) (r 3000033961 8211 (l 2754601271 19) (l 3000730897 524438))) (r 3129469103 11 (r 3067970911 17 (l 3067968961 10253) (l 3068156257 141)) (r 3149392009 149 (l 3148995547 16) .nil)))))
def rr57 : Cache := (r 3572747263 25 (r 3209166847 2197 (r 3195539329 16 (r 3179389247 273 (r 3154092497 16398 (l 3153731551 557586) (l 3154110403 33562651)) (r 3193432117 22 (l 3193030111 163857) (l 3193438207 145))) (r 3208504801 14 (r 3204441953 4259862 (l 3204439087 142606362) (l 3208500751 8207)) (r 3208756741 524303 (l 3208749151 33685655) (l 3208880221 143)))) (r 3493863353 271 (r 3221200029 132110 (r 3220676611 33587351 (l 3220545541 2065) (l 3220695041 16)) (r 3403599491 14 (l 3221219327 4370) (l 3481555081 14))) (r 3559842233 5243924 (r 3494444417 18 (l 3494018417 65553) (l 3547413517 17)) (r 3572744921 20 (l 3560166319 18) .nil)))) (r 4091543551 142608412 (r 3710296027 32788 (r 3642096961 524435 (r 3640824679 2621457 (l 3613497331 531) (l 3642069877 15)) (r 3681173857 17 (l 3681158881 145) (l 3694728577 14))) (r 4090766377 8390673 (r 3723935707 32784 (l 3723858181 18) (l 4084987903 131090)) (r 4090777987 20 (l 4090773793 8206) (l 4091038243 533)))) (r 4538756153 1048595 (r 4261379209 131221 (r 4260632449 26 (l 4093478401 32911) (l 4260888607 15)) (r 4294148101 526353 (l 4261412863 26) (l 4294434817 20))) (r 4693887361 8719 (r 4693077931 141327 (l 4539037933 17) (l 4693698241 11)) (r 4706811391 15 (l 4706792617 25) .nil)))))
def rr28 : Cache := (r 3149897521 18 rr56 rr57)
def rr58 : Cache := (r 5556577157 16777235 (r 4926104737 524301 (r 4727495879 14 (r 4724091017 327701 (r 4723825297 14 (l 4723129897 144) (l 4723826047 20)) (r 4727337757 32784 (l 4726639193 16) (l 4727468701 131089))) (r 4730828251 524304 (r 4730398721 4369 (l 4727500831 537035287) (l 4730544127 2192)) (r 4747942789 16 (l 4747364353 13) (l 4764692921 20)))) (r 5240814377 1299 (r 4927244527 21 (r 4926724939 2064 (l 4926652453 14) (l 4927089961 2097295)) (r 4965421303 21 (l 4965146623 18) (l 4966041727 22))) (r 5465955377 1115154 (r 5461276063 532 (l 5461270057 141) (l 5462257201 530)) (r 5466172837 8388631 (l 5466025651 16) (l 5509213531 524308))))) (r 6416617891 20 (r 6298021129 2061 (r 6113566687 2067 (r 6087265441 10 (l 6001461793 17) (l 6088128667 524435)) (r 6249586687 18 (l 6249586561 524306) (l 6250625929 8339))) (r 6307454977 143 (r 6298784017 8390803 (l 6298778011 524308) (l 6299826583 20)) (r 6386876413 8207 (l 6386843383 17) (l 6390684577 17)))) (r 6418333693 8207 (r 6417797167 16 (r 6417498301 165913 (l 6417001411 21) (l 6417760441 10257)) (r 6418315333 21 (l 6417809407 25) (l 6418333183 24))) (r 6441005023 536870938 (r 6440609921 4113 (l 6440345761 657421) (l 6440960011 134217750)) (r 6442432509 32782 (l 6441383939 21) .nil)))))
def rr59 : Cache := (r 8186956801 8206 (r 7362317761 131215 (r 7119752767 524308 (r 6988884103 21 (r 6986447357 16651 (l 6943516847 65551) (l 6987720841 526867)) (r 6998190161 1052688 (l 6988888763 262163) (l 7058354767 18))) (r 7226993911 16 (r 7145924609 13 (l 7119757241 65564) (l 7145930681 17)) (r 7284193921 13 (l 7226998417 524305) (l 7284194107 22)))) (r 8170488121 2230288 (r 7447641847 32916 (r 7420562491 532494 (l 7420288987 18) (l 7447412059 32912)) (r 8118620161 15 (l 7448428543 2097170) (l 8169964321 532496))) (r 8182547209 17 (r 8182088191 13 (l 8181517147 13) (l 8182546303 23)) (r 8185988641 2064 (l 8183022721 16) .nil)))) (r 9461622277 140 (r 9000729743 1037 (r 8522760703 21 (r 8522758417 17 (l 8220779621 17825814) (l 8522760577 19)) (r 8588861443 19 (l 8588345347 17) (l 8588877823 26))) (r 9413237521 32783 (r 9411908719 34834 (l 9078075833 24) (l 9412049929 21)) (r 9447649843 524 (l 9413238271 529) (l 9454982741 18)))) (r 10931911961 1048592 (r 9528286303 18 (r 9494149123 131096 (l 9461694427 2063) (l 9495829261 32788)) (r 9852925591 8206 (l 9528287233 2097169) (l 10442611951 18))) (r 11018436607 134217751 (r 10932355001 18 (l 10932345547 18) (l 11017081039 534)) (r 11999642401 525 (l 11128623607 142) .nil)))))
def rr29 : Cache := (r 6442450941 8423444 rr58 rr59)
def rr14 : Cache := (r 4710858751 17 rr28 rr29)
def rr60 : Cache := (r 14290979897 1048591 (r 12834039727 7 (r 12599593087 23 (r 12501251857 2068 (r 12496884709 16 (l 12271881697 32784) (l 12501251731 18)) (r 12597568033 8216 (l 12596036251 19) (l 12598139143 17))) (r 12735340417 18 (r 12599687167 24 (l 12599664433 16) (l 12614139907 15)) (r 12784238589 16398 (l 12782157697 524301) (l 12817695041 15)))) (r 12880437601 2061 (r 12835582093 20 (r 12835070047 17 (l 12834043777 32784) (l 12835389817 16)) (r 12879921631 8953873 (l 12879905251 139281) (l 12880396651 2063))) (r 13977777881 21 (r 12882796543 131093 (l 12882255877 16) (l 12882804607 2067)) (r 14239457753 268 (l 14238932921 65808) (l 14239502383 15))))) (r 18100956673 17 (r 16363112329 2063 (r 14897119231 33554451 (r 14892409387 141 (l 14568387991 16) (l 14895283693 16)) (r 16339913059 16 (l 16238248321 14) (l 16340879329 524307))) (r 16371946051 137 (r 16366108543 25 (l 16365078811 32785) (l 16366174207 156)) (r 17042530303 24 (l 16374007297 15) (l 17176674313 131091)))) (r 18910019551 2228756 (r 18774798817 12 (r 18156224441 4115 (l 18155045641 144) (l 18774787111 8429586)) (r 18909459229 530 (l 18896456977 144) (l 18910003201 22))) (r 19058862847 524314 (r 18991663333 2097168 (l 18923388817 19) (l 19055411203 532)) (r 19708239871 2064 (l 19705834081 140) .nil)))))
def rr61 : Cache := (r 32476626817 14 (r 25562738689 2571 (r 24543767263 8209 (r 21864710107 146 (r 19864071859 8213 (l 19861779967 143) (l 19864184671 32790)) (r 24454362721 2097810 (l 22036854271 35782679) (l 24543761443 12))) (r 25194985897 32786 (r 25002504097 13 (l 24547638909 8396820) (l 25194763537 22)) (r 25232739929 16401 (l 25199179417 146) (l 25469640577 2061)))) (r 25764487183 17 (r 25760875267 22 (r 25667743897 524306 (l 25667031007 17) (l 25670115613 17)) (r 25764019711 167772184 (l 25763987467 18) (l 25764036607 159))) (r 28582535173 14 (r 27955507127 19 (l 25765406753 16) (l 28217270591 277)) (r 29790568447 2193 (l 29681156059 2097169) .nil)))) (r 39416496127 14 (r 32747983363 16 (r 32731967617 14 (r 32726354431 8341 (l 32679903103 8213) (l 32728344577 526349)) (r 32732348413 33554459 (l 32732284033 21) (l 32744048257 14))) (r 37820006647 18 (r 34355273761 12 (l 34355150881 12) (l 36312448811 17)) (r 38117543297 274 (l 38117533711 8589934623) (l 39416420947 18)))) (r 50398371601 32782 (r 43729420177 16 (r 39723559933 17 (l 39417020287 143) (l 39728133691 13)) (r 48910714927 11 (l 44073708031 8396829) (l 50392596481 2097296))) (r 51342474751 2072 (r 51342071311 16 (l 51341853049 17) (l 51342344191 2099218)) (r 51521774977 14 (l 51521734027 144) .nil)))))
def rr30 : Cache := (r 19708472617 14 rr60 rr61)
def rr62 : Cache := (r 97685601731 16 (r 68718952447 27 (r 59582185471 8388626 (r 55910960933 12 (r 51528073213 21 (l 51528039391 524818) (l 51539607551 13)) (r 58273562587 19 (l 56955731897 272) (l 59364736987 19))) (r 68182084489 16 (r 65452707937 144 (l 64953253507 17) (l 65464179817 17)) (r 68710170691 12 (l 68706353251 13) (l 68718821377 32784)))) (r 78832984063 8211 (r 76226290687 144 (r 75640078207 8388625 (l 75308981521 131097) (l 75966523393 529)) (r 78823311751 24 (l 76235067353 25) (l 78832934911 41943192))) (r 79456894939 535 (r 79456667611 9043987 (l 78835982917 14) (l 79456738687 20)) (r 87455287097 16409 (l 87455286031 2195) (l 88131349949 15))))) (r 130929393631 33685652 (r 103043541763 131084 (r 100931600383 531 (r 100797496831 23 (l 100780538281 2064) (l 100930830337 2194)) (r 101878562689 8388625 (l 100931731409 16399) (l 102680748031 20))) (r 111822241721 1048594 (r 103058112511 2228753 (l 103056078847 8388628) (l 111822144913 526)) (r 116702084911 34218518 (l 113916116921 18) (l 130928392801 131087)))) (r 150608771791 14 (r 137421905953 20 (r 137420996737 14 (l 136364134561 32782) (l 137421389857 141)) (r 137437511683 532 (l 137422045183 535) (l 137437872127 524311))) (r 152470044673 8204 (r 151387111387 8912919 (l 151280156407 19) (l 151934205823 8221)) (r 152470902713 1065234 (l 152470173187 2065) .nil)))))
def rr63 : Cache := (r 549650809627 15 (r 272730423169 19 (r 201595027327 23 (r 192046788403 14 (r 157665869821 16 (l 157643400613 523) (l 157672275931 18)) (r 195642906721 32778 (l 192046824721 8203) (l 200020066177 20))) (r 261456134143 8211 (r 206087127041 269 (l 205369497103 12) (l 206116487167 32786)) (r 261858787327 20 (l 261858787261 28) (l 272729642881 8210)))) (r 410169376577 12 (r 274842779647 18 (r 274842255427 557077 (l 274827034723 16) (l 274842517603 15)) (r 302560313273 12 (l 290499592121 18) (l 403726131583 15))) (r 412232163493 18 (r 410722217023 131090 (l 410664581167 139) (l 412224585727 15)) (r 455664467897 14 (l 412249747423 2097172) .nil)))) (r 1205979840229 527 (r 806379978751 17 (r 607737872101 2061 (r 549687132289 146 (l 549686607871 524306) (l 602447248657 17)) (r 635655159511 532503 (l 609883668481 33554451) (l 806373740593 131093))) (r 824464900087 13 (r 824314959877 526353 (l 807452803063 528) (l 824447549803 8211)) (r 1099376361463 528 (l 1047435149311 32791) (l 1099503239167 22)))) (r 2199006445567 15 (r 1614905606143 131089 (r 1612760218897 16 (l 1210240212991 43150) (l 1612760219647 524307)) (r 1648898342911 10259 (l 1642959192031 10616977) (l 2199002152993 18))) (r 8795010891703 536879127 (r 3285918384061 531 (l 2542601240539 524434) (l 4189740595297 2062)) (r 35184094183423 21 (l 8796067856383 16) .nil)))))
def rr31 : Cache := (r 152471338937 22 rr62 rr63)
def rr15 : Cache := (r 51527925793 17 rr30 rr31)
def rr7 : Cache := (r 12002924641 144 rr14 rr15)
def rr3 : Cache := (r 1786771967 268435478 rr6 rr7)
def rr1 : Cache := (r 73814287 158 rr2 rr3)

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
private def m8 := (n 1657231 23 (n 288751 23 (n 71881 23 (n 24571 1 (n 15493 23 (n 6091 16 (n 4513 23 (l 1951 4) (l 6007 23)) (n 9397 1 (l 6673 23) (l 11467 23))) (n 18013 4 (n 15607 16 (l 15583 23) (l 16381 23)) (n 23371 16 (l 18793 4) (l 24481 23)))) (n 39901 1 (n 31231 23 (n 27823 23 (l 27253 23) (l 28411 1)) (n 36067 23 (l 36037 1) (l 37591 1))) (n 56701 16 (n 48991 23 (l 46831 23) (l 49141 16)) (n 56821 23 (l 56767 16) (l 56827 23))))) (n 166351 16 (n 98047 23 (n 75181 16 (n 72073 23 (l 72031 1) (l 72223 23)) (n 93487 23 (l 91621 4) (l 97927 23))) (n 144103 23 (n 113647 23 (l 106783 4) (l 144061 23)) (n 146683 4 (l 144271 23) (l 150343 4)))) (n 218047 23 (n 187003 23 (n 168127 1 (l 166567 23) (l 183487 1)) (n 194911 23 (l 190753 23) (l 195967 23))) (n 262111 1 (n 249727 23 (l 246937 1) (l 251623 23)) (n 277183 23 (l 275641 1) .empty))))) (n 854263 23 (n 547387 1 (n 434803 23 (n 373987 16 (n 366787 16 (l 336253 23) (l 373951 23)) (n 391711 1 (l 388111 1) (l 434431 23))) (n 453631 23 (n 445183 23 (l 444517 23) (l 452953 23)) (n 499711 23 (l 499423 23) (l 524221 23)))) (n 638431 1 (n 577531 1 (n 573277 16 (l 570991 23) (l 576703 23)) (n 587563 23 (l 579583 4) (l 589711 1))) (n 776221 23 (n 747871 23 (l 732967 23) (l 770047 23)) (n 783487 23 (l 783421 4) (l 786271 23))))) (n 1155061 23 (n 1048447 1 (n 906943 23 (n 900937 1 (l 883411 16) (l 905833 4)) (n 909151 23 (l 908287 23) (l 909247 23))) (n 1123327 23 (n 1098667 1 (l 1048573 23) (l 1102567 23)) (n 1153183 23 (l 1150531 16) (l 1153531 23)))) (n 1279561 1 (n 1179421 1 (n 1173463 23 (l 1163263 23) (l 1178623 23)) (n 1276861 23 (l 1202743 4) (l 1277461 1))) (n 1568767 16 (n 1554733 23 (l 1335457 23) (l 1566847 23)) (n 1572607 23 (l 1572511 16) .empty)))))) (n 5109847 23 (n 3104887 1 (n 2229103 4 (n 1814431 23 (n 1729843 4 (n 1708543 23 (l 1694941 23) (l 1729747 23)) (n 1778071 16 (l 1735807 1) (l 1801873 23))) (n 1994623 23 (n 1816543 23 (l 1816063 23) (l 1983103 23)) (n 2196967 1 (l 2096893 23) (l 2209663 23)))) (n 2666071 23 (n 2358841 4 (n 2293111 23 (l 2287777 1) (l 2306671 23)) (n 2553631 23 (l 2405791 1) (l 2657191 23))) (n 2929603 23 (n 2912617 16 (l 2690047 1) (l 2912683 23)) (n 2968243 23 (l 2930401 23) (l 3079627 23))))) (n 3636991 23 (n 3450283 23 (n 3135487 16 (n 3120643 23 (l 3109213 23) (l 3121087 23)) (n 3390391 16 (l 3145327 23) (l 3399961 1))) (n 3608323 23 (n 3471613 23 (l 3458821 23) (l 3480703 23)) (n 3628927 1 (l 3624223 23) (l 3633151 23)))) (n 4605247 23 (n 4425571 23 (n 4194271 4 (l 3995647 23) (l 4393933 23)) (n 4576063 23 (l 4575553 23) (l 4600447 16))) (n 4811263 23 (n 4636663 23 (l 4620283 23) (l 4700491 23)) (n 4811647 23 (l 4811581 1) .empty))))) (n 7995391 1 (n 6267367 16 (n 5938843 23 (n 5330293 4 (n 5126767 23 (l 5116543 23) (l 5211727 1)) (n 5863807 23 (l 5380093 23) (l 5936233 23))) (n 5996527 16 (n 5983231 23 (l 5975071 4) (l 5983807 23)) (n 6209773 23 (l 6152191 4) (l 6241033 23)))) (n 7201153 23 (n 6915067 16 (n 6799921 1 (l 6290047 1) (l 6896143 23)) (n 6924991 23 (l 6915967 23) (l 6925003 23))) (n 7273087 23 (n 7255477 16 (l 7246663 23) (l 7257853 23)) (n 7928863 23 (l 7901983 4) .empty)))) (n 9623161 4 (n 9224191 23 (n 9152677 23 (n 8789281 16 (l 8001841 23) (l 8819977 23)) (n 9170983 23 (l 9162367 23) (l 9193741 23))) (n 9239071 23 (n 9226687 16 (l 9225343 23) (l 9233407 23)) (n 9401023 23 (l 9326851 4) (l 9621943 23)))) (n 10682911 23 (n 10231951 1 (n 10171081 23 (l 9623167 23) (l 10214527 23)) (n 10674991 23 (l 10255807 23) (l 10675831 1))) (n 11725663 23 (n 10886143 23 (l 10683391 4) (l 11721607 23)) (n 11922733 23 (l 11737183 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok8 : correct m8=true := by decide +kernel
private def m9 := (n 55350223 23 (n 28268431 23 (n 18775423 23 (n 14415007 16 (n 13599841 23 (n 12534271 23 (n 12474367 23 (l 11986147 23) (l 12484543 23)) (n 12580093 23 (l 12535807 23) (l 13561567 23))) (n 13858231 4 (n 13807753 23 (l 13620223 23) (l 13838743 23)) (n 13959103 23 (l 13956043 23) (l 14134591 23)))) (n 18285307 16 (n 16777183 23 (n 15990781 23 (l 15804031 1) (l 16073983 23)) (n 17600047 23 (l 17515291 1) (l 17973247 23))) (n 18420991 16 (n 18336391 23 (l 18335497 23) (l 18390487 23)) (n 18466303 4 (l 18445183 23) (l 18480127 23))))) (n 24952831 23 (n 21444607 23 (n 20429203 23 (n 18870727 23 (l 18801403 23) (l 19396213 23)) (n 21256771 4 (l 20471713 4) (l 21351661 23))) (n 23936383 23 (n 23895847 1 (l 23749507 23) (l 23932927 23)) (n 24412447 23 (l 23982271 1) (l 24948607 16)))) (n 27142237 23 (n 25910347 23 (n 25100287 1 (l 25083391 16) (l 25161727 23)) (n 27122881 23 (l 27099823 23) (l 27122947 23))) (n 27672313 23 (n 27589567 23 (l 27204223 4) (l 27671551 23)) (n 27815503 4 (l 27803647 23) .empty))))) (n 42328591 16 (n 36591493 23 (n 31975711 23 (n 29003263 23 (n 28865791 4 (l 28269151 16) (l 28985503 23)) (n 29092351 16 (l 29064703 23) (l 31608061 4))) (n 33292033 23 (n 32024833 23 (l 31981567 23) (l 32278303 23)) (n 33554167 16 (l 33548287 23) (l 35157127 23)))) (n 36962047 23 (n 36803071 23 (n 36610711 23 (l 36594643 23) (l 36792991 23)) (n 36896767 23 (l 36829951 16) (l 36959743 23))) (n 37741567 23 (n 37224163 4 (l 36977503 23) (l 37741471 23)) (n 41722123 23 (l 40938031 23) .empty)))) (n 49211527 23 (n 46972927 23 (n 42699967 23 (n 42642343 23 (l 42639151 23) (l 42697411 23)) (n 42704257 1 (l 42703327 23) (l 46972543 23))) (n 47788633 23 (n 47694991 16 (l 47491903 4) (l 47702623 4)) (n 47970751 23 (l 47800567 23) (l 49209343 23)))) (n 51820507 23 (n 50145301 4 (n 49930303 23 (l 49217527 1) (l 50138623 23)) (n 50200573 23 (l 50200543 23) (l 50320351 16))) (n 54399391 23 (n 53109703 23 (l 53000581 23) (l 54172633 4)) (n 55342981 23 (l 55204243 4) .empty)))))) (n 103640827 16 (n 75480511 16 (n 67108351 4 (n 62715577 1 (n 57440353 4 (n 56898271 23 (l 55623103 23) (l 56983477 23)) (n 57987583 23 (l 57735163 23) (l 58006231 23))) (n 63926143 23 (n 63463423 4 (l 63215743 4) (l 63918661 23)) (n 64319467 23 (l 63963007 1) (l 66572383 23)))) (n 73634047 23 (n 71787097 23 (n 70303231 1 (l 70302943 23) (l 70673023 23)) (n 73141231 23 (l 71896063 23) (l 73217527 16))) (n 73813951 16 (n 73785343 4 (l 73641103 23) (l 73809781 23)) (n 73919191 4 (l 73814287 1) (l 74566021 23))))) (n 95492623 23 (n 85408513 23 (n 81891871 23 (n 77585077 23 (l 76985287 23) (l 81855607 23)) (n 85395391 23 (l 85282627 23) (l 85406647 23))) (n 93945667 16 (n 93211903 23 (l 86081461 23) (l 93945343 23)) (n 95067163 23 (l 95021503 23) (l 95132671 23)))) (n 99551743 23 (n 98435053 23 (n 95876041 23 (l 95629321 23) (l 97649791 23)) (n 99356287 23 (l 98554111 1) (l 99356671 23))) (n 100335583 23 (n 99793051 23 (l 99615751 4) (l 100278271 23)) (n 100646911 23 (l 100382767 23) .empty))))) (n 140604511 23 (n 115785727 23 (n 111632383 23 (n 108491791 23 (n 104161117 23 (l 104006641 4) (l 105843697 23)) (n 110700151 23 (l 108492511 23) (l 111194227 16))) (n 115038073 23 (n 113064703 23 (l 112895557 1) (l 113967103 23)) (n 115331071 23 (l 115222273 23) (l 115463827 23)))) (n 127926013 23 (n 125798593 23 (n 116365813 23 (l 115956223 23) (l 116372917 23)) (n 127557721 16 (l 126431743 4) (l 127860223 23))) (n 128656327 23 (n 128638651 23 (l 128029471 1) (l 128642743 23)) (n 140241781 23 (l 140122327 23) .empty)))) (n 147829207 16 (n 146680081 4 (n 141913663 23 (n 141345481 23 (l 140605951 23) (l 141845503 23)) (n 146454367 23 (l 146442847 23) (l 146597887 23))) (n 147587071 1 (n 147214303 23 (l 147099871 23) (l 147283711 23)) (n 147628573 23 (l 147604003 23) (l 147730423 23)))) (n 150966271 16 (n 150175231 23 (n 147848191 23 (l 147847807 23) (l 148897663 23)) (n 150417307 23 (l 150184063 23) (l 150423661 1))) (n 163418623 23 (n 153976831 23 (l 153970591 4) (l 155170303 23)) (n 170060287 16 (l 163773703 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok9 : correct m9=true := by decide +kernel
private def m4 := (n 11967583 23 m8 m9)
set_option maxRecDepth 100000 in
private theorem ok4 : correct m4=true := correct_node (by decide +kernel) ok8 ok9
private def m10 := (n 562538707 23 (n 295460863 23 (n 229762303 23 (n 200548351 23 (n 191846341 23 (n 189301627 23 (n 173564821 23 (l 170209783 23) (l 187794703 23)) (n 191481343 23 (l 191060893 23) (l 191748181 23))) (n 197108221 23 (n 196870111 23 (l 195591937 1) (l 197096191 23)) (n 199005823 23 (l 198712831 1) (l 199753471 23)))) (n 222500323 23 (n 201281407 16 (n 200581207 23 (l 200555743 4) (l 200800771 16)) (n 216849673 23 (l 201326143 23) (l 221738953 23))) (n 225791113 23 (n 222524023 23 (l 222510307 16) (l 222618511 23)) (n 227593087 23 (l 226153471 1) (l 227906383 23))))) (n 257317183 23 (n 251596621 4 (n 230959087 1 (n 230926327 23 (l 230774623 23) (l 230939647 23)) (n 232024927 16 (l 231543187 23) (l 232175263 23))) (n 255850591 1 (n 255311743 23 (l 252864487 23) (l 255721471 1)) (n 256899583 23 (l 255852511 1) (l 257293411 4)))) (n 292904671 23 (n 282255871 23 (n 281256991 23 (l 281214253 23) (l 281474671 23)) (n 292733983 23 (l 283689871 1) (l 292870111 23))) (n 294428671 16 (n 293386783 23 (l 293195647 1) (l 294294943 23)) (n 295253983 23 (l 295122943 23) .empty))))) (n 433825663 23 (n 344284111 4 (n 310377607 23 (n 299423743 23 (n 297793303 4 (l 297758947 16) (l 298455067 23)) (n 307945471 23 (l 301932031 23) (l 310339423 23))) (n 341295103 4 (n 326865823 23 (l 326413897 1) (l 327567871 23)) (n 341626591 23 (l 341581567 1) (l 341877247 23)))) (n 397425661 23 (n 381584383 23 (n 379992463 23 (l 375067423 23) (l 380530687 16)) (n 391183873 23 (l 382967791 23) (l 397425151 4))) (n 402651967 23 (n 400504843 23 (l 398011903 23) (l 401096887 23)) (n 433381063 23 (l 416670031 23) .empty)))) (n 465416971 1 (n 443199487 23 (n 441544171 4 (n 440894977 23 (l 433967167 23) (l 441141157 23)) (n 442800607 23 (l 442621951 23) (l 442801717 16))) (n 460258081 23 (n 446693371 16 (l 445525567 23) (l 455262133 23)) (n 463900543 23 (l 461324287 16) (l 465042943 23)))) (n 511611391 23 (n 505710847 1 (n 465534463 23 (l 465463477 23) (l 505056511 23)) (n 510591253 23 (l 507707383 23) (l 511442941 23))) (n 536866807 23 (n 515298403 23 (l 511703623 23) (l 532610821 16)) (n 562351423 23 (l 562047643 23) .empty)))))) (n 919012543 23 (n 759992383 23 (n 593492863 23 (n 589279231 23 (n 585771391 1 (n 567379741 23 (l 562945441 4) (l 585129823 23)) (n 586744063 23 (l 585818143 23) (l 588315907 23))) (n 591264511 4 (n 590348287 23 (l 590282743 23) (l 590938111 1)) (n 591353527 23 (l 591291907 23) (l 593421001 23)))) (n 682226431 23 (n 620677663 4 (n 601662847 23 (l 600817663 4) (l 615794551 16)) (n 652828927 23 (l 652656931 4) (l 655094563 23))) (n 683253247 23 (n 682590133 23 (l 682277503 23) (l 683163133 23)) (n 698115091 23 (l 683753743 23) (l 751566847 23))))) (n 832007347 23 (n 794851327 23 (n 765935551 16 (n 763052053 23 (l 761037007 23) (l 764230111 23)) (n 766992727 16 (l 765968383 23) (l 767113471 4))) (n 802224127 23 (n 798355423 4 (l 796926007 23) (l 802193407 23)) (n 805203967 23 (l 802668511 16) (l 805300003 23)))) (n 890239291 23 (n 881790463 23 (n 866641903 23 (l 832053127 23) (l 874767853 23)) (n 885601141 16 (l 883088911 16) (l 886226827 23))) (n 903224533 23 (n 893241343 23 (l 890239423 23) (l 893384053 23)) (n 911569591 23 (l 904517443 23) .empty))))) (n 1177714687 23 (n 1023410041 16 (n 930939913 23 (n 927570463 23 (n 923794951 23 (l 923707387 23) (l 923836351 4)) (n 930841621 23 (l 927649717 23) (l 930926881 1))) (n 1022698591 23 (n 1011458047 23 (l 930955231 4) (l 1021121923 23)) (n 1023279391 23 (l 1022757121 23) (l 1023408223 4)))) (n 1131311743 23 (n 1120901071 4 (n 1029026287 23 (l 1023554131 4) (l 1073733343 23)) (n 1125029413 23 (l 1124167423 23) (l 1130768383 4))) (n 1173362143 23 (n 1171471681 23 (l 1171025287 16) (l 1171472383 23)) (n 1176702847 23 (l 1173440647 23) .empty)))) (n 1305326851 4 (n 1191032383 23 (n 1181876221 23 (n 1180843903 23 (l 1178558431 23) (l 1181627053 23)) (n 1182728191 23 (l 1182567433 23) (l 1186985983 23))) (n 1231615141 23 (n 1191178927 23 (l 1191172963 23) (l 1203330943 4)) (n 1231764727 23 (l 1231764607 23) (l 1231764991 23)))) (n 1377296383 23 (n 1364555263 23 (n 1354001827 23 (l 1312701391 23) (l 1361696383 4)) (n 1372203607 23 (l 1365028351 23) (l 1377294067 23))) (n 1528736863 23 (n 1526239711 23 (l 1526234623 4) (l 1528585087 16)) (n 1562466013 23 (l 1534322683 4) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok10 : correct m10=true := by decide +kernel
private def m11 := (n 3681305311 23 (n 2365579261 23 (n 2042610463 23 (n 1779932227 23 (n 1610251231 16 (n 1595929627 23 (n 1576865791 16 (l 1574961151 23) (l 1577046271 1)) (n 1604445943 23 (l 1597737187 23) (l 1604452351 23))) (n 1734364483 23 (n 1610407423 23 (l 1610283007 23) (l 1610409967 23)) (n 1749328813 23 (l 1735879687 23) (l 1763579911 23)))) (n 1846509493 23 (n 1809223711 23 (n 1806533503 23 (l 1786409983 23) (l 1809154267 23)) (n 1843494661 23 (l 1809227647 23) (l 1846206463 4))) (n 1857402367 23 (n 1847672383 23 (l 1847296921 23) (l 1855299583 23)) (n 1862268607 16 (l 1861569601 4) (l 2030764543 23))))) (n 2269518967 1 (n 2065556707 23 (n 2047114351 23 (n 2046816223 23 (l 2045763583 23) (l 2046820351 23)) (n 2060555467 23 (l 2049399073 23) (l 2061231103 23))) (n 2249955583 23 (n 2147205121 23 (l 2130434143 23) (l 2147477503 23)) (n 2251734943 23 (l 2250154831 16) (l 2261391871 23)))) (n 2356530367 23 (n 2342960863 23 (n 2297511133 23 (l 2270686783 23) (l 2334872767 23)) (n 2352835027 23 (l 2346553543 23) (l 2352979423 23))) (n 2362179583 23 (n 2361393127 23 (l 2360983423 23) (l 2362046431 1)) (n 2365057483 23 (l 2364990493 23) .empty))))) (n 3154092541 4 (n 2754262387 23 (n 2463610441 16 (n 2387269993 23 (n 2382060223 4 (l 2365580683 23) (l 2382346423 23)) (n 2406669247 1 (l 2406580207 1) (l 2413817347 16))) (n 2731092607 23 (n 2599492957 23 (l 2482573237 23) (l 2723356543 4)) (n 2734681087 16 (l 2732979427 23) (l 2744905087 1)))) (n 3057157933 23 (n 3000039967 23 (n 2792460367 23 (l 2754272887 1) (l 2976792877 23)) (n 3042174313 23 (l 3000533383 23) (l 3052479487 23))) (n 3153539071 4 (n 3063857023 23 (l 3063742453 23) (l 3067970911 23)) (n 3153731551 4 (l 3153719551 23) .empty)))) (n 3532834783 23 (n 3208880221 1 (n 3191865343 23 (n 3179401207 23 (l 3154110403 23) (l 3184091167 23)) (n 3193438207 1 (l 3192853471 16) (l 3204439087 23))) (n 3328208647 1 (n 3210739711 4 (l 3209166847 1) (l 3220676611 1)) (n 3499065343 23 (l 3481559551 16) (l 3499091437 23)))) (n 3612465631 23 (n 3560169187 1 (n 3542426311 23 (l 3540972571 16) (l 3558215263 23)) (n 3572498431 23 (l 3561913231 1) (l 3572747263 23))) (n 3676196863 4 (n 3646502143 4 (l 3646278367 23) (l 3646942591 23)) (n 3681211447 23 (l 3680917663 4) .empty)))))) (n 5441733343 23 (n 4693700191 23 (n 4092891007 23 (n 3723707527 23 (n 3715954687 23 (n 3695345383 23 (l 3681610111 23) (l 3705115027 23)) (n 3720347647 23 (l 3719879311 23) (l 3723366487 16))) (n 4061658373 23 (n 3933669373 23 (l 3724530703 23) (l 4059577351 23)) (n 4085219953 4 (l 4084987903 23) (l 4091543551 16)))) (n 4499313151 23 (n 4131113983 23 (n 4098726013 23 (l 4094216527 23) (l 4116567241 4)) (n 4261412863 23 (l 4260888607 23) (l 4294148101 16))) (n 4539037933 23 (n 4503563527 23 (l 4500040003 23) (l 4503594751 23)) (n 4687016533 23 (l 4681038847 23) (l 4687093903 4))))) (n 4730534623 4 (n 4723232011 23 (n 4713066751 23 (n 4706811391 23 (l 4705940893 23) (l 4710858751 23)) (n 4722996127 23 (l 4722785791 16) (l 4723135903 23))) (n 4724092861 23 (n 4723826047 23 (l 4723269631 1) (l 4723916167 16)) (n 4730212351 16 (l 4727500831 4) (l 4730404351 23)))) (n 4966041727 23 (n 4813160413 23 (n 4747365751 23 (l 4730544127 1) (l 4806508543 23)) (n 4965146623 23 (l 4927221031 16) (l 4965421303 23))) (n 5248623103 23 (n 5207281147 23 (l 5203022287 23) (l 5222303143 23)) (n 5416581151 23 (l 5416255357 1) .empty))))) (n 6441005023 23 (n 6249586687 23 (n 5992234033 23 (n 5461276063 4 (n 5446710823 23 (l 5441733631 23) (l 5449497343 23)) (n 5465594767 16 (l 5462237167 1) (l 5465595391 4))) (n 6087296671 23 (n 6056748871 23 (l 6001461793 23) (l 6079613443 23)) (n 6136907263 23 (l 6136312513 23) (l 6136907767 23)))) (n 6417498301 16 (n 6386876413 23 (n 6299826583 23 (l 6298784017 1) (l 6386843383 23)) (n 6391207951 23 (l 6391074847 23) (l 6408105007 23))) (n 6418333693 23 (n 6417809407 23 (l 6417760441 16) (l 6418333183 23)) (n 6425624671 4 (l 6420658807 23) .empty)))) (n 7094682733 23 (n 6963120127 23 (n 6442431487 1 (n 6441639871 1 (l 6441353221 4) (l 6441664507 16)) (n 6934289407 23 (l 6932943007 23) (l 6943474687 23))) (n 7081951231 23 (n 7028314087 23 (l 6988884103 23) (l 7054302127 16)) (n 7091224831 4 (l 7089813487 23) (l 7091685631 4)))) (n 7362317761 1 (n 7119752767 23 (n 7109869567 1 (l 7098532351 23) (l 7117713523 23)) (n 7284193921 23 (l 7120329823 23) (l 7362122167 23))) (n 7422410623 4 (n 7382430751 23 (l 7373847583 4) (l 7410286591 23)) (n 7440687103 23 (l 7424797663 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok11 : correct m11=true := by decide +kernel
private def m5 := (n 1574767393 4 m10 m11)
set_option maxRecDepth 100000 in
private theorem ok5 : correct m5=true := correct_node (by decide +kernel) ok10 ok11
private def m2 := (n 170189407 23 m4 m5)
set_option maxRecDepth 100000 in
private theorem ok2 : correct m2=true := correct_node (by decide +kernel) ok4 ok5
private def m12 := (n 14881014913 23 (n 11129826541 1 (n 9426915373 23 (n 8588877823 23 (n 8182546303 23 (n 8155693123 23 (n 7448428543 23 (l 7447871191 4) (l 8017549831 23)) (n 8170488607 23 (l 8169495127 23) (l 8182088191 23))) (n 8187265783 23 (n 8186956801 23 (l 8186019871 23) (l 8187218911 23)) (n 8522758417 23 (l 8188433047 23) (l 8522760703 23)))) (n 9371772481 23 (n 9031657471 23 (n 9001159987 16 (l 8998525567 1) (l 9007127071 4)) (n 9046147063 23 (l 9046110847 23) (l 9362077183 23))) (n 9414362623 23 (n 9413048797 23 (l 9372958813 23) (l 9413238271 4)) (n 9421717471 1 (l 9421645621 23) (l 9426061123 4))))) (n 9626605567 23 (n 9460225987 23 (n 9446259793 23 (n 9444523903 23 (l 9426915583 23) (l 9446079583 23)) (n 9448194031 23 (l 9448128511 23) (l 9449765323 23))) (n 9466241023 23 (n 9461088253 23 (l 9461069311 23) (l 9461656447 23)) (n 9544401847 16 (l 9528286303 23) (l 9626320831 23)))) (n 10922540113 23 (n 10445262847 23 (n 9854179921 1 (l 9853052191 23) (l 10437130663 23)) (n 10832585887 16 (l 10481572063 23) (l 10883466751 16))) (n 10932289663 23 (n 10932050431 23 (l 10924448767 23) (l 10932051967 23)) (n 11018436607 23 (l 10979638783 23) .empty))))) (n 13314893551 23 (n 12599593087 23 (n 12274581463 23 (n 12008987161 23 (n 11999657983 23 (l 11909149663 23) (l 12000880711 23)) (n 12253134847 1 (l 12176257333 4) (l 12272632831 23))) (n 12517884031 23 (n 12501251857 16 (l 12499172863 23) (l 12516372223 23)) (n 12598133143 23 (l 12597568033 23) (l 12598139143 23)))) (n 12834316927 23 (n 12717604831 23 (n 12614156287 16 (l 12599687167 23) (l 12614909953 23)) (n 12717653887 1 (l 12717621247 1) (l 12767360923 23))) (n 12882796543 23 (n 12838666591 23 (l 12835084033 23) (l 12879921631 23)) (n 12884877307 23 (l 12882804607 16) .empty)))) (n 14294187871 23 (n 14076873553 23 (n 13886948863 23 (n 13866270463 23 (l 13333439887 23) (l 13882741657 23)) (n 13896308641 23 (l 13887045631 23) (l 13975453411 16))) (n 14169654943 23 (n 14129422591 4 (l 14120911561 16) (l 14168811583 23)) (n 14239939243 23 (l 14169808831 23) (l 14241732067 16)))) (n 14769650527 1 (n 14568387991 23 (n 14473436671 23 (l 14473244671 23) (l 14563265953 23)) (n 14724635521 23 (l 14704200703 23) (l 14762377183 23))) (n 14842395487 23 (n 14778976831 16 (l 14769651703 23) (l 14779284991 4)) (n 14864580607 23 (l 14849595391 23) .empty)))))) (n 21768113503 23 (n 18826079641 23 (n 16374529663 23 (n 14897119231 23 (n 14894824117 16 (n 14892556807 23 (l 14881390591 23) (l 14893343071 23)) (n 14895117823 23 (l 14895038623 23) (l 14895283693 23))) (n 16340961631 23 (n 16183319743 23 (l 14898167743 4) (l 16183328767 23)) (n 16366174207 1 (l 16366108543 23) (l 16371721087 23)))) (n 18127142911 23 (n 17042530303 23 (n 16523954911 23 (l 16374560767 23) (l 16526473471 23)) (n 17986678783 23 (l 17043546271 23) (l 18100987903 23))) (n 18773027263 23 (n 18736404607 23 (l 18128290591 4) (l 18748760047 23)) (n 18782173183 4 (l 18775549951 4) (l 18825649663 23))))) (n 19253379007 23 (n 18921619267 23 (n 18907114873 23 (n 18850013827 23 (l 18827173471 23) (l 18875224063 4)) (n 18910019551 4 (l 18907603027 1) (l 18921594883 23))) (n 19072596847 23 (n 19056481783 23 (l 18923244553 23) (l 19058862847 23)) (n 19223560063 23 (l 19159851727 23) (l 19253215231 23)))) (n 19861779967 1 (n 19706609557 23 (n 19705425631 23 (l 19705425367 23) (l 19706029201 23)) (n 19708097701 23 (l 19706880961 4) (l 19708239871 16))) (n 20993050453 4 (n 19864184671 23 (l 19861798783 23) (l 20963257507 23)) (n 21767708671 23 (l 21675796783 23) .empty))))) (n 25551699967 23 (n 24418155841 23 (n 22036831183 23 (n 21877204303 4 (n 21787418623 4 (l 21784099327 23) (l 21848140063 23)) (n 21959235967 23 (l 21880143871 23) (l 22034183167 23))) (n 23811821311 1 (n 22248917377 23 (l 22036854271 23) (l 22257247213 23)) (n 24014159383 23 (l 24005849281 23) (l 24037750783 23)))) (n 25035728947 23 (n 24543669013 23 (n 24509937631 23 (l 24455301151 23) (l 24509939647 23)) (n 24997799143 23 (l 24543767263 23) (l 25032744193 23))) (n 25232740327 23 (n 25229852407 23 (l 25228312567 23) (l 25229852671 1)) (n 25470664831 23 (l 25468097653 23) .empty)))) (n 28439478271 23 (n 25769730043 23 (n 25677455623 23 (n 25632420031 23 (l 25562751007 16) (l 25667055487 1)) (n 25764019711 23 (l 25685392351 23) (l 25764036607 1))) (n 27955347163 23 (n 27894216703 23 (l 25769752831 16) (l 27945789427 23)) (n 28360412671 23 (l 28241920423 4) (l 28366742527 16)))) (n 29557560511 4 (n 28903173073 23 (n 28483518463 23 (l 28475552803 4) (l 28485984343 23)) (n 29131914751 4 (l 28907978647 23) (l 29450475007 1))) (n 29682065407 23 (n 29562758143 4 (l 29558349823 23) (l 29563551727 16)) (n 29784818773 23 (l 29684793343 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok12 : correct m12=true := by decide +kernel
private def m13 := (n 72624879871 23 (n 44073708031 23 (n 37764438661 16 (n 36128751487 23 (n 32728305943 4 (n 32673935743 23 (n 29791467007 16 (l 29790568447 1) (l 29796335551 23)) (n 32681759623 23 (l 32679903103 23) (l 32726354431 1))) (n 32749121311 23 (n 32743892101 23 (l 32732348413 23) (l 32748867967 23)) (n 35861282563 23 (l 33055309681 1) (l 35994102271 23)))) (n 37496126263 23 (n 36312449023 23 (n 36310091281 23 (l 36254254657 23) (l 36312303487 23)) (n 37472809183 23 (l 37409680831 23) (l 37491846943 23))) (n 37647616921 23 (n 37542700927 16 (l 37497657541 16) (l 37551098887 23)) (n 37682053921 23 (l 37657567231 4) (l 37686798133 23))))) (n 39417020287 1 (n 37844276983 23 (n 37792913953 23 (n 37786157047 23 (l 37782290047 23) (l 37787009023 23)) (n 37820006647 23 (l 37815278191 23) (l 37842108481 23))) (n 38498214301 1 (n 38117533711 23 (l 38113127167 23) (l 38497400701 23)) (n 39412208767 23 (l 39411668161 1) (l 39416496127 23)))) (n 43351668691 23 (n 41772581887 16 (n 39723540991 23 (l 39417758857 23) (l 39723559933 23)) (n 41926514731 16 (l 41781051391 23) (l 42711590983 23))) (n 43729420213 23 (n 43690208503 23 (l 43533867007 23) (l 43722440191 23)) (n 44068366051 23 (l 43754672383 23) .empty))))) (n 51539509183 23 (n 50459705311 1 (n 48908725441 4 (n 48075269947 1 (n 48008534143 4 (l 44681355967 23) (l 48008630143 23)) (n 48842801023 23 (l 48450881761 23) (l 48844328023 23))) (n 49095262207 23 (n 48961213471 23 (l 48910727167 23) (l 49088532991 23)) (n 50456625151 23 (l 50398358833 23) (l 50459704831 23)))) (n 51342474751 16 (n 51095011327 23 (n 50465480671 4 (l 50459705341 23) (l 51094359361 23)) (n 51334110973 23 (l 51333041413 23) (l 51342344191 16))) (n 51528039391 4 (n 51371835391 1 (l 51371181313 23) (l 51395453023 23)) (n 51530825767 23 (l 51528073213 23) .empty)))) (n 58351081471 23 (n 56955731683 23 (n 55985463007 23 (n 55901766727 23 (l 55704977407 23) (l 55904082523 23)) (n 56517653791 23 (l 56470028863 23) (l 56550718303 4))) (n 57176489983 23 (n 56957831011 23 (l 56957475727 16) (l 57159276673 23)) (n 57892978687 23 (l 57815969311 23) (l 58263418777 23)))) (n 65452708861 23 (n 59582185471 23 (n 59115659263 23 (l 58898544127 23) (l 59581136893 23)) (n 64647233407 23 (l 59592595423 23) (l 64730932897 23))) (n 65766236203 23 (n 65456455807 23 (l 65452709887 23) (l 65489881087 16)) (n 68718952447 23 (l 66097169407 1) .empty)))))) (n 103056078847 23 (n 83853030031 23 (n 75637981183 23 (n 75296255263 23 (n 75099156247 23 (n 73253765293 23 (l 73249295323 23) (l 75089412721 23)) (n 75106686463 23 (l 75102199807 1) (l 75296147137 16))) (n 75581198743 23 (n 75373593727 23 (l 75305906167 23) (l 75427643743 23)) (n 75589169983 23 (l 75582658687 16) (l 75630412111 23)))) (n 77294501887 16 (n 75693411337 23 (n 75639554047 23 (l 75639501247 23) (l 75640078207 23)) (n 76226290687 1 (l 75694604287 23) (l 76904136703 23))) (n 78834040573 23 (n 78832934911 1 (l 78823336321 23) (l 78832984063 23)) (n 79456738687 23 (l 78835534111 23) (l 83545688923 23))))) (n 100784824831 16 (n 88146820351 1 (n 87455286031 1 (n 87061517407 23 (l 86696231737 1) (l 87067738111 23)) (n 87836962783 23 (l 87458791807 23) (l 88136648311 4))) (n 97820455423 4 (n 95997231103 23 (l 95997139207 23) (l 97815186943 23)) (n 98175068671 23 (l 98175006751 23) (l 98222182081 23)))) (n 102529240063 23 (n 100931600383 4 (n 100797496831 23 (l 100785192961 23) (l 100913249791 4)) (n 102006530047 23 (l 101882659327 23) (l 102238538473 23))) (n 102693339103 23 (n 102680656423 23 (l 102670779733 23) (l 102680748031 23)) (n 103043468053 23 (l 102741573631 23) .empty))))) (n 130905415873 23 (n 115612728337 23 (n 112869082363 23 (n 103078920187 1 (n 103058112511 4 (l 103057457311 4) (l 103066238971 23)) (n 111409952767 23 (l 111409905631 23) (l 111822145663 23))) (n 113916044287 23 (n 113520355327 23 (l 113357256703 4) (l 113883742207 23)) (n 114334819327 23 (l 114327894271 1) (l 115598023201 23)))) (n 118254206467 23 (n 117801900031 23 (n 115786416127 23 (l 115785945343 23) (l 117793954687 23)) (n 118234284031 4 (l 118231302271 23) (l 118245753601 23))) (n 119185342207 23 (n 119176044607 23 (l 119160942517 23) (l 119185341943 23)) (n 130905387013 23 (l 130904524063 23) .empty)))) (n 150188689333 23 (n 137422045183 4 (n 130996485247 1 (n 130913411071 23 (l 130905419647 23) (l 130929393631 1)) (n 136348565503 23 (l 131732260903 23) (l 137412739231 1))) (n 144807903103 23 (n 143994524503 23 (l 137437872127 23) (l 144011675887 1)) (n 150170803711 16 (l 145026324727 23) (l 150178493791 23)))) (n 151171637251 1 (n 150830645983 23 (n 150599578561 16 (l 150586731793 23) (l 150617940061 23)) (n 151142376127 23 (l 151137237301 23) (l 151165317343 23))) (n 151386678301 23 (n 151280156407 23 (l 151275673831 1) (l 151377412063 23)) (n 152443289623 23 (l 151934205823 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok13 : correct m13=true := by decide +kernel
private def m6 := (n 29788258783 23 m12 m13)
set_option maxRecDepth 100000 in
private theorem ok6 : correct m6=true := correct_node (by decide +kernel) ok12 ok13
private def m14 := (n 410688096127 23 (n 236453705287 23 (n 201595027327 23 (n 191994527743 23 (n 157655198047 23 (n 153995499127 23 (n 152470173187 16 (l 152452581373 23) (l 153989602807 23)) (n 157646738047 16 (l 157639179013 23) (l 157647932887 16))) (n 174757758463 23 (n 157671072991 23 (l 157665869821 23) (l 158913486847 23)) (n 176294832127 23 (l 174917616127 23) (l 190514744191 23)))) (n 195634901767 16 (n 195371203843 23 (n 192023365873 4 (l 192014091391 23) (l 195340075207 23)) (n 195634133983 23 (l 195629874463 4) (l 195634868413 23))) (n 200284876543 23 (n 196087906303 23 (l 196050157543 23) (l 199985248237 16)) (n 201561088543 23 (l 201536676127 23) (l 201569265151 4))))) (n 206132150143 23 (n 205361410783 23 (n 203763363871 23 (n 201861922687 1 (l 201861660673 23) (l 203481841663 23)) (n 205359945631 23 (l 204501909511 23) (l 205360823167 23))) (n 205621428223 23 (n 205368334111 16 (l 205367803903 23) (l 205487273983 23)) (n 206114652481 23 (l 206091064351 23) (l 206116487167 23)))) (n 227850305623 23 (n 223153316863 23 (n 206158036927 23 (l 206157807103 23) (l 222054135943 23)) (n 223644483583 4 (l 223607066911 23) (l 227822927587 1))) (n 233396240383 4 (n 228655788541 4 (l 227850555391 23) (l 233065574311 23)) (n 235594374493 23 (l 235594176511 23) .empty))))) (n 302559447457 23 (n 272696870911 23 (n 261456134143 23 (n 238331878111 23 (n 237821100031 23 (l 236491507711 23) (l 238320370033 23)) (n 261455386111 23 (l 259812519997 1) (l 261455619871 23))) (n 261858787327 23 (n 261810839551 23 (l 261809672407 23) (l 261858787261 23)) (n 261992970751 23 (l 261951636511 4) (l 272695050493 4)))) (n 290499038107 23 (n 274842779647 23 (n 274825478461 23 (l 272729643007 23) (l 274842255487 23)) (n 288203606527 23 (l 274842779713 23) (l 290498427391 23))) (n 301494960127 23 (n 301232846983 23 (l 301181079007 16) (l 301235929087 23)) (n 302504880133 23 (l 301633961983 23) .empty)))) (n 352546734103 23 (n 315293345287 23 (n 302774221663 23 (n 302773005823 23 (l 302745518143 23) (l 302773010431 23)) (n 315274098967 23 (l 315255732223 23) (l 315286805887 23))) (n 349779525631 4 (n 315343950463 23 (l 315336163327 16) (l 349515504913 23)) (n 349825644031 23 (l 349798065151 16) (l 351347850967 23)))) (n 403726131583 23 (n 400572021307 23 (n 392724246721 23 (l 384004347007 23) (l 400040059423 23)) (n 403119870463 23 (l 403119762337 23) (l 403653001183 4))) (n 410168594431 23 (n 407529857023 4 (l 407526735871 23) (l 408756972031 23)) (n 410686523461 23 (l 410664593407 23) .empty)))))) (n 769204319167 23 (n 523619594527 16 (n 451869169417 23 (n 412224585727 23 (n 412172692831 23 (n 410738229247 16 (l 410736406273 23) (l 410770222591 23)) (n 412199034943 23 (l 412174003231 23) (l 412224315127 23))) (n 443794522111 23 (n 412316045311 23 (l 412249747423 23) (l 426011201023 23)) (n 447214509151 23 (l 444108283903 4) (l 447884170303 23)))) (n 463145664511 23 (n 455662650367 23 (n 453748135681 23 (l 452090900383 23) (l 455608844863 23)) (n 457311617023 23 (l 457311256663 23) (l 462472577023 23))) (n 476656959487 23 (n 472937136127 23 (l 472925209087 23) (l 476596955521 23)) (n 519623950081 23 (l 518793463807 23) (l 523619045503 23))))) (n 604686641287 23 (n 580960796671 23 (n 526840502527 16 (n 523651047937 23 (l 523621670911 23) (l 523653644287 16)) (n 549686607871 23 (l 526920679423 23) (l 576406058911 23))) (n 602471473663 23 (n 600817582207 1 (l 580996358401 16) (l 602361870751 16)) (n 604683886207 23 (l 604649725951 1) (l 604686262783 23)))) (n 635576958901 23 (n 609883610851 23 (n 605466411007 23 (l 605119436443 23) (l 607732187143 23)) (n 630586636447 23 (l 616009033183 23) (l 630663675871 4))) (n 699126255103 23 (n 635655159511 23 (l 635650310143 23) (l 696579632053 23)) (n 768187301887 16 (l 705179942911 23) .empty))))) (n 932375168041 23 (n 821375668033 4 (n 807452803063 4 (n 806281527313 23 (n 800080118911 23 (l 799933766143 23) (l 806239728913 4)) (n 807306002431 23 (l 806379978751 23) (l 807447679231 23))) (n 818007638047 23 (n 817117528063 23 (l 815028498463 23) (l 817520180863 23)) (n 821320799743 23 (l 818008162303 23) (l 821329162333 23)))) (n 894577159303 23 (n 824314984447 1 (n 821546712703 23 (l 821473336447 1) (l 821843661061 23)) (n 824459658487 23 (l 824348508163 23) (l 824464900087 23))) (n 911326608271 23 (n 895768346623 23 (l 895767953407 16) (l 911162066623 23)) (n 924840392341 4 (l 914640748543 23) .empty)))) (n 1099503239167 23 (n 1047307026463 4 (n 953298190303 23 (n 948509447167 23 (l 933617303551 23) (l 953197686943 23)) (n 1045755433087 23 (l 953412763777 23) (l 1047243358207 16))) (n 1053968208001 23 (n 1047930470527 23 (l 1047435149311 23) (l 1053680453863 4)) (n 1099376361463 4 (l 1099374264577 23) (l 1099500093463 23)))) (n 1219768312831 23 (n 1204943716351 23 (n 1204730857471 23 (l 1161998364223 23) (l 1204894492807 23)) (n 1211113668607 23 (l 1210240212991 1) (l 1219761373183 23))) (n 1261241509207 16 (n 1232018849791 23 (l 1230257782783 23) (l 1261147204903 23)) (n 1271153917951 23 (l 1271077497343 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok14 : correct m14=true := by decide +kernel
private def m15 := (n 6571518261247 23 (n 2421750227893 23 (n 1807012311421 23 (n 1640672812291 23 (n 1614706934017 23 (n 1602289155967 23 (n 1599894126463 23 (l 1558339890433 23) (l 1600152141823 23)) (n 1612488708223 23 (l 1602291236863 23) (l 1612760219647 23))) (n 1614905606143 23 (n 1614710554111 23 (l 1614708260863 4) (l 1614900985861 23)) (n 1634831416831 23 (l 1630123589377 23) (l 1635040231423 23)))) (n 1648697065471 16 (n 1642959192031 1 (n 1642946649181 23 (l 1642891968511 23) (l 1642955014111 1)) (n 1648629968767 23 (l 1648627872127 23) (l 1648686577861 23))) (n 1782555877093 23 (n 1648986424831 23 (l 1648898342911 16) (l 1649262722983 23)) (n 1788856523281 23 (l 1785227681791 23) (l 1789155868663 4))))) (n 2094720068113 23 (n 1899671584471 1 (n 1849828450303 23 (n 1822639223263 23 (l 1820126609407 23) (l 1829246308327 23)) (n 1884452439223 23 (l 1882198434223 23) (l 1899671565823 23))) (n 1906830737407 23 (n 1906577506303 23 (l 1906572051541 4) (l 1906596380671 1)) (n 2094486192223 23 (l 2091509817601 23) (l 2094486714367 23)))) (n 2418303670693 23 (n 2199006445567 23 (n 2095860941311 23 (l 2094854316031 1) (l 2198746432261 16)) (n 2323990088527 23 (l 2295611654143 4) (l 2398266589183 4))) (n 2420480425471 23 (n 2420039303167 23 (l 2418647711833 23) (l 2420186775583 23)) (n 2420482500607 16 (l 2420480425981 23) .empty))))) (n 4176156047467 23 (n 3224983568383 23 (n 2798569152991 23 (n 2439094658047 16 (n 2430636638743 23 (l 2422189018441 23) (l 2430942658567 23)) (n 2463785025661 23 (l 2439536771071 23) (l 2542601197951 23))) (n 3130158674113 4 (n 2820718198783 23 (l 2820713342977 23) (l 2820719771647 23)) (n 3204578312191 23 (l 3141602209663 23) (l 3224977224991 23)))) (n 3297838584841 4 (n 3281348559871 23 (n 3229786570783 23 (l 3225123620863 23) (l 3270080724991 1)) (n 3285759130111 23 (l 3285382840351 1) (l 3285918384061 4))) (n 3583071813631 23 (n 3565116981247 23 (l 3297972849151 23) (l 3565118554111 23)) (n 3813192625663 23 (l 3645305314411 23) .empty)))) (n 5045309406967 23 (n 4818897264127 23 (n 4191721820161 23 (n 4188973367167 23 (l 4183027597183 23) (l 4189728610303 23)) (n 4397207655391 23 (l 4363147845631 16) (l 4647691652881 23))) (n 4861880680471 1 (n 4837493178367 23 (l 4819577610751 23) (l 4861864581631 23)) (n 4879045541983 23 (l 4878480277471 16) (l 5044692476287 23)))) (n 6451039797247 16 (n 6145498413601 23 (n 5597138306047 23 (l 5085202481077 23) (l 5641434627967 23)) (n 6399576768511 23 (l 6283332222847 23) (l 6450247245823 23))) (n 6562659958783 23 (n 6459603943447 23 (l 6459581421823 23) (l 6459622424503 23)) (n 6570633494527 23 (l 6562691249167 23) .empty)))))) (n 30506045407231 23 (n 14447242542463 23 (n 9639549724807 23 (n 8366055225343 23 (n 7457774501887 23 (n 6595579742977 1 (l 6594519875071 23) (l 7290631414783 23)) (n 7626385522687 23 (l 7598686337887 23) (l 8314016497663 23))) (n 8795010891703 23 (n 8727304620031 23 (l 8378920351231 23) (l 8794949820703 23)) (n 9295949721151 4 (l 8796067856383 23) (l 9638906814463 23)))) (n 10090621960063 23 (n 9688756073767 23 (n 9681661591423 4 (l 9647838721831 4) (l 9681921701887 16)) (n 9723778138111 23 (l 9688775130247 23) (l 10090618806271 23))) (n 10170462551551 16 (n 10090757226463 23 (l 10090757193343 23) (l 10169153758537 23)) (n 13143623335903 23 (l 13143036520447 23) (l 13921482564481 23))))) (n 19516165718143 23 (n 16756900634623 4 (n 14937866868607 23 (n 14580667311103 23 (l 14561000357887 23) (l 14918032022197 1)) (n 15254529515551 23 (l 15133459973887 23) (l 16704624189871 23))) (n 19444017403903 23 (n 16758962388991 4 (l 16756916617087 23) (l 18496825156297 23)) (n 19447578345343 23 (l 19447540109377 23) (l 19447611907231 16)))) (n 26378078716063 23 (n 22388553496831 4 (n 20181514452991 23 (l 20181237627871 23) (l 20337240571903 23)) (n 26287246671871 23 (l 25838523240703 23) (l 26287347072487 23))) (n 26383967320063 23 (n 26382708629593 23 (l 26379153047551 23) (l 26382876803071 23)) (n 28626493898623 4 (l 28626488373247 23) .empty))))) (n 105145093849087 23 (n 52574694146047 23 (n 38727686815711 23 (n 34909394288767 23 (n 33466385170303 23 (l 33464237686783 23) (l 34905199476481 23)) (n 35184036545023 23 (l 35177828993023 23) (l 35184094183423 23))) (n 45131477547007 16 (n 39032551094527 23 (l 38727720040447 23) (l 40362466869247 23)) (n 52501279669507 23 (l 51608318640127 23) (l 52574560452607 23)))) (n 70368206127103 23 (n 67035581087743 4 (n 58535891169967 23 (l 52764746973151 23) (l 67035580596223 23)) (n 70359751589887 16 (l 69818436895231 23) (l 70367987107381 23))) (n 81363700416511 23 (n 77790313447423 23 (l 70368542818303 23) (l 81363239698357 23)) (n 98327974579231 23 (l 81363860417407 23) .empty)))) (n 312203847843847 23 (n 210288584097793 23 (n 134071699049503 23 (n 105531641429503 23 (l 105529286374783 23) (l 134070675439621 23)) (n 140711445970951 23 (l 134071699111927 23) (l 154910747262847 23))) (n 229011951043471 23 (n 211058987892607 23 (l 210298778550271 16) (l 211063014422527 23)) (n 281474439839743 23 (l 268143398156287 23) (l 309821494525951 23)))) (n 826831670336383 23 (n 536286796447231 23 (n 420580343939071 23 (l 412866616229887 23) (l 536286796316671 23)) (n 722103640752127 23 (l 562879086460927 23) (l 825733098242047 23))) (n 1125891048464383 23 (n 1125761394137983 23 (l 844253131440127 16) (l 1125762467889151 23)) (n 3364780425347071 23 (l 1653662234968063 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok15 : correct m15=true := by decide +kernel
private def m7 := (n 1536118882303 23 m14 m15)
set_option maxRecDepth 100000 in
private theorem ok7 : correct m7=true := correct_node (by decide +kernel) ok14 ok15
private def m3 := (n 152452508671 1 m6 m7)
set_option maxRecDepth 100000 in
private theorem ok3 : correct m3=true := correct_node (by decide +kernel) ok6 ok7
private def m1 := (n 7447641847 1 m2 m3)
set_option maxRecDepth 100000 in
private theorem ok1 : correct m1=true := correct_node (by decide +kernel) ok2 ok3
def table := m1
theorem certified : correct table=true := ok1
end OMA.ElevenResidual283Memo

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

/-! For the first of the three configurations in PR 63908, the normalized
balance itself forces one of two prime forests. Either exhaustive exclusion
applies before imposing the terminal's additional congruence constraints. -/
namespace OMA.ElevenFirstResidual
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenGuidedFullChunks

def parts (singles : Bool) : List Nat := if singles then [1,1] else [2]
def origin (singles : Bool) : Node := ⟨[37,47,61,71,127],parts singles,2212417675359,42,128⟩

/-- A total cost of two has exactly two partitions. -/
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

private theorem impossible
    (one : Closed true (80,origin false))
    (two : Closed true (80,origin true))
    {p : ℕ} {S : Finset ℕ} (pp : p.Prime) (large : 53≤p)
    (pr : ∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661} : Finset ℕ))
    (bal : ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r))
    (no257 : ∀r∈S,¬257∣r+1) (total : ∑r∈S,cost r=2) : False := by
  have dvd : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    change (256+1:Nat)∣256^p+1
    simpa only [one_pow] using (pp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 256 1
  have natbal : (2^(8*p)+1)*2^42*(∏r∈S,(r+1)) =
      2^(8*p+1)*2212417675359*(∏r∈S,r) := by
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
  have closed : Closed true (80,origin b) := by cases b <;> assumption
  exact close closed (8*p) S (by omega) real

theorem terminal
    (one : Closed true (80,origin false))
    (two : Closed true (80,origin true)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  refine ⟨0,?_⟩
  intro p S
  dsimp only
  rintro ⟨pp,large,_,pr,bal,unused,total,_⟩ _ _ _ _
  exact (impossible one two pp large pr bal (fun r h=>(unused r h).2.2) total).elim

theorem branch
    (one : Closed true (80,origin false))
    (two : Closed true (80,origin true)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1.H2 := by
  refine ⟨0,?_⟩
  intro p S
  dsimp only
  intro pp large _ pr bal unused total _
  exact (impossible one two pp large pr bal (fun r h=>(unused r h).2.2) total).elim

end OMA.ElevenFirstResidual


/- Each prefix-code symbol gives the child count and scan scale of a node.
Six exceptional cuts retain their explicit prices. References name earlier,
individually certified subtrees. The kernel checks every decoded tree. -/
