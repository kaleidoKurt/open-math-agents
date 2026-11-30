import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1

namespace LTSPair73

/-! Complete the minimum-73 case of CBaquero’s reduction 82796 using the certified dyadic forest of PR 67114. -/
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

/-! Checked dyadic rows used in the minimum-73 branch after 23 and 31.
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

def rr32 : Cache := (r 1151 65844 (r 279 2233383257254 (r 73 33693751 (r 23 4503599627637811 (r 3 1182898045368293013445 (l 1 147573952727157844936) (l 9 590296373308795921092)) (r 31 9018744664369329 (l 27 26405460069808) (l 69 8831032274095))) (r 137 16777504 (r 93 35194088269352 (l 81 8732674587) (l 127 2147483699)) (r 207 210010403 (l 191 40) (l 219 8238)))) (r 733 33554478 (r 573 1053213 (r 381 8732713384 (l 367 2147485860) (l 383 17592190517542)) (r 657 4501129988136 (l 621 805437980) (l 713 16847136))) (r 1101 2097691 (r 821 268505124 (l 743 268453149) (l 991 131625)) (r 1143 137472771110 (l 1103 41) (l 1149 277562263713))))) (r 3309 134266913 (r 2139 67127324 (r 1531 2281842847 (r 1487 275956105248 (l 1471 524333) (l 1523 1074790694)) (r 1719 8590098972 (l 1679 292124902443) (l 1971 4305457954))) (r 2851 666 (r 2207 86973154342 (l 2199 8405155) (l 2263 35)) (r 2973 536891428 (l 2921 65574) (l 3061 549755814057)))) (r 4461 524318 (r 3967 8423593 (r 3453 70061916196 (l 3429 138512843428) (l 3937 524453)) (r 4397 268436506 (l 4393 131097) (l 4413 805307435))) (r 4603 44 (r 4569 560493396645 (l 4463 69794533670) (l 4593 34619669)) (r 5921 28 (l 5037 73014477097) .nil)))))
def rr33 : Cache := (r 13707 298500754467 (r 9183 20511 (r 7933 8748 (r 6621 33431 (r 6143 17592187371815 (l 6121 11544905785512) (l 6597 69122916641)) (r 7873 131622 (l 6789 135004824) (l 7927 2281701414))) (r 8809 33687573 (r 8553 268435734 (l 8191 149533581387948) (l 8763 269681949)) (r 8919 154618831008 (l 8831 68736258340) (l 9137 4461590)))) (r 11901 537002150 (r 10287 266258 (r 9343 2097195 (l 9271 137441051300) (l 9927 36507224224)) (r 11743 536870946 (l 11377 26) (l 11811 268472353))) (r 13239 8796093022250 (r 12241 42478237 (l 11903 4294983712) (l 13179 133265)) (r 13383 4299358237 (l 13241 4376) (l 13389 17180287135))))) (r 19863 68305173 (r 17837 16671 (r 13943 17044508 (r 13779 14 (l 13751 16777245) (l 13809 34506910)) (r 16381 9570149208293434 (l 15111 100633) (l 17763 67112984))) (r 18363 33824795 (r 18273 18259969313 (l 17851 8390689) (l 18287 17055781)) (r 18541 8839590617130 (l 18429 100671649) (l 19853 4194588)))) (r 23781 4124 (r 22793 4211739 (r 21023 16781344 (l 20147 1049) (l 22723 536870937)) (r 23619 137443803295 (l 22807 524435) (l 23773 139285))) (r 24571 2199560128687 (r 23801 1048864 (l 23799 526881) (l 24481 2654238)) (r 26289 537264151 (l 24573 4399124447783) .nil)))))
def rr16 : Cache := (r 6091 34930296867 rr32 rr33)
def rr34 : Cache := (r 45613 33554460 (r 35311 2717 (r 27813 2097184 (r 26791 33554458 (r 26493 75537 (l 26473 131104) (l 26757 8388635)) (r 27549 1073758750 (l 26863 131109) (l 27617 268439576))) (r 34193 17040411 (r 28029 2147493928 (l 27959 16411) (l 28031 68720594976)) (r 35051 268435481 (l 35029 34930163742) (l 35229 44041367)))) (r 36723 67174678 (r 35681 16781344 (r 35327 285 (l 35323 8227) (l 35433 4260639)) (r 35709 4202522 (l 35703 67109155) (l 36551 4377))) (r 41427 4304947485 (r 39717 76631457 (l 36857 85916451873) (l 41121 530579)) (r 45333 1123346 (l 41829 2097171) (l 45601 8589942815))))) (r 60443 4362354970 (r 53509 8398878 (r 48991 134250526 (r 47237 1131541 (l 45631 8396833) (l 48767 4294971431)) (r 49143 1152925904263971383 (l 49141 2717919272) (l 52049 22))) (r 54861 8590004895 (r 53553 604243226 (l 53511 135311769) (l 54819 19328147996)) (r 55623 416611835938 (l 55287 4294968480) (l 59559 132119)))) (r 70403 20508 (r 63487 45 (r 63069 4194321 (l 62983 29) (l 63463 41)) (r 70097 1130520 (l 68379 172501016) (l 70351 33562647))) (r 70857 4362076186 (r 70607 88097054 (l 70457 66581) (l 70621 36541343902)) (r 71347 32800 (l 71343 301990427) .nil)))))
def rr35 : Cache := (r 105981 14 (r 84087 8800409487398 (r 74167 134742050 (r 73153 26 (r 72343 2228257 (l 71403 90903) (l 73091 278)) (r 73719 524838 (l 73713 4398317449258) (l 73727 1073758249))) (r 80519 16413 (r 79419 142623263 (l 79411 134220313) (l 79451 268435478)) (r 83439 2684355612 (l 80589 1077963802) (l 84023 16777247)))) (r 97927 134250521 (r 94207 35 (r 90551 16781592 (l 84093 268513817) (l 91241 28)) (r 95203 131604 (l 94891 33687580) (l 95231 29))) (r 105869 32 (r 102579 75497620 (l 98047 26) (l 105087 12583064)) (r 105969 262170 (l 105933 33558553) .nil)))) (r 136803 29 (r 109721 69667 (r 107109 29 (r 107021 1048852 (l 105983 69917) (l 107043 2118166)) (r 107383 30 (l 107127 142905368) (l 109653 2107152))) (r 111763 23 (r 110573 1049882 (l 110169 8723) (l 111179 27)) (r 126943 2236451 (l 125857 8388633) (l 131071 570460203)))) (r 141307 551911718948 (r 140093 262173 (r 136893 4194320 (l 136839 142754325) (l 140081 68719476769)) (r 141241 558345781410 (l 140207 16664) (l 141289 524444))) (r 146177 289489181 (r 142693 23 (l 141311 16842786) (l 142811 4294967322)) (r 146203 131100 (l 146191 148) .nil)))))
def rr17 : Cache := (r 71397 75532320 rr34 rr35)
def rr8 : Cache := (r 26387 16408 rr16 rr17)
def rr36 : Cache := (r 213233 71303194 (r 188949 12715026 (r 164457 4264218 (r 149503 536870952 (r 147423 550 (l 146973 16660) (l 147429 36028797018996790)) (r 160527 1073777816 (l 156147 1316879) (l 161111 268501274))) (r 186817 8390692 (r 166869 4195488 (l 164583 16) (l 182459 67108887)) (r 188821 8388630 (l 188393 268435489) (l 188849 16409)))) (r 190461 16846874 (r 190271 4294971419 (r 189751 557716 (l 189281 268435478) (l 190207 34837)) (r 190391 16777241 (l 190389 312056348833) (l 190433 1048861))) (r 196583 1074005021 (r 195071 268439585 (l 194911 8798240514085) (l 195967 23)) (r 211821 34089242 (l 205137 65555) (l 211863 67182614))))) (r 241557 2328 (r 219841 537395739 (r 214209 796181 (r 214043 15 (l 214041 589842) (l 214191 302055449)) (r 217029 1045 (l 214889 263201) (l 219311 269484057))) (r 221181 8623489062 (r 221139 33825309 (l 220391 4581228572) (l 221157 17196711966)) (r 223087 8421403 (l 222501 134777753) (l 223453 8218)))) (r 253951 2759524886693 (r 252069 4196887 (r 241771 547488410 (l 241767 2072) (l 250317 16779544)) (r 252279 40983 (l 252261 155) (l 253921 536870940))) (r 280289 262166 (r 271653 266510 (l 262111 137573171367) (l 273723 271891)) (r 280961 69653 (l 280739 26) .nil)))))
def rr37 : Cache := (r 380777 1073746207 (r 315261 33559191 (r 289633 32 (r 282621 137710017183 (r 282487 167 (l 282481 33554970) (l 282577 25)) (r 287401 134217880 (l 285631 545792671) (l 289591 2147491867))) (r 292601 24 (r 292367 4113 (l 292363 31) (l 292421 273)) (r 294911 35 (l 294141 657424) (l 307737 16778387)))) (r 333537 16 (r 317907 134484120 (r 317663 83886369 (l 317607 262166) (l 317799 131607)) (r 322149 524445 (l 317949 263191) (l 322351 146))) (r 364687 153 (r 336019 10737549340 (l 333737 1300) (l 362203 22)) (r 377571 2269204 (l 376763 1074003996) .nil)))) (r 426443 67108886 (r 420279 27796 (r 393213 68769873952 (r 391711 8519832 (l 380829 8219) (l 393143 1116691496996)) (r 410679 8719 (l 410251 26) (l 420243 20499))) (r 423867 270 (r 422417 4117 (l 420601 33562647) (l 423723 604050457)) (r 423931 142606364 (l 423921 2069) (l 423933 26)))) (r 438887 23 (r 438531 630804 (r 428083 19 (l 428079 524306) (l 429823 544)) (r 438609 67371028 (l 438551 21) (l 438623 4264214))) (r 442269 524965 (r 440833 28 (l 438903 35717655) (l 441887 67388437)) (r 442291 8423447 (l 442287 86177) .nil)))))
def rr18 : Cache := (r 282427 2077 rr36 rr37)
def rr38 : Cache := (r 571383 805322775 (r 560451 527006 (r 500607 4227088 (r 448509 536920091 (r 446833 8592031773 (l 445001 4376) (l 448439 4456473)) (r 483541 2097171 (l 483529 2097172) (l 483551 1048597))) (r 524221 8623489064 (r 507811 34393294879 (l 503809 2078) (l 507901 33554466)) (r 547087 22 (l 524287 34359740582) (l 547377 622614)))) (r 565247 17039391 (r 565133 1099532600354 (r 562943 17040658 (l 560827 8388630) (l 564973 29)) (r 565183 33562645 (l 565179 180925521951) (l 565241 1048603))) (r 571167 2148106399 (r 566847 1050638 (l 566801 282) (l 570813 536887320)) (r 571231 2097180 (l 571173 24853) (l 571261 43083932191))))) (r 635463 71372823 (r 584733 17104919 (r 579109 33435 (r 574801 8388755 (l 574729 2189951136) (l 578671 8345)) (r 584651 285 (l 584581 134217756) (l 584707 31))) (r 589711 32917 (r 587711 27 (l 585213 536875031) (l 587901 8430357)) (r 589751 65561 (l 589749 18457) (l 597943 34)))) (r 663417 71303192 (r 644667 529557 (r 639699 2097173 (l 635589 146934293) (l 644297 67109141)) (r 644713 131094 (l 644701 8528018) (l 651087 21054866))) (r 724671 403710230 (r 667503 553648407 (l 663543 1073877016) (l 672767 1073742113)) (r 729373 29 (l 726403 22) .nil)))))
def rr39 : Cache := (r 879173 65555 (r 820663 20 (r 761853 67118365 (r 761623 8219 (r 761087 335614238 (l 755903 65552) (l 761567 4124)) (r 761731 33587224 (l 761701 22) (l 761763 21))) (r 783487 29 (r 780287 16793630 (l 780161 4378) (l 783421 33554963)) (r 786333 270540826 (l 786271 2156003361) (l 786431 40)))) (r 847711 8423449 (r 847281 537921559 (r 832753 23 (l 821169 33810) (l 843683 268452119)) (r 847443 21 (l 847283 67125274) (l 847461 536903831))) (r 857239 8421526 (r 847871 268435478 (l 847863 2172442) (l 856893 74772)) (r 868899 2147794970 (l 868773 838995994) .nil)))) (r 1048447 8913064 (r 896927 67109154 (r 884733 100664351 (r 884537 67109143 (l 880127 4194583) (l 884591 1048596)) (r 892351 8217 (l 890003 70679) (l 893593 23))) (r 1007491 137573179424 (r 1000611 4110 (l 966447 12584979) (l 1001211 12)) (r 1015423 543 (l 1008057 1064979) (l 1040257 8388637)))) (r 1130289 2068 (r 1121641 547397786 (r 1094061 8471 (l 1048573 537002026) (l 1120901 285216794)) (r 1129951 8724283931 (l 1122223 20) (l 1130243 20))) (r 1142333 17180132380 (r 1141631 29 (l 1132713 4325394) (l 1142331 19)) (r 1142783 263192 (l 1142487 17042457) .nil)))))
def rr19 : Cache := (r 730111 34849 rr38 rr39)
def rr9 : Cache := (r 444643 23 rr18 rr19)
def rr4 : Cache := (r 146301 33687704 rr8 rr9)
def rr40 : Cache := (r 1460201 65561 (r 1271793 4628 (r 1179429 2199023779875 (r 1175133 34684950 (r 1157341 30 (l 1149601 131605) (l 1158217 24)) (r 1179383 4117 (l 1178623 570425385) (l 1179421 2197))) (r 1260729 18 (r 1186561 2693267489 (l 1179639 1073741854) (l 1195813 536879135)) (r 1271169 34839 (l 1260837 17058066) (l 1271763 8973)))) (r 1333929 4227093 (r 1289469 8657995295 (r 1289401 146 (l 1271799 296984) (l 1289423 70674)) (r 1302173 1048594 (l 1302101 4117) (l 1326807 12583064))) (r 1335023 19 (r 1334951 23 (l 1334947 2065) (l 1335003 4198931)) (r 1345471 41943062 (l 1345317 1041) (l 1345527 9519509))))) (r 1689301 167772184 (r 1566847 24 (r 1523371 33595411 (r 1521983 5244179 (l 1511681 4116) (l 1523107 28)) (r 1523703 268772891 (l 1523433 16786962) (l 1564481 268435480))) (r 1572663 4630511645 (r 1572511 10272 (l 1568767 8390681) (l 1572607 524328)) (r 1663889 1042 (l 1572861 2181202078) (l 1681353 4259867)))) (r 1712287 134217881 (r 1695721 526999 (r 1694919 4194329 (l 1694207 278559) (l 1695399 688271418913)) (r 1695741 20 (l 1695723 33554451) (l 1705841 1048600))) (r 1713783 537002010 (r 1713501 536873498 (l 1712439 33557523) (l 1713519 14)) (r 1737473 21 (l 1737327 8388631) .nil)))))
def rr41 : Cache := (r 2251771 8391193 (r 1793829 4194967 (r 1769111 21 (r 1755639 32790 (r 1754199 22 (l 1754121 50401558) (l 1754491 131093)) (r 1762949 4194325 (l 1758727 26) (l 1767487 25))) (r 1780003 8210 (r 1769247 262168 (l 1769167 526359) (l 1769253 67108885)) (r 1784513 1090519067 (l 1780007 268697624) (l 1793683 2199023387174)))) (r 2031103 541 (r 1934167 2064 (r 1932529 8391191 (l 1793983 537) (l 1934001 141330)) (r 2018301 8389016 (l 2016551 4117) (l 2029567 2082))) (r 2190333 67112988 (r 2096893 33 (l 2080387 526368) (l 2188119 303252)) (r 2243713 131613 (l 2242913 268435479) .nil)))) (r 2339263 35660307 (r 2284701 566162 (r 2260967 327703 (r 2259871 2149580826 (l 2259847 28) (l 2259967 25)) (r 2283261 65561 (l 2265299 16404) (l 2283583 8216))) (r 2285537 4122 (r 2285047 524310 (l 2284703 4195350) (l 2285103 262158)) (r 2299177 134744087 (l 2285559 671883288) (l 2338603 17)))) (r 2359293 1123097 (r 2358813 2102293 (r 2340483 4268307 (l 2339327 16) (l 2340861 570458391)) (r 2358911 18 (l 2358841 2097687) (l 2358999 1082920088))) (r 2542329 38535699 (r 2531049 163987 (l 2373247 159) (l 2541843 132117)) (r 2543589 524307 (l 2542383 2097173) .nil)))))
def rr20 : Cache := (r 1753743 2113559 rr40 rr41)
def rr42 : Cache := (r 3047423 24 (r 2690783 1073741852 (r 2606697 134218776 (r 2578847 349203 (r 2577703 18 (l 2577187 19) (l 2578579 2068)) (r 2604713 1064981 (l 2578943 1042) (l 2606319 2097304))) (r 2670009 4229268 (r 2669903 23 (l 2654199 8207) (l 2669921 20)) (r 2690561 16777491 (l 2670011 1114128) (l 2690781 2622099)))) (r 3022473 23 (r 2920417 134217753 (r 2691067 526362 (l 2691053 4362076443) (l 2919689 16400)) (r 3006097 2071 (l 2991103 131614) (l 3014633 65821))) (r 3044347 34844 (r 3033451 17 (l 3022727 4195347) (l 3036041 1114132)) (r 3047167 134219797 (l 3046269 23) (l 3047411 268435483))))) (r 3362669 262167 (r 3145327 32794 (r 3121087 26 (r 3120643 32 (l 3120517 154) (l 3120771 1704468)) (r 3135487 2074 (l 3128771 25) (l 3137153 68227095))) (r 3282183 18 (r 3145719 655526 (l 3145341 151003296) (l 3145721 4123)) (r 3331063 26 (l 3329749 33557014) (l 3362071 25)))) (r 3424573 8220 (r 3389853 147732 (r 3373999 131094 (l 3362703 66580) (l 3374731 34359738398)) (r 3391441 133144 (l 3390867 1310735) (l 3411601 25))) (r 3428881 8388630 (r 3424893 541336091 (l 3424703 262161) (l 3426999 134227094)) (r 3438569 16414 (l 3438223 131095) .nil)))))
def rr43 : Cache := (r 4484497 524309 (r 3587711 28 (r 3538917 299287 (r 3523211 1048596 (r 3511103 4194580 (l 3474651 276) (l 3520511 65814)) (r 3538151 283 (l 3535869 147488) (l 3538287 309237909537))) (r 3587293 22 (r 3559937 67110165 (l 3559683 33554459) (l 3559991 65566)) (r 3587657 266265 (l 3587439 2097174) (l 3587707 8390685)))) (r 4063201 152 (r 4005009 2063 (r 4001787 148 (l 3868407 1073774620) (l 4004853 24849)) (r 4036413 262156 (l 4035951 34960) (l 4036581 131084))) (r 4376237 17431 (r 4342511 4111 (l 4194271 2097696) (l 4376233 18)) (r 4483607 1094713372 (l 4482953 70674) .nil)))) (r 4634551 41977895 (r 4531487 22 (r 4486693 21 (r 4486529 16399 (l 4486021 33554455) (l 4486633 23)) (r 4521343 131101 (l 4502819 262165) (l 4521409 527))) (r 4571109 23 (r 4569321 276 (l 4566271 10774) (l 4570087 2068)) (r 4632799 31 (l 4597759 41105) (l 4632871 169869974)))) (r 4717989 1216482456 (r 4681727 5243934 (r 4680839 262166 (l 4634593 20) (l 4681471 8600453157)) (r 4717631 25 (l 4717533 33566750) (l 4717821 557207))) (r 5044059 138674714 (r 4718583 33555994 (l 4717997 262173) (l 4746493 8218)) (r 5087163 19 (l 5084757 20974871) .nil)))))
def rr21 : Cache := (r 3438583 25 rr42 rr43)
def rr10 : Cache := (r 2557117 145 rr20 rr21)
def rr44 : Cache := (r 6240907 8388639 (r 5814889 2710 (r 5381049 8592031903 (r 5211981 270008726 (r 5136861 36881 (l 5087223 18) (l 5154311 1048599)) (r 5340009 270350 (l 5339791 17) (l 5340021 273))) (r 5382107 29 (r 5381949 131089 (l 5381487 1314837) (l 5382071 16777238)) (r 5795263 131095 (l 5791327 8390808) (l 5810491 34086932)))) (r 6028553 24 (r 5840767 29 (r 5835457 19 (l 5835007 28) (l 5836927 32784)) (r 5978143 8223 (l 5840873 16408) (l 6004003 23))) (r 6087713 262167 (r 6042241 134250650 (l 6041741 15) (l 6065911 10485781)) (r 6090751 23 (l 6088701 8986775) (l 6093309 2156535834))))) (r 6782953 27 (r 6565073 20505 (r 6290047 178 (r 6241161 2164294297 (l 6241033 26) (l 6267367 2066)) (r 6290681 4294967323 (l 6290679 1073905818) (l 6291437 16846882))) (r 6778271 1048595 (r 6731139 1554 (l 6660593 263183) (l 6775729 150)) (r 6782903 65563 (l 6782901 524820) (l 6782911 524310)))) (r 7016831 4110 (r 6853997 1052946 (r 6849151 23 (l 6848419 2071) (l 6849783 4194577)) (r 6877111 33587737 (l 6855141 32784) (l 7016483 20988179))) (r 7047193 19 (r 7022143 16 (l 7021449 16401) (l 7022583 33554453)) (r 7070593 536879640 (l 7070207 16405) .nil)))))
def rr45 : Cache := (r 9123977 23 (r 8967089 4211730 (r 8062849 8421914 (r 7119743 4194582 (r 7077879 2583 (l 7076997 4370) (l 7119741 537399319)) (r 7157431 8208 (l 7120031 268435479) (l 8059801 27))) (r 8123383 26 (r 8073201 1182096 (l 8072349 8390167) (l 8117281 8388631)) (r 8126401 147 (l 8125441 26) (l 8126431 182580152992)))) (r 9039607 25 (r 9034673 281 (r 8973309 4195349 (l 8968867 524310) (l 8973311 1048592)) (r 9037663 22 (l 9036353 4113) (l 9039487 19))) (r 9043899 296977 (r 9042289 18 (l 9042127 8421398) (l 9043871 4123)) (r 9067419 136347669 (l 9043967 65562) .nil)))) (r 9427841 32 (r 9355789 19 (r 9142241 16777236 (r 9133041 406 (l 9130883 72355860) (l 9138807 16797970)) (r 9265741 2621976 (l 9196807 2061) (l 9266839 8210))) (r 9362313 2367506 (r 9361551 2105367 (l 9357281 269484311) (l 9361929 540690)) (r 9363329 67108885 (l 9363261 1114644) (l 9363443 4194320)))) (r 9437171 65559 (r 9435981 65554 (r 9435641 21 (l 9435263 1078218777) (l 9435977 16666)) (r 9437157 4194464 (l 9436023 37749786) (l 9437163 67125529))) (r 10169559 4202515 (r 9568183 27 (l 9492991 538968093) (l 10121997 33041)) (r 10226789 4194322 (l 10225913 352649238) .nil)))))
def rr22 : Cache := (r 7076439 163987 rr44 rr45)
def rr46 : Cache := (r 12189603 136205 (r 10764211 2067 (r 10315749 8650770 (r 10315391 69652 (r 10314097 526352 (l 10305329 16406) (l 10314669 149525)) (r 10315703 1041 (l 10315411 8396823) (l 10315707 524562))) (r 10753793 18 (r 10670921 19 (l 10614453 1057814) (l 10679049 280600)) (r 10763121 524307 (l 10762317 25429268) (l 10763133 5255189)))) (r 12057083 65820 (r 11964289 8396953 (r 11669443 529 (l 11581183 2097169) (l 11681723 16793625)) (r 12048961 41943195 (l 12007273 26) (l 12050431 164))) (r 12121433 19 (r 12058601 29 (l 12058531 2097176) (l 12081959 16401)) (r 12177401 24 (l 12177343 27) (l 12187433 1308))))) (r 13551457 134217749 (r 12535807 32797 (r 12474893 18 (r 12189647 1049622 (l 12189623 276) (l 12474367 2155872282)) (r 12484543 32 (l 12482321 24) (l 12534271 8912919))) (r 13324513 18 (r 12581357 67108892 (l 12580093 31) (l 12582813 16801817)) (r 13450821 8520210 (l 13448261 1048602) (l 13516193 16406)))) (r 13752689 67108885 (r 13637641 23 (r 13565767 16 (l 13564029 32788) (l 13565807 17184064796)) (r 13710261 65551 (l 13698813 20) (l 13743553 33562652))) (r 13898613 16403 (r 13893041 18 (l 13889783 263188) (l 13898397 134250645)) (r 14044413 20507 (l 14044411 8388626) .nil)))))
def rr47 : Cache := (r 16250851 8388628 (r 14349463 29 (r 14155727 65561 (r 14152877 262163 (r 14152599 655516 (l 14143487 68157461) (l 14152603 28)) (r 14153967 69782 (l 14153463 302252054) (l 14153991 43022))) (r 14239479 134217750 (r 14228503 24 (l 14155749 4718614) (l 14229389 16400)) (r 14240047 32787 (l 14239747 17) (l 14240183 16)))) (r 16121887 557200 (r 15462933 16658 (r 14350631 18 (l 14350559 21) (l 14351863 24)) (r 15473663 4194323 (l 15473641 29) (l 16121761 32791))) (r 16248703 8213 (r 16146213 262161 (l 16123903 27) (l 16233571 25)) (r 16249951 8552474 (l 16248823 31) .nil)))) (r 18085659 32785 (r 17934431 4114 (r 16646017 32927 (r 16252861 27 (l 16252801 8388631) (l 16252897 153)) (r 17505021 18 (l 16777183 39) (l 17934429 27))) (r 17993537 4195346 (r 17946601 25 (l 17945989 2584) (l 17949703 18)) (r 18075391 33685528 (l 18068243 1065231) (l 18084233 65814)))) (r 18279927 2416445465 (r 18125917 144 (r 18087913 26 (l 18087743 24) (l 18122417 66579)) (r 18277327 524439 (l 18266103 37748757) (l 18279791 18))) (r 18714103 20 (r 18374131 2097685 (l 18280447 8388754) (l 18538423 139286)) (r 18723099 1041 (l 18722721 1049112) .nil)))))
def rr23 : Cache := (r 14045181 36885 rr46 rr47)
def rr11 : Cache := (r 10273719 3089 rr22 rr23)
def rr5 : Cache := (r 5087169 278543 rr10 rr11)
def rr2 : Cache := (r 1149457 19 rr4 rr5)
def rr48 : Cache := (r 24100861 8388647 (r 20348709 20 (r 18874111 2077 (r 18870141 9191917208216111 (r 18803723 1049624 (l 18726977 271) (l 18854531 1114135)) (r 18872037 262296 (l 18870727 21) (l 18872043 1048597))) (r 18874367 65825 (r 18874313 1078006040 (l 18874311 1179677) (l 18874343 1073741854)) (r 19134103 8216 (l 18986881 539) (l 20348703 131089)))) (r 21528503 268435483 (r 20630783 1048849 (r 20617171 33554583 (l 20612863 23) (l 20630767 134217755)) (r 20631503 16411 (l 20631333 1039) (l 21359223 1065236))) (r 23928577 524439 (r 23363551 2068 (l 23354729 15) (l 23925911 18)) (r 24096451 34078747 (l 23928823 33554463) (l 24097921 19))))) (r 24379391 65555 (r 24282913 20 (r 24164417 16777236 (r 24117179 22 (l 24114281 29) (l 24162997 23)) (r 24179657 20495 (l 24179403 1301) (l 24264547 21))) (r 24374401 33554579 (r 24369727 21 (l 24351843 528) (l 24370149 131096)) (r 24379293 33685530 (l 24379247 262171) (l 24379361 268439574)))) (r 25161727 31 (r 24966167 66578 (r 24952831 536870943 (l 24948607 2073) (l 24966041 15)) (r 25072651 657 (l 25034561 16777234) (l 25100287 148))) (r 27112989 4194320 (r 26901267 1048592 (l 26900177 1114131) (l 27108329 1051)) (r 27126381 12302 (l 27118821 2101907) .nil)))))
def rr49 : Cache := (r 32289399 8212 (r 28311471 151028252 (r 28089987 14 (r 27503699 16401 (r 27131903 17 (l 27131697 1164) (l 27290903 262415)) (r 27797223 24593 (l 27796793 70671) (l 28089783 131346))) (r 28283523 39846934 (r 28280831 4114 (l 28280761 10898) (l 28281221 283)) (r 28305791 1052691 (l 28305197 262422) (l 28308069 524305)))) (r 28703743 537002009 (r 28480063 18 (r 28478971 145 (l 28311489 32791) (l 28478973 1310744)) (r 28598923 24 (l 28555073 1114130) (l 28699439 17))) (r 32251777 524310 (r 30919313 65561 (l 28704549 10487826) (l 32037147 18)) (r 32289363 17 (l 32251903 25) .nil)))) (r 36138691 545259545 (r 33548287 32 (r 32505763 33554456 (r 32501857 150 (l 32493697 32796) (l 32505727 38)) (r 33288097 24 (l 32505793 22) (l 33292033 536870942))) (r 35875087 17 (r 35008329 270351 (l 33554167 2084) (l 35868229 8208)) (r 35892867 115857 (l 35875849 35651608) (l 36020353 33554455)))) (r 36175803 4259865 (r 36157951 21 (r 36146883 17428 (l 36143941 2067) (l 36151293 1074921762)) (r 36171249 2359311 (l 36169961 15) (l 36175593 66067))) (r 36487981 526996 (r 36251833 17 (l 36175871 23) (l 36275137 559247)) (r 36530167 16 (l 36529663 33554456) .nil)))))
def rr24 : Cache := (r 27131613 6358034 rr48 rr49)
def rr50 : Cache := (r 38273023 570425380 (r 37453629 19 (r 36560893 8212 (r 36555227 262159 (r 36537313 131090 (l 36532203 1041) (l 36554653 19)) (r 36555263 1038 (l 36555247 16) (l 36560767 2070))) (r 37067647 524430 (r 37062967 20 (l 36783391 2194) (l 37063681 15)) (r 37421311 2069 (l 37076773 18) (l 37423101 18882580)))) (r 37743983 1064982 (r 37740279 278552 (r 37607421 167772694 (l 37453697 280) (l 37703173 2097172)) (r 37741567 29 (l 37741007 279) (l 37743907 32783))) (r 37748651 1048852 (r 37744073 1048597 (l 37744071 1179664) (l 37748439 4194327)) (r 38268133 30 (l 37748663 4299161628) (l 38272951 2283808794))))) (r 46715369 18 (r 41702053 33554455 (r 41254709 28 (r 40912923 270358 (l 40697421 524309) (l 41230659 71305237)) (r 41695191 402 (l 41263031 1048594) (l 41695839 131089))) (r 43048389 537035288 (r 42718437 65553 (l 42683611 662) (l 43005829 663)) (r 43057151 21 (l 43051823 16) (l 46680041 268439577)))) (r 48746109 8207 (r 48371709 16534 (r 48228331 131094 (l 47857153 19) (l 48228539 27)) (r 48709567 134250521 (l 48700713 1048854) (l 48740287 145))) (r 48749853 67108884 (r 48747841 524311 (l 48746469 18) (l 48748801 131599)) (r 48758691 8205 (l 48758583 535) .nil)))))
def rr51 : Cache := (r 56170449 794640 (r 53803293 2236944 (r 50145301 134251030 (r 49930303 20 (r 49929161 21 (l 49891381 131094) (l 49929287 4115)) (r 49938431 27 (l 49938051 4116) (l 50063201 16777235))) (r 50317313 18 (r 50200543 22 (l 50200193 16659) (l 50200573 26)) (r 50331549 8799318442149 (l 50320351 8590100511) (l 53803287 65684)))) (r 54587521 8210 (r 54263071 8213 (r 54216703 25 (l 54041891 30) (l 54226173 1049616)) (r 54263229 8208 (l 54263227 20) (l 54263739 6579345))) (r 55016887 25 (r 54831981 65553 (l 54798047 17427) (l 55015423 28)) (r 56168163 4195348 (l 55122393 131347) .nil)))) (r 56960643 15 (r 56622933 4198427 (r 56610423 268435501 (r 56561663 4295229466 (l 56177663 16777235) (l 56564743 18)) (r 56616129 2097168 (l 56616111 2097679) (l 56622333 33624595))) (r 56951753 1294 (r 56623031 19 (l 56622939 32785) (l 56623101 4116)) (r 56958991 2621585 (l 56957941 142) (l 56960191 16)))) (r 64503427 524441 (r 57402309 33686035 (r 57394049 4194324 (l 56960951 4113) (l 57397783 536)) (r 61588859 262160 (l 57409463 278805) (l 64491997 14))) (r 64983427 524305 (r 64946143 2097181 (l 64585509 12) (l 64979203 2097177)) (r 65003713 8217 (l 65003683 532) .nil)))))
def rr25 : Cache := (r 48758783 262164 rr50 rr51)
def rr12 : Cache := (r 36532029 2130960 rr24 rr25)
def rr52 : Cache := (r 74125879 8725 (r 72342843 38797595 (r 71785731 34830 (r 67108351 2097697 (r 66576067 2080 (l 66572383 29) (l 66584449 536870939)) (r 71751571 18 (l 71736257 17424) (l 71771891 16))) (r 72289353 20 (r 72272971 143 (l 71786469 8413333) (l 72286411 157)) (r 72315391 524304 (l 72302583 17825829) (l 72336931 2129943)))) (r 73073537 20 (r 72538209 2106513 (r 72351537 145 (l 72349183 2097170) (l 72488991 10388)) (r 72975961 557204 (l 72550147 21) (l 73063457 1065240))) (r 73121791 8208 (r 73110447 1048598 (l 73109181 8208) (l 73121407 147)) (r 73546843 18 (l 73137879 536903705) (l 74061961 10259))))) (r 76545829 34395390493 (r 75487823 4456468 (r 74903551 25 (r 74845821 8208 (l 74125927 2068) (l 74858493 266770)) (r 75483647 17247043612 (l 74907631 133145) (l 75485181 23))) (r 75497467 31 (r 75497251 134217752 (l 75487967 21) (l 75497327 67109143)) (r 76528513 33554963 (l 75938761 32788) (l 76536631 32801)))) (r 85441409 13 (r 84843663 4268053 (r 81356463 4326161 (l 81324987 266262) (l 81394839 17)) (r 85436891 1048850 (l 85367221 2105488) (l 85436919 16528))) (r 86114143 139286 (r 86039479 8388765 (l 86011657 17) (l 86113647 8390673)) (r 93355543 19 (l 93354073 33685529) .nil)))))
def rr53 : Cache := (r 108527613 263186 (r 100138817 4456467 (r 97517181 28 (r 97419103 8214 (r 96468233 5242901 (l 96075043 131093) (l 96755331 65553)) (r 97481091 9437209 (l 97480573 17) (l 97509343 131091))) (r 99864291 4626 (r 97517289 4227219 (l 97517183 18) (l 99856417 22)) (r 99876737 24 (l 99876099 67764247) (l 100126211 65807)))) (r 100663097 278557 (r 100644861 4122 (r 100278271 32782 (l 100268101 8209) (l 100628483 1048592)) (r 100650623 16782359 (l 100646911 8219) (l 100662501 153092764))) (r 108526111 8390675 (r 108452417 4114 (l 108432257 17826836) (l 108453879 538)) (r 108526591 133137 (l 108526463 5139) .nil)))) (r 114818303 17428 (r 113124883 21 (r 112269303 2170897 (r 111188901 524433 (l 109585699 21) (l 111209729 14)) (r 112361091 1179663 (l 112360887 144) (l 113123327 15))) (r 114793303 15 (r 113245317 32912 (l 113220837 149) (l 113245989 8963098)) (r 114804399 37765139 (l 114800311 8631877794) (l 114806623 131093)))) (r 129017487 16656 (r 128958721 526479 (r 114819069 8912917 (l 114818853 4628) (l 123691977 4791568)) (r 128967613 2097176 (l 128958847 2069) (l 129006853 19))) (r 133168771 131096 (r 130022401 10257 (l 129891361 8912919) (l 133152769 133141)) (r 143473423 527 (l 140039201 65554) .nil)))))
def rr26 : Cache := (r 93359137 19 rr52 rr53)
def rr54 : Cache := (r 151887871 33554579 (r 148305631 131089 (r 146239407 1868816 (r 144685617 4718610 (r 144572821 158 (l 144571313 262157) (l 144605171 16777239)) (r 145951921 131091 (l 144702463 2097169) (l 146238327 2062))) (r 146993047 557200 (r 146242813 8210 (l 146242783 131090) (l 146275749 262161)) (r 148158391 131092 (l 148157473 22) (l 148270519 16)))) (r 150961127 17 (r 149814787 30 (r 149685247 19 (l 149685121 42598551) (l 149814153 131598)) (r 150862721 26 (l 149815293 13) (l 150961053 8726))) (r 150975647 67109144 (r 150964223 4119 (l 150964027 17) (l 150966271 2071)) (r 150994647 569217384740 (l 150976367 19) (l 151869331 29))))) (r 192127363 131093 (r 170734441 131090 (r 153073189 2068 (r 153047683 27 (l 151895047 24) (l 153064063 2236949)) (r 165046269 32910 (l 162789681 4882) (l 169831269 16408))) (r 172206927 18447 (r 172077953 4211728 (l 170855441 22) (l 172078957 524308)) (r 186733153 528 (l 172228389 8519697) (l 186907913 278549)))) (r 199708897 524304 (r 194838429 2392088 (r 192805441 2580 (l 192413329 145) (l 193510281 2228495)) (r 195034341 16982295 (l 194961407 4112) (l 195034351 10258))) (r 199753347 8388885 (r 199721089 2066 (l 199717149 1074004124) (l 199728201 524437)) (r 200277443 1043 (l 199753471 34078743) .nil)))))
def rr55 : Cache := (r 229636607 1069076 (r 219918913 21 (r 215982847 146 (r 201281407 2074 (r 200801921 17825810 (l 200581207 17) (l 201261061 34401681438)) (r 201325053 275415040288 (l 201325001 276) (l 201326143 23))) (r 217052911 139413 (r 216868059 13 (l 216859233 272629788) (l 216907749 134742179)) (r 218350519 144 (l 217055231 18) (l 219149407 24)))) (r 226491981 8206 (r 224722893 8209 (r 224575479 2129936 (l 220068209 14) (l 224710653 270354)) (r 226450941 10259 (l 226441673 65812) (l 226455543 17422))) (r 229566853 18 (r 226492401 4243 (l 226492127 17) (l 227797741 35343)) (r 229609893 26 (l 229600621 2099352) .nil)))) (r 287144489 23 (r 260045791 545425438 (r 257755009 21 (r 229637633 270 (l 229637487 4194320) (l 229637851 151)) (r 258118437 32788 (l 257917441 10518552) (l 259979263 33562645))) (r 280077411 526350 (r 266305411 41943189 (l 260046847 24) (l 280062219 3089)) (r 286910441 18 (l 286908991 33562648) (l 286949441 13)))) (r 292485631 32785 (r 292256801 269 (r 289404699 262286 (l 289145641 148) (l 292253827 146)) (r 292297601 15 (l 292257309 8388627) (l 292437503 1115407))) (r 299370241 33554584 (r 292551551 4115 (l 292551543 2113551) (l 296503807 2064)) (r 299628297 16398 (l 299592873 1296) .nil)))))
def rr27 : Cache := (r 200555743 536 rr54 rr55)
def rr13 : Cache := (r 143503777 14 rr26 rr27)
def rr6 : Cache := (r 65011447 34843 rr12 rr13)
def rr56 : Cache := (r 390068663 67371029 (r 341729567 17 (r 301989503 16400 (r 301940733 16843796 (r 301928447 1042 (l 301689761 18) (l 301934583 16777239)) (r 301989291 15 (l 301987503 1049627) (l 301989307 20))) (r 306151423 31 (r 303775741 8528405 (l 303720121 14) (l 303792127 27)) (r 339662511 17825812 (l 306181783 20) (l 341729441 21)))) (r 384253993 529 (r 373561921 8396822 (r 344456559 2062 (l 344046631 525) (l 344457207 1050897)) (r 373816831 24 (l 373722929 279568) (l 382858391 1052691))) (r 385875209 24 (r 384303103 27 (l 384302371 20) (l 385565281 533005)) (r 389916671 22 (l 389674083 16402) (l 389990407 524433))))) (r 434107389 8205 (r 402650111 65558 (r 399506567 65551 (r 399458307 17 (l 399434297 274) (l 399506313 67092)) (r 402497551 133135 (l 401208331 8521745) (l 402603647 17039378))) (r 433733263 2105372 (r 431965693 33554963 (l 402651967 134250520) (l 433718463 262158)) (r 433815497 65816 (l 433814081 25) (l 434105821 524309)))) (r 452984801 1048596 (r 449345177 65553 (r 438345343 24 (l 436404439 134226073) (l 449055363 131085)) (r 452883159 2062 (l 449444361 2105488) (l 452983941 8391191))) (r 459124363 23 (r 455639297 81934 (l 455630081 19) (l 455663613 81933)) (r 459182263 14 (l 459143049 131093) .nil)))))
def rr57 : Cache := (r 593006959 15 (r 560125331 16 (r 519958657 144 (r 459274901 1048598 (r 459219713 13 (l 459219567 622610) (l 459259903 20)) (r 519568417 21 (l 459275701 134220310) (l 519825433 536879128))) (r 520092673 2097684 (r 520022017 2072 (l 519962623 131605) (l 520029463 24)) (r 532672417 22 (l 532610821 8914966) (l 536866807 8388642)))) (r 578807743 19 (r 578313353 4259862 (r 578288561 272 (l 573915113 16) (l 578291281 139287)) (r 578527231 33562646 (l 578416323 2109455) (l 578719721 12))) (r 584875007 17 (r 584515287 67376404 (l 578813951 16777238) (l 584594051 271)) (r 588365473 2097168 (l 585103023 14) .nil)))) (r 603971551 2147483674 (r 603378371 65553 (r 599260041 19 (r 598740481 545783964 (l 593229463 8214) (l 599151447 268435610)) (r 599261183 18 (l 599260413 65551) (l 603319813 15))) (r 603897857 16404 (r 603844221 133136 (l 603454337 280) (l 603856831 16)) (r 603905023 16 (l 603902587 147) (l 603906047 88343829)))) (r 612228103 8589934619 (r 603978587 26 (r 603975159 24 (l 603975003 65550) (l 603978429 16)) (r 607551487 20 (l 607551103 8211) (l 607576063 530))) (r 688166911 131601 (r 650577699 2148007962 (l 612366631 22) (l 650723247 4375)) (r 747631721 4294967578 (l 688840703 25) .nil)))))
def rr28 : Cache := (r 459201241 17 rr56 rr57)
def rr58 : Cache := (r 867631031 18 (r 780140541 167948 (r 771745841 276 (r 771129091 8211 (r 768511651 35651603 (l 765202303 131604) (l 768604009 2065)) (r 771610601 16 (l 771226177 22) (l 771649537 8388628))) (r 779937789 17 (r 779353121 14 (l 779353087 15) (l 779353727 262157)) (r 780137363 263181 (l 779980813 8209) (l 780137373 72351764)))) (r 804978721 23 (r 798916487 67113236 (r 798835969 33556500 (l 798355423 531) (l 798916233 18105107)) (r 799013387 18 (l 799012499 17) (l 799014911 65556))) (r 805300007 65555 (r 805203967 8388625 (l 805169153 273) (l 805300003 2097173)) (r 805304831 16781336 (l 805300211 21) (l 867436923 2359311))))) (r 918396929 1038 (r 905766691 131096 (r 880273663 529 (r 880176001 149 (l 879681463 33562644) (l 880185343 528)) (r 904997921 19 (l 880279529 4194328) (l 905182463 11))) (r 905967921 144 (r 905962509 136579605 (l 905803749 2359829) (l 905967873 65549)) (r 911376381 16777874 (l 911327223 5134) (l 918346789 2064)))) (r 1040179177 524312 (r 1032056737 2147483801 (r 918545349 139277 (l 918454269 8390682) (l 1031669641 8851)) (r 1039135843 18 (l 1039010977 14) (l 1039786243 17))) (r 1147803583 16 (r 1073733343 2097180 (l 1073602561 148) (l 1147787383 14)) (r 1156576019 18 (l 1152909309 131211) .nil)))))
def rr59 : Cache := (r 1542443527 17 (r 1224512503 13 (r 1197481951 19 (r 1186028449 2097169 (r 1169944543 8211 (l 1169750011 2193) (l 1186007299 33554455)) (r 1186463713 14 (l 1186164079 143) (l 1197480961 2097175))) (r 1206907523 4194579 (r 1206496933 15 (l 1198302893 18) (l 1206762497 16)) (r 1207956031 20 (l 1207721987 16777235) (l 1215159241 32782)))) (r 1377810103 527 (r 1224734431 28 (r 1224596353 22 (l 1224579073 530) (l 1224734359 19)) (r 1377373089 133137 (l 1301199789 8388625) (l 1377429147 18))) (r 1530404737 526484 (r 1487672611 131097 (l 1377828791 4119) (l 1495263281 1048592)) (r 1542265537 18 (l 1531428991 131214) .nil)))) (r 1610600063 18 (r 1597671811 131096 (r 1558705663 20 (r 1543204867 8388625 (l 1542450883 23) (l 1543492073 4117)) (r 1559887869 13 (l 1559476299 2097170) (l 1559930881 524309))) (r 1610283007 27 (r 1610147873 14 (l 1598017251 3678737) (l 1610251231 2071)) (r 1610409967 12 (l 1610407423 8205) (l 1610416127 4194580)))) (r 1759174783 21 (r 1735261987 20 (r 1705107841 33688085 (l 1610600421 4294975515) (l 1734873843 17424)) (r 1745431231 32917 (l 1736423407 18) (l 1746691987 19))) (r 1811935761 2833 (r 1760559103 17 (l 1759362853 2097173) (l 1811914653 271)) (r 1822654461 32910 (l 1822653309 15) .nil)))))
def rr29 : Cache := (r 1156840001 65556 rr58 rr59)
def rr14 : Cache := (r 747633631 557199 rr28 rr29)
def rr60 : Cache := (r 2413817347 2068 (r 2147477503 2097182 (r 2079833983 131089 (r 2064113347 17 (r 1837099893 90124 (l 1837092847 15) (l 1978908017 21037076)) (r 2078020963 14 (l 2064113473 2097172) (l 2079326563 2097171))) (r 2130434143 22 (r 2080358881 8206 (l 2079846529 14) (l 2080366303 8214)) (r 2147074051 145 (l 2130702241 20) (l 2147205121 8211)))) (r 2372664193 24 (r 2313678531 8520209 (r 2295606909 8206 (l 2147483647 31) (l 2313163681 134217750)) (r 2339500021 527 (l 2315231231 276) (l 2340412119 14))) (r 2397044191 8337 (r 2396913151 22 (l 2396507907 4113) (l 2397012097 18)) (r 2413293061 131599 (l 2397044609 1047) (l 2413523843 268435478))))) (r 3060809473 8214 (r 2449008643 15 (r 2430187411 17 (r 2415378047 1042 (l 2414936163 2097941) (l 2415916031 4111)) (r 2430205951 147 (l 2430205927 19) (l 2448903073 17))) (r 2755353473 270 (r 2449165183 15 (l 2449024951 141) (l 2449454191 34078878)) (r 3060249277 20 (l 2755362807 24) (l 3060809347 17)))) (r 3220827647 1039 (r 3195539329 16 (r 3096170211 139661 (l 3084529603 17) (l 3193438207 148)) (r 3220695041 14 (l 3220545541 2072) (l 3220807683 8203))) (r 3520680193 19 (r 3221200127 262161 (l 3221200029 33686552) (l 3221219327 4373)) (r 3673135049 23 (l 3520960273 20) .nil)))))
def rr61 : Cache := (r 4827630091 131598 (r 4261412863 40 (r 4158645193 25 (r 3674205607 16 (r 3674203077 5521425 (l 3673789059 4235280) (l 3674203293 262159)) (r 4132119267 32783 (l 4128227329 32788) (l 4156522561 526))) (r 4159971331 40973 (r 4159668223 22 (l 4159168771 8723) (l 4159700983 21)) (r 4260888607 26 (l 4260632449 18) (l 4261379209 131220)))) (r 4745319043 8207 (r 4595124223 17 (r 4294434817 20 (l 4294148101 526357) (l 4591214211 15)) (r 4627352649 16529 (l 4627300351 32788) (l 4679000063 16))) (r 4794088381 19 (r 4793015433 262672 (l 4745835631 8208) (l 4793827327 150)) (r 4827605921 14 (l 4826581519 16) .nil)))) (r 5511315091 14 (r 4898342047 18 (r 4860411901 21 (r 4831800047 1048850 (l 4830937091 275) (l 4831801263 16781334)) (r 4860673921 163861 (l 4860664777 13) (l 4897796803 533))) (r 4898937727 17 (r 4898908381 2062 (l 4898413441 8388627) (l 4898909623 18)) (r 5278088559 4195472 (l 5277524349 15) (l 5510725631 18)))) (r 6440960011 18 (r 6241098909 2069 (r 6169772641 33299 (l 6121618423 18) (l 6169774111 2062)) (r 6392106723 4112 (l 6386876413 8213) (l 6418333693 8208))) (r 6441656321 24 (r 6441222153 5133 (l 6441005023 21) (l 6441271103 65554)) (r 6442432509 32790 (l 6442431487 146) .nil)))))
def rr30 : Cache := (r 3673462783 22 rr60 rr61)
def rr62 : Cache := (r 12882804607 2066 (r 9586429427 18 (r 8522758417 26 (r 8256453769 15 (r 6945692671 23 (l 6442450941 8423449) (l 7347624833 1042)) (r 8319974911 2063 (l 8318158873 18) (l 8321465311 2097811))) (r 8588861443 22 (r 8522760703 22 (l 8522760577 20) (l 8588345347 22)) (r 9182428041 527 (l 8588877823 24) (l 9252659137 2062)))) (r 12347936561 20 (r 9720307711 18 (r 9663471617 4113 (l 9588178309 8388625) (l 9663600087 589846)) (r 11021413891 2107924 (l 9796817539 134219798) (l 12347805697 16))) (r 12784238589 16421 (r 12782157697 524303 (l 12781897347 14) (l 12784137627 1038)) (r 12882526211 13 (l 12882255877 8388627) (l 12882796543 131092))))) (r 24486477823 20 (r 18509201407 2067 (r 17042530303 19 (r 14695240323 14 (l 12884862973 2097170) (l 16642930621 20)) (r 18364855269 2097169 (l 17176674313 131090) (l 18505316803 15))) (r 19327352823 21 (r 19327297527 1069333 (l 19310537633 4111) (l 19327351807 21)) (r 19595507713 16 (l 19437055741 2195) (l 23907958531 15)))) (r 25766633469 525328 (r 25764019711 16 (r 25761391237 24 (l 24679236193 131087) (l 25763987467 16)) (r 25764487183 27 (l 25764036607 146) (l 25765036041 781))) (r 28959945733 26 (r 25769752831 134219797 (l 25769730047 274) (l 27764193857 16)) (r 33273151843 12 (l 33025815457 23) .nil)))))
def rr63 : Cache := (r 133143444991 2228239 (r 68182084489 12 (r 49358179657 17 (r 38881230721 2066 (r 34355150881 15 (l 33285865471 131091) (l 38352715767 524452)) (r 39191276911 8388626 (l 39187073953 2105873) (l 49349530177 524306))) (r 51539607551 21 (r 51528039391 524815 (l 49392123881 18) (l 51528073213 15)) (r 66571722487 32794 (l 58767909121 14) (l 66571993057 18)))) (r 98716384321 15 (r 68718952447 21 (r 68710170691 524302 (l 68706353251 17) (l 68718821377 32784)) (r 78382534039 8208 (l 74037708579 1037) (l 98012495849 17))) (r 103056078847 8388630 (r 99857582589 32785 (l 98782916611 15) (l 103037259907 36)) (r 112587176833 18 (l 103078297601 4119) .nil)))) (r 272730423169 17 (r 156749220769 524305 (r 137422045183 527 (r 137420996737 14 (l 136364134561 32781) (l 137421389857 148)) (r 137437872127 524307 (l 137437511683 527) (l 155524923391 15))) (r 206116487167 32786 (r 156766306231 150 (l 156764809219 18) (l 197398110211 8388625)) (r 225174344323 17 (l 206158430111 20) (l 266286399487 2063)))) (r 549686607871 524301 (r 313441645441 8210 (r 274842779647 21 (l 274827034723 22) (l 311083138999 21)) (r 313532612461 144 (l 313496582281 524303) (l 450348743233 17))) (r 1099503239167 17 (r 824633720831 19 (l 617937895423 14) (l 1099376361463 527)) (r 3158948052991 17 (l 2199006445567 2147483679) .nil)))))
def rr31 : Cache := (r 33285860863 534 rr62 rr63)
def rr15 : Cache := (r 6442432511 274 rr30 rr31)
def rr7 : Cache := (r 1836806071 22 rr14 rr15)
def rr3 : Cache := (r 299630211 2066 rr6 rr7)
def rr1 : Cache := (r 18723483 8213 rr2 rr3)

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

/-! The frequently used multipliers from the minimum-73 forest.
Each stored multiplier is proved equal to the reference calculation. -/
namespace OMA.ElevenResidual283Memo
open ElevenMemo
private def l (p k : Nat) := Table.node p k .empty .empty
private abbrev n := Table.node
private def m8 := (n 2691067 16 (n 761623 23 (n 282487 1 (n 98047 23 (n 49141 16 (n 24571 1 (n 11743 23 (l 9343 23) (l 16381 23)) (n 45631 23 (l 26863 23) (l 48991 23))) (n 74167 23 (n 63487 23 (l 63463 23) (l 70351 23)) (n 95203 4 (l 94207 23) (l 97927 23)))) (n 195967 23 (n 146203 23 (n 141241 1 (l 126943 23) (l 141307 23)) (n 190207 16 (l 149503 23) (l 194911 23))) (n 262111 1 (n 223087 23 (l 205297 23) (l 253951 1)) (n 282427 16 (l 281887 23) (l 282481 4))))) (n 547537 16 (n 423931 23 (n 364687 1 (n 285631 1 (l 282577 23) (l 292381 23)) (n 391711 1 (l 380383 4) (l 423883 23))) (n 507901 23 (n 429823 4 (l 428083 23) (l 442291 16)) (n 547087 23 (l 524221 23) (l 547363 23)))) (n 584767 23 (n 571231 23 (n 564973 23 (l 560827 23) (l 565183 23)) (n 574801 1 (l 571261 4) (l 584707 23))) (n 729373 23 (n 635287 1 (l 589711 1) (l 644443 23)) (n 755791 16 (l 730111 16) .empty))))) (n 1572607 23 (n 1157341 23 (n 1048573 23 (n 786271 23 (n 783421 4 (l 761731 23) (l 783487 23)) (n 1015423 4 (l 892351 23) (l 1048447 1))) (n 1127311 4 (n 1095043 23 (l 1089463 4) (l 1127263 23)) (n 1149457 23 (l 1129951 4) (l 1149601 4)))) (n 1289401 1 (n 1179421 1 (n 1169683 23 (l 1158217 23) (l 1178623 23)) (n 1270651 23 (l 1270573 23) (l 1284211 4))) (n 1523107 23 (n 1345471 23 (l 1334947 16) (l 1518007 16)) (n 1568767 16 (l 1566847 23) (l 1572511 16))))) (n 2251771 4 (n 1793983 4 (n 1758727 23 (n 1714477 23 (l 1712287 1) (l 1754491 23)) (n 1769167 16 (l 1767487 23) (l 1780003 23))) (n 2031103 4 (n 2013457 23 (l 1934167 16) (l 2029567 16)) (n 2184631 23 (l 2096893 23) (l 2243281 23)))) (n 2338603 23 (n 2267203 23 (n 2259871 23 (l 2259847 23) (l 2259967 23)) (n 2283583 23 (l 2282971 4) (l 2285047 23))) (n 2541151 23 (n 2358841 4 (l 2339263 4) (l 2373247 1)) (n 2578801 23 (l 2577187 23) .empty)))))) (n 8752507 1 (n 4746493 23 (n 3424507 23 (n 3120643 23 (n 3042943 23 (n 3036001 4 (l 2991103 4) (l 3036511 1)) (n 3044347 16 (l 3043063 23) (l 3047167 16))) (n 3284767 23 (n 3135487 16 (l 3121087 23) (l 3145327 23)) (n 3374731 23 (l 3317557 16) (l 3391441 16)))) (n 4194271 4 (n 3438583 23 (n 3425371 1 (l 3424573 23) (l 3438223 23)) (n 3538147 23 (l 3520507 23) (l 3587707 16))) (n 4566271 4 (n 4505791 4 (l 4380547 23) (l 4521343 23)) (n 4632871 1 (l 4570087 16) (l 4681471 23))))) (n 6267367 16 (n 5836927 23 (n 5136847 1 (n 5114233 23 (l 4923481 16) (l 5119963 23)) (n 5795263 23 (l 5339791 23) (l 5835007 23))) (n 6086623 23 (n 5978143 23 (l 5840767 23) (l 6073021 4)) (n 6090751 23 (l 6087931 23) (l 6241033 23)))) (n 7070191 1 (n 6782911 23 (n 6724831 23 (l 6290047 1) (l 6755071 23)) (n 6849151 23 (l 6841543 4) (l 7022143 23))) (n 8126431 1 (n 8123383 23 (l 7157503 4) (l 8126401 1)) (n 8715703 23 (l 8692027 23) .empty))))) (n 12084481 1 (n 9265741 4 (n 9037663 23 (n 9007087 23 (n 8996863 23 (l 8761327 1) (l 9004927 23)) (n 9014527 16 (l 9014287 23) (l 9018487 23))) (n 9070351 1 (n 9039607 23 (l 9039487 23) (l 9042127 23)) (n 9195517 23 (l 9070783 23) (l 9196807 16)))) (n 10762243 23 (n 10273723 23 (n 10088347 23 (l 9492991 23) (l 10169563 4)) (n 10315483 4 (l 10314607 23) (l 10672891 4))) (n 11638303 23 (n 11582653 23 (l 10764211 16) (l 11629777 23)) (n 12058531 23 (l 12050431 1) .empty)))) (n 14153311 23 (n 12535807 23 (n 12177343 23 (n 12144007 1 (l 12092671 23) (l 12144031 23)) (n 12484543 23 (l 12474367 23) (l 12534271 23))) (n 13831393 23 (n 13551457 23 (l 12580093 23) (l 13565767 23)) (n 14082043 4 (l 14044411 23) (l 14152603 23)))) (n 16121887 1 (n 14349463 23 (n 14240047 23 (l 14239747 23) (l 14296903 4)) (n 15460231 23 (l 14351863 23) (l 15473407 23))) (n 16249951 23 (n 16248703 23 (l 16123903 23) (l 16248823 23)) (n 16252861 23 (l 16252801 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok8 : correct m8=true := by decide +kernel
private def m9 := (n 53795527 23 (n 33292033 23 (n 24100861 23 (n 18714103 23 (n 18075391 23 (n 17981503 23 (n 17949703 23 (l 17944831 4) (l 17969053 23)) (n 18023167 23 (l 18014167 23) (l 18040831 23))) (n 18277327 1 (n 18141943 23 (l 18141631 16) (l 18263767 16)) (n 18284527 23 (l 18280447 1) (l 18711487 23)))) (n 20630767 23 (n 19691863 23 (n 18870727 23 (l 18726523 4) (l 18874111 16)) (n 20524003 4 (l 20176657 16) (l 20612863 23))) (n 23363551 16 (n 21345637 23 (l 20850547 23) (l 23360731 23)) (n 23928823 23 (l 23928577 1) (l 24097921 23))))) (n 27126751 1 (n 24952831 23 (n 24292087 23 (n 24185311 23 (l 24168961 4) (l 24288007 23)) (n 24369727 23 (l 24351727 16) (l 24948607 16))) (n 26622223 23 (n 25100287 1 (l 25083391 16) (l 25161727 23)) (n 26897851 23 (l 26637991 23) (l 27034687 23)))) (n 28601983 4 (n 28065931 16 (n 27415987 23 (l 27397627 16) (l 27662911 23)) (n 28478971 1 (l 28071871 23) (l 28480063 23))) (n 32292811 1 (n 32243773 23 (l 28703743 23) (l 32251903 23)) (n 32505793 23 (l 32505727 23) .empty))))) (n 40940443 23 (n 36560767 16 (n 36157951 23 (n 36046327 1 (n 33554167 16 (l 33548287 23) (l 35892991 23)) (n 36074431 23 (l 36069493 23) (l 36138691 23))) (n 36529663 23 (n 36251833 23 (l 36171271 16) (l 36283231 23)) (n 36554653 23 (l 36530167 23) (l 36555247 23)))) (n 37741567 23 (n 37421311 16 (n 37062967 23 (l 36560893 23) (l 37067647 1)) (n 37607407 23 (l 37429123 23) (l 37741471 23))) (n 40441957 16 (n 38273023 23 (l 37743907 23) (l 40361107 16)) (n 40662463 23 (l 40482943 23) .empty)))) (n 48584167 23 (n 46519111 23 (n 41261551 23 (n 41243101 23 (l 41234341 23) (l 41258683 23)) (n 42718303 23 (l 41263087 1) (l 42720091 23))) (n 48363631 23 (n 48228331 23 (l 47857153 23) (l 48345343 23)) (n 48576127 16 (l 48370687 23) (l 48576223 23)))) (n 49930303 23 (n 48740287 1 (n 48689023 23 (l 48687103 4) (l 48709567 23)) (n 48749731 23 (l 48748801 4) (l 48758491 23))) (n 50200573 23 (n 50145301 4 (l 50138623 23) (l 50200543 23)) (n 52511023 23 (l 50320351 16) .empty)))))) (n 74903551 23 (n 65003713 23 (n 56561521 23 (n 54793987 16 (n 54263071 23 (n 54216703 23 (l 53836927 23) (l 54253411 1)) (n 54366667 16 (l 54263227 23) (l 54520567 23))) (n 55015423 23 (n 54841147 23 (l 54837487 23) (l 54841327 23)) (n 55325761 23 (l 55016887 23) (l 55594411 1)))) (n 57260023 23 (n 56958991 1 (n 56613343 23 (l 56564743 23) (l 56957941 1)) (n 57110527 23 (l 56960191 23) (l 57189367 16))) (n 64244671 16 (n 61893343 23 (l 61840927 23) (l 64038811 23)) (n 64585603 23 (l 64502791 23) (l 64946143 23))))) (n 72488551 23 (n 71781223 23 (n 70019791 4 (n 66572383 23 (l 65011447 16) (l 67108351 4)) (n 71737663 23 (l 71727247 23) (l 71779327 23))) (n 72315391 23 (n 72147967 16 (l 72056671 23) (l 72272971 1)) (n 72343423 23 (l 72336931 23) (l 72349183 23)))) (n 73121791 23 (n 72975961 1 (n 72550273 23 (l 72547987 23) (l 72556411 23)) (n 73064323 23 (l 73056271 1) (l 73121407 1))) (n 74069887 16 (n 73566781 1 (l 73124287 23) (l 73573663 23)) (n 74135293 23 (l 74125927 16) .empty))))) (n 97385983 23 (n 83391691 4 (n 81322753 23 (n 75497251 23 (n 74907907 23 (l 74907631 16) (l 75480511 16)) (n 80706811 23 (l 75497467 23) (l 80957563 23))) (n 82523131 1 (n 82521727 23 (l 82517311 4) (l 82523071 23)) (n 82526173 23 (l 82523863 23) (l 83334463 23)))) (n 93442927 23 (n 86011657 23 (n 85367221 1 (l 84844813 4) (l 85383127 23)) (n 93071941 23 (l 86114143 23) (l 93355543 23))) (n 96747583 4 (n 96675847 23 (l 96195103 23) (l 96741247 1)) (n 97152511 16 (l 97152031 23) .empty)))) (n 106569487 23 (n 100278271 23 (n 97487743 23 (n 97452031 23 (l 97419103 23) (l 97480573 23)) (n 97509343 23 (l 97492987 23) (l 99793051 23))) (n 100646911 23 (n 100335583 23 (l 100323367 23) (l 100382767 23)) (n 106488457 23 (l 104594701 23) (l 106551967 23)))) (n 108733843 23 (n 108451963 23 (n 107606041 23 (l 106584943 23) (l 107606143 23)) (n 108526111 16 (l 108505531 1) (l 108526591 16))) (n 112656343 23 (n 110651647 23 (l 109163611 23) (l 112354303 4)) (n 113123071 16 (l 113123047 1) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok9 : correct m9=true := by decide +kernel
private def m4 := (n 16777183 23 m8 m9)
set_option maxRecDepth 100000 in
private theorem ok4 : correct m4=true := correct_node (by decide +kernel) ok8 ok9
private def m10 := (n 289954207 23 (n 185322463 23 (n 146993047 1 (n 143473423 4 (n 128056891 16 (n 114220543 4 (n 113915881 23 (l 113220787 1) (l 113917981 4)) (n 114806623 23 (l 114220927 23) (l 123776017 16))) (n 129059311 16 (n 129006853 23 (l 128958847 16) (l 129059263 4)) (n 129860113 23 (l 129171247 23) (l 140054527 23)))) (n 144545941 23 (n 143570047 1 (n 143560981 23 (l 143558647 23) (l 143567911 16)) (n 144185311 16 (l 144096067 23) (l 144286783 23))) (n 146120671 23 (n 144702463 23 (l 144572821 1) (l 145951921 23)) (n 146242813 23 (l 146242783 23) (l 146274367 16))))) (n 161372803 4 (n 150454207 23 (n 148305631 23 (n 148158463 23 (l 147133561 23) (l 148289863 23)) (n 149812183 23 (l 149685247 23) (l 149814787 23))) (n 151887871 1 (n 150966271 16 (l 150964027 23) (l 150994603 23)) (n 153064063 4 (l 151895047 23) (l 161364487 23)))) (n 165046261 23 (n 164972407 23 (n 163688521 23 (l 162633343 23) (l 164192023 23)) (n 165034567 1 (l 164977663 23) (l 165046207 16))) (n 166828603 23 (n 165051247 23 (l 165050371 23) (l 165051307 23)) (n 172078957 23 (l 170734441 23) .empty))))) (n 219429697 23 (n 200555743 4 (n 194946313 23 (n 193312387 23 (n 186173521 23 (l 186076447 23) (l 186908671 23)) (n 193479673 4 (l 193351687 23) (l 194336767 23))) (n 194998927 23 (n 194984443 23 (l 194975743 4) (l 194991487 23)) (n 199753471 23 (l 195034351 16) (l 200548351 23)))) (n 215982847 1 (n 201281407 16 (n 200777791 4 (l 200581207 23) (l 200800771 16)) (n 215182111 23 (l 201326143 23) (l 215182843 23))) (n 218190487 23 (n 217013371 23 (l 216904447 23) (l 217052911 1)) (n 219364591 23 (l 219149407 23) .empty)))) (n 257917441 23 (n 226452991 23 (n 222461947 16 (n 222237403 4 (l 222236527 23) (l 222377647 23)) (n 224718271 23 (l 224572441 1) (l 226246087 23))) (n 229600621 1 (n 227840383 23 (l 227807011 1) (l 228815863 23)) (n 229637851 1 (l 229610047 23) (l 247574527 23)))) (n 287142931 1 (n 277920703 23 (n 260045791 16 (l 259979263 23) (l 260046847 23)) (n 286908991 23 (l 280070473 23) (l 287113471 23))) (n 287704063 23 (n 287287621 16 (l 287145967 1) (l 287504863 23)) (n 289370083 4 (l 287896591 23) .empty)))))) (n 449077183 23 (n 341468887 23 (n 303775741 4 (n 299370241 1 (n 292298623 23 (n 291903847 16 (l 289958671 23) (l 292253827 1)) (n 294297823 23 (l 292485631 23) (l 296503807 16))) (n 300859567 23 (n 299425663 4 (l 299423743 23) (l 299593507 23)) (n 301951471 23 (l 301932031 23) (l 301989307 23)))) (n 328350391 23 (n 322726303 4 (n 306151423 23 (l 303792127 23) (l 319498807 23)) (n 325424431 16 (l 323896003 4) (l 325582447 23))) (n 333403117 1 (n 333330847 23 (l 330051103 23) (l 333356251 4)) (n 333657091 23 (l 333561523 23) (l 341464867 23))))) (n 401554051 23 (n 389955583 23 (n 373771711 1 (n 344046631 4 (l 341747563 23) (l 344454751 16)) (n 384303103 23 (l 373816831 23) (l 384826657 23))) (n 399458671 1 (n 389998831 23 (l 389990407 1) (l 390006271 23)) (n 401096887 23 (l 400504843 23) (l 401162407 1)))) (n 434028031 1 (n 426378691 23 (n 420164671 23 (l 402651967 23) (l 424219351 23)) (n 431965693 4 (l 426384823 23) (l 433733263 23))) (n 438655807 1 (n 436701037 1 (l 434105821 23) (l 438345343 23)) (n 444748687 1 (l 438906367 23) .empty))))) (n 578807743 23 (n 519962623 4 (n 459201241 23 (n 450855907 1 (n 449354371 23 (l 449149951 23) (l 449436523 4)) (n 455682043 23 (l 455678701 23) (l 459182263 23))) (n 495138751 23 (n 459259903 23 (l 459217741 4) (l 459275701 4)) (n 495157183 23 (l 495147007 23) (l 514781107 23)))) (n 573820927 23 (n 555840391 23 (n 532610821 16 (l 520029463 23) (l 536866807 23)) (n 560160703 4 (l 560160031 4) (l 560725831 23))) (n 578291281 23 (n 574271647 23 (l 574243927 23) (l 574280191 23)) (n 578527231 23 (l 578326591 23) .empty)))) (n 603971551 23 (n 588513151 23 (n 584376511 23 (n 580401937 23 (l 579916543 4) (l 580532191 16)) (n 584507653 23 (l 584482687 16) (l 584884207 23))) (n 603213943 23 (n 598740481 1 (l 593007031 16) (l 599163583 23)) (n 603902587 1 (l 603856831 23) (l 603905023 23)))) (n 650577427 1 (n 612228103 23 (n 607551487 23 (l 607551103 23) (l 607576063 4)) (n 645652687 23 (l 612366631 23) (l 646261177 1))) (n 660185023 23 (n 660138463 23 (l 655047103 23) (l 660184831 4)) (n 660202363 23 (l 660185047 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok10 : correct m10=true := by decide +kernel
private def m11 := (n 1705523527 23 (n 1157439487 16 (n 898834423 4 (n 802193407 23 (n 773265403 23 (n 747440383 4 (n 741785917 1 (l 688166911 4) (l 743742847 23)) (n 765202303 4 (l 747633631 1) (l 773264137 23))) (n 779965951 4 (n 774044671 23 (l 773931007 16) (l 779353087 23)) (n 780134587 23 (l 779980813 23) (l 798355423 4)))) (n 868056031 23 (n 805203967 23 (n 802324813 23 (l 802224127 23) (l 802668511 16)) (n 840176383 23 (l 805300003 23) (l 867661891 23))) (n 880273663 4 (n 876768751 23 (l 872808877 23) (l 880185343 4)) (n 897914383 23 (l 889752571 23) (l 898109791 23))))) (n 1039603783 23 (n 911228047 23 (n 904984447 23 (n 900273151 23 (l 898887091 23) (l 904984351 23)) (n 905766691 23 (l 905035903 23) (l 911141821 23))) (n 918550531 1 (n 916151167 1 (l 911363071 4) (l 916159927 23)) (n 1024407907 16 (l 990301063 23) (l 1032053053 23)))) (n 1148063743 23 (n 1121223871 16 (n 1073733343 23 (l 1039917313 23) (l 1111680343 23)) (n 1147787383 23 (l 1147780111 4) (l 1147803583 23))) (n 1148571727 23 (n 1148551423 23 (l 1148469247 23) (l 1148569711 4)) (n 1156606111 1 (l 1148575807 1) .empty))))) (n 1377548251 23 (n 1207805173 23 (n 1169944543 23 (n 1167615391 23 (n 1157618971 1 (l 1157480671 23) (l 1160804383 23)) (n 1169750011 1 (l 1169027203 23) (l 1169874451 16))) (n 1197480961 23 (n 1185140863 23 (l 1177068511 4) (l 1186155391 23)) (n 1197539263 4 (l 1197481951 23) (l 1198237387 16)))) (n 1320150541 23 (n 1300984507 23 (n 1224512503 23 (l 1207956031 23) (l 1224734431 23)) (n 1315034263 23 (l 1301086207 23) (l 1319498797 23))) (n 1320372607 23 (n 1320370147 16 (l 1320369151 4) (l 1320372223 23)) (n 1334244943 23 (l 1333323391 23) .empty)))) (n 1546813633 23 (n 1495266523 23 (n 1493865223 23 (n 1489702783 23 (l 1377819643 23) (l 1493762047 1)) (n 1495245823 23 (l 1494253381 23) (l 1495263487 23))) (n 1542443527 23 (n 1531428991 1 (l 1495267261 4) (l 1538896663 23)) (n 1546423873 23 (l 1543221247 1) (l 1546528783 4)))) (n 1604452351 23 (n 1558947007 23 (n 1547498047 23 (l 1547481787 23) (l 1558705663 23)) (n 1597737187 23 (l 1560279103 23) (l 1604445943 23))) (n 1610407423 23 (n 1610251231 16 (l 1606222327 23) (l 1610283007 23)) (n 1667584363 23 (l 1610409967 23) .empty)))))) (n 2372029663 4 (n 2080366303 23 (n 1802499583 23 (n 1753061857 16 (n 1736088391 23 (n 1735231423 23 (l 1734916111 16) (l 1735261987 23)) (n 1736441851 23 (l 1736423407 23) (l 1744279231 23))) (n 1760559103 23 (n 1759174783 23 (l 1753432063 4) (l 1760352001 23)) (n 1797319507 23 (l 1778994751 23) (l 1800937471 23)))) (n 1836806143 23 (n 1811628031 23 (n 1809973183 23 (l 1809972991 23) (l 1811570623 23)) (n 1822743277 23 (l 1822381927 1) (l 1829863921 4))) (n 2064105853 23 (n 1837101061 23 (l 1837092847 23) (l 2063339281 16)) (n 2077761823 23 (l 2064113473 23) (l 2079833983 23))))) (n 2314993663 4 (n 2305814527 23 (n 2240615323 23 (n 2147205121 23 (l 2130434143 23) (l 2147477503 23)) (n 2296700143 23 (l 2295574783 23) (l 2297167087 23))) (n 2313367747 23 (n 2313209281 23 (l 2313154243 23) (l 2313212221 16)) (n 2314854403 23 (l 2314139647 23) (l 2314969687 23)))) (n 2339889151 23 (n 2338050031 23 (n 2315251711 4 (l 2315230207 16) (l 2321222671 4)) (n 2339500021 4 (l 2338376203 23) (l 2339766271 23))) (n 2370220561 23 (n 2354382847 23 (l 2354052607 23) (l 2369982751 23)) (n 2370535423 23 (l 2370236383 23) .empty))))) (n 2967163483 23 (n 2430205951 1 (n 2407890943 23 (n 2395405303 23 (n 2372890111 23 (l 2372328157 23) (l 2372918143 23)) (n 2396913151 23 (l 2395500607 16) (l 2397044191 1))) (n 2415427327 23 (n 2415376351 23 (l 2413817347 16) (l 2415376891 23)) (n 2415624187 23 (l 2415610111 23) (l 2430205927 23)))) (n 2640739327 23 (n 2620656637 23 (n 2604662707 23 (l 2449165183 23) (l 2620193671 23)) (n 2640464863 23 (l 2638164223 4) (l 2640553087 23))) (n 2752373047 23 (n 2664201283 23 (l 2640740191 23) (l 2668930807 23)) (n 2755653931 1 (l 2753247247 23) .empty)))) (n 3086984191 23 (n 3060809473 23 (n 2988506623 23 (n 2987522623 23 (l 2978776351 1) (l 2987524093 23)) (n 2990521087 23 (l 2989420123 23) (l 2990526883 23))) (n 3078240391 23 (n 3062857981 23 (l 3062504923 23) (l 3074031943 23)) (n 3086442493 23 (l 3084522247 23) (l 3086983363 23)))) (n 3195665947 1 (n 3108905983 23 (n 3093627007 23 (l 3092981503 23) (l 3096166663 23)) (n 3193438207 1 (l 3120054271 4) (l 3195474367 16))) (n 3210739711 4 (n 3204439087 23 (l 3195669361 16) (l 3209166847 1)) (n 3220676611 1 (l 3212444671 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok11 : correct m11=true := by decide +kernel
private def m5 := (n 666806527 23 m10 m11)
set_option maxRecDepth 100000 in
private theorem ok5 : correct m5=true := correct_node (by decide +kernel) ok10 ok11
private def m2 := (n 113124883 23 m4 m5)
set_option maxRecDepth 100000 in
private theorem ok2 : correct m2=true := correct_node (by decide +kernel) ok4 ok5
private def m12 := (n 6239727607 23 (n 4594335463 23 (n 3644763853 23 (n 3521080831 23 (n 3470647567 23 (n 3455725543 4 (n 3443361667 23 (l 3360946807 23) (l 3443523583 4)) (n 3470457181 23 (l 3460145407 23) (l 3470475067 16))) (n 3482978593 4 (n 3472835551 23 (l 3472213951 4) (l 3472850911 23)) (n 3509645311 23 (l 3490862461 1) (l 3510875167 23)))) (n 3604742143 23 (n 3593197567 23 (n 3593191423 4 (l 3558666823 23) (l 3593195623 4)) (n 3594762427 23 (l 3594761161 23) (l 3594908431 23))) (n 3619937407 23 (n 3607174147 23 (l 3605003263 23) (l 3610853551 23)) (n 3642723583 23 (l 3623205853 23) (l 3644763601 23))))) (n 4133283073 23 (n 3674205607 23 (n 3645505531 23 (n 3645481123 4 (l 3645430783 23) (l 3645500863 4)) (n 3664641901 4 (l 3655073791 23) (l 3673462783 23))) (n 4127170561 23 (n 4126679071 4 (l 4000053103 23) (l 4126683103 23)) (n 4128178687 23 (l 4127202943 23) (l 4133042623 23)))) (n 4481727247 23 (n 4160741383 23 (n 4159700983 23 (l 4159668223 23) (l 4160716831 23)) (n 4261412863 23 (l 4260888607 23) (l 4294148101 16))) (n 4591149313 23 (n 4590543871 23 (l 4589613883 23) (l 4591133311 23)) (n 4594286911 16 (l 4591208707 23) .empty))))) (n 4898342047 23 (n 4680839167 23 (n 4629928657 16 (n 4626719113 23 (n 4617465343 23 (l 4595124223 23) (l 4625470207 23)) (n 4627300351 23 (l 4626777487 23) (l 4629569023 4))) (n 4679600143 23 (n 4678995967 23 (l 4629946303 4) (l 4679000047 23)) (n 4679890447 23 (l 4679794303 23) (l 4680779743 23)))) (n 4830855151 23 (n 4794088381 23 (n 4743478471 16 (l 4708746487 23) (l 4793827327 1)) (n 4827630091 4 (l 4816103443 4) (l 4830753691 23))) (n 4860411901 23 (n 4830920671 23 (l 4830908287 1) (l 4860062161 1)) (n 4898049901 1 (l 4860608503 23) .empty)))) (n 5505335287 23 (n 5281478647 23 (n 5209276411 4 (n 4898937727 23 (l 4898908381 16) (l 5206895647 23)) (n 5278496023 23 (l 5277524347 16) (l 5281478623 23))) (n 5430054283 23 (n 5281664767 23 (l 5281621231 23) (l 5337869791 23)) (n 5467219951 23 (l 5463437887 23) (l 5467889227 23)))) (n 6124998163 23 (n 5979566863 4 (n 5511278587 23 (l 5511053311 23) (l 5511315307 23)) (n 5981031871 23 (l 5980946431 1) (l 6121618423 23))) (n 6191215963 23 (n 6169774111 16 (l 6125778943 23) (l 6189992191 23)) (n 6238155103 4 (l 6191579131 4) .empty)))))) (n 8253796183 23 (n 6945766963 23 (n 6441353221 4 (n 6391207951 23 (n 6241124347 1 (n 6241087483 23 (l 6240108481 4) (l 6241099231 1)) (n 6386876413 23 (l 6386843383 23) (l 6391074847 23))) (n 6418333183 23 (n 6408105007 23 (l 6391331893 23) (l 6417809407 23)) (n 6425624671 4 (l 6418333693 23) (l 6441005023 23)))) (n 6940954687 23 (n 6822157183 23 (n 6441664507 16 (l 6441639871 1) (l 6442431487 1)) (n 6909949951 4 (l 6885252487 23) (l 6939471871 16))) (n 6945673087 23 (n 6944353531 23 (l 6941270563 23) (l 6945671167 23)) (n 6945692911 4 (l 6945692671 23) (l 6945693631 23))))) (n 7289824351 16 (n 7042189303 23 (n 7040946943 4 (n 6987202687 23 (l 6981724921 16) (l 7013531647 23)) (n 7041480703 23 (l 7041370051 23) (l 7041482743 23))) (n 7212201343 23 (n 7190675383 23 (l 7184879551 23) (l 7190889217 23)) (n 7289527711 23 (l 7288986247 23) (l 7289822047 23)))) (n 7329279277 1 (n 7290904063 23 (n 7290193411 23 (l 7290120763 23) (l 7290750721 23)) (n 7290912703 23 (l 7290908671 16) (l 7291011043 23))) (n 7922352127 23 (n 7853784331 23 (l 7347219871 1) (l 7916286523 4)) (n 8253357127 23 (l 7922499583 23) .empty))))) (n 9359589247 23 (n 9187960021 23 (n 8522760703 23 (n 8319974911 16 (n 8254406143 4 (l 8254341631 4) (l 8312046097 23)) (n 8321465311 1 (l 8320475263 23) (l 8522758417 23))) (n 8963489791 23 (n 8901672211 1 (l 8588877823 23) (l 8962547647 16)) (n 9182240887 23 (l 8965007431 23) (l 9186801031 23)))) (n 9260924923 23 (n 9254839093 23 (n 9223262767 1 (l 9188670943 23) (l 9227859583 4)) (n 9260908543 23 (l 9259710463 4) (l 9260920831 23))) (n 9352237051 23 (n 9261022207 23 (l 9260996671 4) (l 9340923103 23)) (n 9358138351 23 (l 9353560063 23) .empty)))) (n 9662459647 23 (n 9580314103 23 (n 9488121823 23 (n 9480882247 23 (l 9479931007 23) (l 9488112511 23)) (n 9491670823 23 (l 9490537717 23) (l 9579855871 4))) (n 9587654653 23 (n 9586033087 16 (l 9580321843 23) (l 9586484287 23)) (n 9661710271 23 (l 9661507567 23) (l 9661841407 23)))) (n 10482626551 23 (n 9796099801 4 (n 9663663103 23 (l 9662496751 23) (l 9720307711 23)) (n 10413581791 23 (l 9796632583 23) (l 10471334911 1))) (n 10562953207 1 (n 10561850407 16 (l 10557085477 23) (l 10562953087 23)) (n 10562960383 23 (l 10562957311 16) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok12 : correct m12=true := by decide +kernel
private def m13 := (n 20957392171 23 (n 14582022127 1 (n 12838666591 23 (n 12314476543 23 (n 11022610303 4 (n 11020387327 23 (n 10927004287 1 (l 10666811263 23) (l 10936368271 4)) (n 11022480823 23 (l 11021413891 4) (l 11022552031 23))) (n 11961892861 23 (n 11868698623 23 (l 11022615727 16) (l 11961801601 1)) (n 12251468143 23 (l 11962138087 23) (l 12296180551 23)))) (n 12482197807 23 (n 12444713521 4 (n 12380032897 1 (l 12346452991 16) (l 12384715201 23)) (n 12477530047 23 (l 12469645183 23) (l 12482052031 23))) (n 12781635631 23 (n 12774217327 16 (l 12482198461 23) (l 12775752511 4)) (n 12834316927 23 (l 12782677447 23) (l 12835084033 23))))) (n 14027583487 23 (n 13640862727 23 (n 12882804607 16 (n 12879921631 23 (l 12851249407 23) (l 12882796543 23)) (n 12884862973 23 (l 12883279741 4) (l 12884877307 23))) (n 13974289297 23 (n 13888690483 23 (l 13881742807 23) (l 13891346431 23)) (n 13974437887 23 (l 13974433183 23) (l 14027456503 23)))) (n 14492958751 23 (n 14382268111 16 (n 14046199807 23 (l 14028300031 23) (l 14157833743 4)) (n 14492270587 23 (l 14479753087 23) (l 14492547067 23))) (n 14579053087 23 (n 14493138943 23 (l 14493016063 23) (l 14495464447 23)) (n 14582021851 4 (l 14581232767 23) .empty))))) (n 18517889443 23 (n 16642930621 23 (n 15832573051 16 (n 14695043071 23 (n 14694350863 23 (l 14641823743 23) (l 14694522943 23)) (n 14696822431 16 (l 14696742847 23) (l 14696822527 1))) (n 16636772863 23 (n 16624123903 23 (l 16496328703 23) (l 16636749061 23)) (n 16640901127 16 (l 16640704543 23) (l 16642867327 23)))) (n 18425575423 23 (n 18365284351 23 (n 17043546271 23 (l 17042530303 23) (l 18364481791 1)) (n 18377310463 23 (l 18373580473 23) (l 18377319607 23))) (n 18509350567 23 (n 18473427457 23 (l 18443546623 23) (l 18509201407 16)) (n 18511291951 23 (l 18509743711 23) .empty)))) (n 18976224991 23 (n 18699753727 23 (n 18522013687 23 (n 18519767743 23 (l 18518254591 16) (l 18521391103 23)) (n 18572870143 23 (l 18557355007 23) (l 18577033711 1))) (n 18718097407 23 (n 18704244991 23 (l 18703445983 23) (l 18716000167 23)) (n 18719105023 23 (l 18719080063 4) (l 18723299263 23)))) (n 19324880383 4 (n 19176320803 4 (n 19156242901 23 (l 18976237303 23) (l 19172716543 23)) (n 19307039743 23 (l 19306344487 23) (l 19323748363 23))) (n 19327351807 23 (n 19327200187 23 (l 19324915711 1) (l 19327296511 23)) (n 20819177503 23 (l 19592200063 23) .empty)))))) (n 29288430463 23 (n 25565355007 16 (n 24748629313 23 (n 23924212771 16 (n 22042537987 23 (n 21334529443 23 (l 21126567751 23) (l 22026125311 16)) (n 22045220863 23 (l 22045114303 23) (l 23914348543 23))) (n 24503077231 16 (n 24486477823 23 (l 23924264383 23) (l 24502937023 4)) (n 24595350277 23 (l 24595328287 23) (l 24628758577 23)))) (n 24960335887 23 (n 24939319291 23 (n 24939256267 23 (l 24936169471 23) (l 24939298303 23)) (n 24959210251 4 (l 24947720191 23) (l 24959862271 23))) (n 24964396927 1 (n 24962352643 23 (l 24960418303 23) (l 24964349947 1)) (n 25551699967 23 (l 24964496383 23) (l 25562751007 16))))) (n 27782772607 23 (n 25764036607 1 (n 25677455623 23 (n 25632420031 23 (l 25568404027 16) (l 25674394111 1)) (n 25685917687 23 (l 25685392351 23) (l 25764019711 23))) (n 27545781247 23 (n 25769752831 16 (l 25769730043 23) (l 27288376447 16)) (n 27645804343 23 (l 27645781087 23) (l 27777711487 23)))) (n 29159296951 23 (n 28839936511 23 (n 28060670983 23 (l 27948498943 23) (l 28165480207 16)) (n 28959498751 16 (l 28882109887 16) (l 28985646847 23))) (n 29240394751 23 (n 29163002887 16 (l 29162459071 23) (l 29163251203 23)) (n 29283645151 23 (l 29240459263 23) .empty))))) (n 37036556287 23 (n 33279899647 16 (n 31665146047 23 (n 29393645053 23 (n 29388898303 23 (l 29387097247 23) (l 29393485567 23)) (n 31661376511 23 (l 31413968281 23) (l 31662343351 23))) (n 33252180487 23 (n 31689408511 16 (l 31686298663 23) (l 33032466127 23)) (n 33277345663 23 (l 33273350167 23) (l 33279377503 23)))) (n 36736999423 23 (n 35849892751 23 (n 33285865471 23 (l 33285860863 4) (l 35606688847 23)) (n 36724350847 23 (l 35855636863 23) (l 36736072831 1))) (n 37027315711 1 (n 37018400767 23 (l 37011348511 23) (l 37025742847 23)) (n 37036552183 23 (l 37036508671 16) .empty)))) (n 38646048751 23 (n 37438226431 23 (n 37408488001 23 (n 37043830783 23 (l 37038063583 4) (l 37363692031 23)) (n 37432000351 16 (l 37409530363 23) (l 37437308851 4))) (n 38319423487 23 (n 37928547511 23 (l 37630219903 23) (l 37966690303 23)) (n 38352713743 23 (l 38343596383 23) (l 38621040727 23)))) (n 39182374423 23 (n 38874111481 23 (n 38649765883 23 (l 38646837247 23) (l 38654619631 23)) (n 38880645631 23 (l 38878532353 23) (l 38883294847 16))) (n 42696529663 23 (n 42228566143 23 (l 39186755071 23) (l 42675617791 4)) (n 44089630723 4 (l 44051955967 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok13 : correct m13=true := by decide +kernel
private def m6 := (n 10562980717 23 m12 m13)
set_option maxRecDepth 100000 in
private theorem ok6 : correct m6=true := correct_node (by decide +kernel) ok12 ok13
private def m14 := (n 111022096777 16 (n 74011970623 4 (n 54563450911 23 (n 49928793853 23 (n 49358181127 23 (n 47848425727 23 (n 47815925887 23 (l 47635517911 23) (l 47816110207 16)) (n 49251846271 4 (l 48972951583 23) (l 49352355967 23))) (n 49909858303 23 (n 49742495743 23 (l 49538723371 16) (l 49872499147 23)) (n 49917809023 4 (l 49914314623 23) (l 49928699647 23)))) (n 51342474751 16 (n 51130435711 23 (n 51095011327 23 (l 51094359361 23) (l 51103302463 23)) (n 51136564207 23 (l 51130655167 23) (l 51342344191 16))) (n 51528073213 23 (n 51399114751 23 (l 51371835391 1) (l 51528039391 4)) (n 51539509183 23 (l 51533242351 1) (l 53780889727 23))))) (n 58770244747 23 (n 55565484031 23 (n 55517315551 23 (n 55084170247 23 (l 55084124527 23) (l 55510916023 23)) (n 55517857663 23 (l 55517746057 23) (l 55528030561 23))) (n 56337783871 16 (n 55859768191 23 (l 55565606911 23) (l 56108253037 23)) (n 57981944347 23 (l 57525915583 4) (l 58309980661 23)))) (n 66496305367 23 (n 63330292183 23 (n 58785265663 23 (l 58777796023 23) (l 58786971391 16)) (n 66034733047 23 (l 66026856991 16) (l 66043741927 23))) (n 68718952447 23 (n 66537655423 23 (l 66496385407 23) (l 66571722487 23)) (n 73509367423 23 (l 73459426867 1) .empty))))) (n 84503658367 23 (n 76638846967 16 (n 74828417023 23 (n 74051485567 23 (n 74036805631 23 (l 74021283967 16) (l 74051452927 23)) (n 74087366623 23 (l 74077683703 23) (l 74087962111 4))) (n 75903271111 16 (n 75260440063 23 (l 74876715007 23) (l 75894513217 23)) (n 75925552903 23 (l 75904950271 16) (l 75933371263 23)))) (n 77766541183 23 (n 77294501887 16 (n 76705415167 1 (l 76688253247 16) (l 77242155103 23)) (n 77299679227 23 (l 77295254527 16) (l 77309312767 23))) (n 84448231423 23 (n 83265052687 23 (l 78368798407 16) (l 83273449471 23)) (n 84489447463 23 (l 84457057543 23) .empty)))) (n 102255179743 23 (n 95673069823 23 (n 88180882423 23 (n 87415600123 23 (l 85405951711 16) (l 88171311127 23)) (n 88181044927 23 (l 88181042623 4) (l 95211045637 23))) (n 98771621887 23 (n 98507423743 23 (l 95697239551 23) (l 98704523647 23)) (n 99837544063 23 (l 98783492671 23) (l 99837544447 23)))) (n 103056078847 23 (n 102731128831 23 (n 102680748031 23 (l 102273100507 23) (l 102693339103 23)) (n 102743670751 23 (l 102741573631 23) (l 103043468053 23))) (n 103066238971 23 (n 103058112511 4 (l 103057457311 4) (l 103066237927 23)) (n 111013473343 23 (l 103078920187 1) .empty)))))) (n 205621428223 23 (n 151809916927 23 (n 132975995743 23 (n 116632443391 1 (n 112599227263 23 (n 111132278527 23 (l 111111176191 23) (l 111719536237 16)) (n 115938086911 23 (l 115844497423 23) (l 115962537727 23))) (n 117561997327 23 (n 116654798851 23 (l 116643660031 16) (l 117561885211 23)) (n 132053714047 1 (l 126660584383 23) (l 132053729791 23)))) (n 148101398527 1 (n 136348565503 23 (n 133110050911 23 (l 133009506823 4) (l 133143444991 23)) (n 137422045183 4 (l 137412739231 1) (l 137437872127 23))) (n 149727862783 23 (n 148174798831 23 (l 148146225151 1) (l 148176109567 23)) (n 149752643071 1 (l 149730295807 23) (l 149752901503 23))))) (n 176361764863 23 (n 154617118723 23 (n 153410830333 4 (n 153410568463 23 (l 153402441727 23) (l 153410828287 16)) (n 154597851391 23 (l 154432049311 23) (l 154599358447 23))) (n 155539472383 23 (n 155524923391 23 (l 154618625983 23) (l 155533180927 23)) (n 168880779103 23 (l 156765068191 23) (l 170811903277 23)))) (n 197432771551 23 (n 196022902783 23 (n 191191965823 23 (l 191189141503 23) (l 191346245263 23)) (n 197398126591 23 (l 196761688063 23) (l 197410160641 23))) (n 199715975167 23 (n 199699134463 4 (l 197530812691 1) (l 199715176447 23)) (n 204547555327 23 (l 204501909511 23) .empty))))) (n 266286886783 23 (n 231676571647 23 (n 206158036927 23 (n 206132150143 23 (n 206114652481 23 (l 206091064351 23) (l 206116487167 23)) (n 206157807103 23 (l 206133264223 23) (l 206157840373 4))) (n 222262458367 23 (n 220336498111 1 (l 220336308223 23) (l 222113133091 23)) (n 224404331911 16 (l 223415197471 23) (l 225351135487 23)))) (n 264206557183 23 (n 231925075903 23 (n 231876273151 23 (l 231726891007 23) (l 231876329407 23)) (n 235123963903 23 (l 234536936863 23) (l 235149160447 23))) (n 266239213567 23 (n 266218004677 23 (l 265985982463 4) (l 266239197151 23)) (n 266286399487 16 (l 266285936767 16) .empty)))) (n 303428384767 23 (n 274842779647 23 (n 272696870911 23 (n 266286891007 16 (l 266286886903 4) (l 266287972351 23)) (n 274825478461 23 (l 272729643007 23) (l 274842255487 23))) (n 296301175297 23 (n 293837728003 23 (l 274842779713 23) (l 296085092383 23)) (n 298909540351 1 (l 298909534207 23) (l 299456003071 23)))) (n 313475201023 23 (n 306821656447 16 (n 306555127807 23 (l 303729932287 16) (l 306766326847 16)) (n 309198123007 16 (l 306821660671 23) (l 311066329087 23))) (n 349664135167 23 (n 313498161247 23 (l 313496591623 23) (l 313532612461 1)) (n 352685244511 23 (l 352415348737 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok14 : correct m14=true := by decide +kernel
private def m15 := (n 2113652392447 1 (n 824395186753 23 (n 592437051391 23 (n 440732499967 16 (n 395133943807 16 (n 393476839423 23 (n 382788419071 4 (l 382398836737 1) (l 391783612543 23)) (n 395086495711 4 (l 395083997701 23) (l 395133870463 23))) (n 412224585727 23 (n 412199034943 23 (l 399029305327 23) (l 412224315127 23)) (n 412313713663 23 (l 412249747423 23) (l 412316045311 23)))) (n 528911116687 23 (n 463855554751 23 (n 450698346367 23 (l 444227068927 16) (l 450703130623 23)) (n 470298317791 16 (l 470247931903 23) (l 528412073983 23))) (n 532573779967 16 (n 532373602687 23 (l 532309041223 23) (l 532476330367 23)) (n 549686607871 23 (l 532574420743 23) (l 592294445023 23))))) (n 666472143871 4 (n 617859451903 23 (n 607466960767 23 (n 607400837503 23 (l 598625468431 23) (l 607402014721 23)) (n 613609766911 23 (l 613110775807 23) (l 617802986791 23))) (n 621985783711 23 (n 618462183487 23 (l 617937895423 23) (l 618465722383 23)) (n 622132717567 23 (l 622127715073 23) (l 627065224921 23)))) (n 818007638047 23 (n 790177513471 23 (n 765574808611 23 (l 704836009951 16) (l 765574811647 23)) (n 798860673007 16 (l 798057562111 23) (l 817520180863 23))) (n 818191268863 23 (n 818008162303 23 (l 818008032223 23) (l 818187075583 23)) (n 821674661887 23 (l 821546712703 23) .empty))))) (n 1236933804031 23 (n 1065151889407 16 (n 897732048607 23 (n 824632090591 1 (n 824528863363 23 (l 824464900087 23) (l 824627207167 23)) (n 889048727551 23 (l 884473593727 23) (l 893660790271 23))) (n 1064883451903 23 (n 933197898943 4 (l 901300224511 23) (l 1064070029311 23)) (n 1065139568671 23 (l 1064952529687 16) (l 1065147564031 23)))) (n 1197071679487 1 (n 1099503239167 23 (n 1099376361463 4 (l 1099374264577 23) (l 1099500093463 23)) (n 1184604161023 23 (l 1184340543487 23) (l 1185396883471 23))) (n 1227210170881 23 (n 1214933920951 23 (l 1198021148671 16) (l 1226220511231 23)) (n 1235874408511 16 (l 1227286642663 23) .empty)))) (n 1579462146193 23 (n 1254122061823 23 (n 1243971548737 23 (n 1236946976767 1 (l 1236941123323 23) (l 1236948877183 4)) (n 1244265435103 23 (l 1244199383071 23) (l 1253976162157 23))) (n 1410877620223 23 (n 1409365833727 16 (l 1254128058367 23) (l 1410740978047 23)) (n 1567134316543 4 (l 1523376730207 16) (l 1568183287807 23)))) (n 1648986424831 23 (n 1597721321467 23 (n 1597363684801 1 (l 1580535529471 4) (l 1597721243647 23)) (n 1636380434431 23 (l 1635040231423 23) (l 1648898342911 16))) (n 1776554098687 23 (n 1649262460927 23 (l 1649064538111 23) (l 1649264181181 23)) (n 2026401809407 16 (l 1855010183167 23) .empty)))))) (n 9954660190207 23 (n 3574643159551 23 (n 2473448144863 23 (n 2199006445567 23 (n 2129905321471 23 (n 2128155213823 23 (l 2128152109183 23) (l 2129202942751 23)) (n 2130295095223 23 (l 2129913577471 23) (l 2198746432261 16))) (n 2369211138043 23 (n 2368681086943 23 (l 2368247397181 16) (l 2369177779711 23)) (n 2370336555007 23 (l 2369678999551 23) (l 2471734157887 23)))) (n 3158923592191 4 (n 2488665047551 16 (n 2488379714551 23 (l 2473896378367 23) (l 2488530894847 23)) (n 2508253724671 23 (l 2507682726271 23) (l 3148186956247 23))) (n 3297192742933 4 (n 3192232869823 4 (l 3158948052991 23) (l 3272697970687 23)) (n 3298508931043 23 (l 3297838584841 4) (l 3298509717487 23))))) (n 6540127895551 1 (n 4787409956467 16 (n 4260607557631 23 (n 4259499997183 23 (l 4258921712767 23) (l 4260590256127 1)) (n 4397207655391 23 (l 4363147845631 16) (l 4740679204831 23))) (n 5015856746623 23 (n 4946795658751 23 (l 4859215594567 23) (l 4947721060543 23)) (n 5016478380097 1 (l 5015945465983 23) (l 6317847904261 16)))) (n 8521181560831 23 (n 7211250089983 4 (n 7050767923327 23 (l 6597011046463 23) (l 7205579915263 23)) (n 8521164783583 23 (l 7523553148927 23) (l 8521180512223 23))) (n 9887006326783 23 (n 8795010891703 23 (l 8727304620031 23) (l 8796067856383 23)) (n 9954123579391 23 (l 9953595097087 16) .empty))))) (n 40127572622407 23 (n 26382708629593 23 (n 14212571561983 23 (n 12545594753023 23 (n 11277366591487 23 (l 10032964356991 23) (l 12537075605503 23)) (n 12635768635393 23 (l 12633480101887 1) (l 12644150019103 23))) (n 19773861789823 23 (n 18962716819363 23 (l 17042360958943 23) (l 19619528179711 1)) (n 20066086682623 4 (l 19909320900607 23) (l 25266960203647 1)))) (n 34905199476481 23 (n 34084721913343 4 (n 26383967320063 23 (l 26382876803071 23) (l 28844694167551 23)) (n 34084726243327 23 (l 34084721917951 23) (l 34084860461023 23))) (n 35184094183423 23 (n 35177828993023 23 (l 34909394288767 23) (l 35184036545023 23)) (n 40120530616447 23 (l 39814380388351 23) .empty)))) (n 272571509379121 23 (n 70368206127103 23 (n 68169452484607 1 (n 52764746973151 23 (l 50543075723263 4) (l 57689559612991 4)) (n 70359751589887 16 (l 69818436895231 23) (l 70367987107381 23))) (n 105531641429503 23 (n 79095425944081 23 (l 70368542818303 23) (l 79632980246527 23)) (n 158172639805567 23 (l 105533520478207 23) (l 160511517711367 23)))) (n 562879086460927 23 (n 281474439839743 23 (n 272677775341567 23 (l 272677775310847 23) (l 272677776392191 1)) (n 321057386921983 23 (l 316659348799483 23) (l 321057395159551 23))) (n 1125761394137983 23 (n 844253131440127 16 (l 612984736980991 23) (l 1090711105568767 23)) (n 1125891048464383 23 (l 1125762467889151 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok15 : correct m15=true := by decide +kernel
private def m7 := (n 352721828863 4 m14 m15)
set_option maxRecDepth 100000 in
private theorem ok7 : correct m7=true := correct_node (by decide +kernel) ok14 ok15
private def m3 := (n 47599542271 23 m6 m7)
set_option maxRecDepth 100000 in
private theorem ok3 : correct m3=true := correct_node (by decide +kernel) ok6 ok7
private def m1 := (n 3335174431 23 m2 m3)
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

/-! In CBaquero's normalized minimum-73 equation the successor 74 has already
used the old factor 37. The prime set still has all four factors of three.
The realization lemma is reused from the minimum-61 proof in PR 106837. -/
namespace OMA.ElevenPair73
open Finset ElevenPartitionBridge ElevenCensusReplay ElevenReplaySound ElevenGuidedFullChunks

private abbrev forbidden : Finset ℕ := {3,5,7,11,17,19,37,43,67,83,257,331,661}

private theorem counts211 {R : Finset ℕ} (total : ∑ r ∈ R, cost r = 4)
    (small : ∀ r ∈ R, cost r ≤ 2) (two : count R 2 = 1) (j : ℕ) (hj : 0 < j) :
    ([2,1,1] : List ℕ).count j = count R j := by
  have sum := (partition_value R (fun r hr => (small r hr).trans (by decide))).trans total
  change count R 1 + 2*count R 2 + 3*count R 3 + 4*count R 4 + 5*count R 5 = 4 at sum
  have above (k : ℕ) (hk : 2 < k) : count R k = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨mem, e⟩ := Finset.mem_filter.mp hr
    exact (Nat.not_lt_of_ge (small r mem)) (by simpa only [e] using hk)
  rw [above 3 (by decide), above 4 (by decide), above 5 (by decide)] at sum
  by_cases j1 : j = 1
  · subst j
    have one : count R 1 = 2 := by omega
    rw [one]; decide
  by_cases j2 : j = 2
  · subst j; rw [two]; decide
  have zero := above j (by omega)
  simp [zero, Ne.symm j1, Ne.symm j2]

private def root211 (L : List ℕ) (z m : ℕ) : Node :=
  ⟨L, [2,1,1], denominator 4 L.toFinset, z, m+1⟩

private theorem realize211 {L : List ℕ} {z m a : ℕ} {R : Finset ℕ}
    (min4 : 4 ≤ m) (nd : L.Nodup)
    (old : ∀ r ∈ L.toFinset, r.Prime ∧ 5 ≤ r)
    (known : ∀ r ∈ L.toFinset, r ≤ m ∨ r ∈ forbidden)
    (pr : ∀ r ∈ R, m < r ∧ r.Prime ∧ r ≠ 2 ∧ r ∉ forbidden)
    (bal : (2^a+1)*2^z*(∏ r∈R,(r+1)) = 2^(a+1)*denominator 4 L.toFinset*(∏ r∈R,r))
    (no257 : ∀ r ∈ R, ¬257 ∣ r+1) (total : ∑ r∈R,cost r = 4)
    (small : ∀r∈R,cost r ≤ 2) (two : count R 2 = 1) : Realizes true a (root211 L z m) R := by
  have ds : Disjoint L.toFinset R := by
    apply disjoint_left.mpr
    intro r hr hR
    rcases known r hr with h|h
    · exact (Nat.not_le_of_gt (pr r hR).1) h
    · exact (pr r hR).2.2.2 h
  have st : State a z 4 L.toFinset R :=
    ⟨old,fun r hr => ⟨(pr r hr).2.1, by have := (pr r hr).1; omega⟩,ds,no257,total,bal⟩
  refine ⟨st, rfl, nd, (show 0 ∉ ([2,1,1] : List ℕ) by decide), counts211 total small two,
    (show ([2,1,1] : List ℕ).sum ≤ 5 by decide),
    fun r hr => (pr r hr).1, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro r hr hR
    exact (pr r hR).2.2.2 ((show (excluded true).toFinset ⊆ forbidden by decide) hr)
  · change 2 ≤ m+1; omega


theorem finish {fuel : ℕ}
    (done : Closed true (fuel, ⟨[23,31,73],[2,1,1],1083504033,31,74⟩)) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H4 := by
  refine ⟨261,?_⟩
  intro a S _ high _ primes balance blocked total small two _
  exfalso
  apply close done a S high
  change Realizes true a (root211 [23,31,73] 31 73) S
  apply realize211 (by decide) (by decide) (by decide) (by decide) primes
    _ (fun r hr => (blocked r hr).2.2) total small two
  simpa only [show denominator 4 ([23,31,73] : List ℕ).toFinset = 1083504033 by decide]
    using balance
end OMA.ElevenPair73


/- Each prefix-code symbol gives the child count and scan scale of a node.
Six exceptional cuts retain their explicit prices. References name earlier,
individually certified subtrees. The kernel checks every decoded tree. -/

end LTSPair73
