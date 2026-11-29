import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1

/-! Bound the prime index in the 61, 73, 127 balance except at minimum 383. RGerhardt-Pressmind registered the fourteen-value classification and the original balance in PR 76219, then excluded eleven of these minima in public research. This checks all thirteen non-383 minima directly, including 191 and 281, with the finite prime forests developed in PR 67114. -/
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

/-! Checked dyadic rows used in the 61, 73 and 127 branch.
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

def rr32 : Cache := (r 1523 1074790699 (r 423 81932 (r 127 2147483704 (r 27 1133966 (r 3 2306424650881710008 (l 1 147573952727157844939) (l 9 562950090269356)) (r 61 35186562075184 (l 47 1049654) (l 73 33693750))) (r 219 8233 (r 183 137707521066 (l 141 17592186773926) (l 191 59)) (r 381 8732713391 (l 281 17592186044713) (l 383 17592190517543)))) (r 761 17661173956650 (r 563 89130268 (r 487 34359740455 (l 431 4384) (l 549 403094)) (r 657 4501129988134 (l 573 4506073529586224) (l 751 134742557))) (r 1143 137472771103 (r 1097 5313556 (l 843 4416367310116) (l 1123 33562666)) (r 1151 65851 (l 1149 277562263713) (l 1461 6425))))) (r 4583 281475044086828 (r 3369 2654882 (r 2283 275146368037 (r 1723 8224 (l 1719 164363) (l 1951 593385103911)) (r 2867 274962845990 (l 2529 18421654045) (l 2927 1052))) (r 3453 262160 (r 3431 301 (l 3371 68719476766) (l 3447 71827478)) (r 4453 8224 (l 4383 34603028) (l 4569 2147648154)))) (r 6737 17179870493 (r 5969 4415226380328 (r 5843 333082 (l 4603 50) (l 5853 542122018)) (r 6091 34930296870 (l 6007 524315) (l 6143 299067164082477))) (r 8601 8388891 (r 7747 8796093546661 (l 6849 413459858593) (l 8191 149533581387953)) (r 8977 40 (l 8781 1773588) .nil)))))
def rr33 : Cache := (r 20513 4260130 (r 13943 299067179799599 (r 13163 5324821 (r 10107 289 (r 9271 8933534073518 (l 9137 4461607) (l 9343 2097194)) (r 11467 28 (l 10293 20509) (l 11651 40))) (r 13723 37383395344424 (r 13487 16793633 (l 13359 8854) (l 13707 527378)) (r 13807 134217751 (l 13749 100680731) (l 13809 34506909)))) (r 17907 524314 (r 16381 131113 (r 15583 8221 (l 15493 8232) (l 15607 2081)) (r 17551 34087447 (l 17141 65568) (l 17559 175095955615))) (r 18287 17055763 (r 18047 21747532833 (l 18013 534) (l 18273 18259969311)) (r 18541 43497594912 (l 18429 100671659) (l 20231 65813))))) (r 34401 100883 (r 26931 2164265627 (r 23371 33556505 (r 23241 34393294878 (l 21023 16781334) (l 23363 4311748638)) (r 24571 2199560128679 (l 24257 1099511890988) (l 24573 1077936671))) (r 28029 2147493926 (r 27813 2097177 (l 26951 18) (l 27959 16408)) (r 31231 36 (l 28031 68720594977) (l 31463 1049614)))) (r 36857 85916451871 (r 36527 17 (r 35551 134349338 (l 34953 33619999) (l 35687 1055)) (r 36671 269484315 (l 36551 4374) (l 36767 28))) (r 46479 2630291 (r 41169 134513694 (l 40461 8388632) (l 41829 69206042)) (r 46751 1048853 (l 46749 134791319) .nil)))))
def rr16 : Cache := (r 9007 524433 rr32 rr33)
def rr34 : Cache := (r 84093 268513815 (r 70089 4230299 (r 53951 65563 (r 49141 2717919269 (r 48641 30 (l 46831 34078739) (l 48767 4294971427)) (r 51423 8216 (l 49143 1610613282) (l 53861 281))) (r 55623 8214 (r 54737 17826069 (l 54097 8388771) (l 55553 35)) (r 61849 28 (l 61539 155) (l 69723 271631)))) (r 73727 16407 (r 72771 34116129 (r 70211 4295033123 (l 70207 32) (l 71581 137439094821)) (r 73327 39 (l 73091 280) (l 73713 270938137))) (r 82051 532 (r 80923 2228242 (l 74167 134742046) (l 81979 10871668766)) (r 84023 16777260 (l 83877 4196625) (l 84087 21497879))))) (r 107903 4195605 (r 95377 150 (r 93487 21 (r 92903 17449680924 (l 91697 274) (l 92957 16781335)) (r 93503 10 (l 93497 4371) (l 93693 1319702))) (r 106871 19 (r 106653 1065232 (l 98047 32) (l 106867 25)) (r 107623 33554463 (l 107061 8590559773) (l 107791 139287)))) (r 142423 26 (r 131071 38280597403109432 (r 111179 34 (l 108193 33) (l 125779 8730)) (r 137569 10526742 (l 136847 277) (l 140407 2069))) (r 145923 17434 (r 143743 531 (l 142621 8589935133) (l 144383 268517669)) (r 146191 536871067 (l 146177 275167396136) .nil)))))
def rr35 : Cache := (r 246153 33568531 (r 213671 69905 (r 183487 142639263 (r 147429 32798 (r 146683 35660318 (l 146301 33687700) (l 147423 546)) (r 161853 270863 (l 149503 536870957) (l 166659 8589976095))) (r 194911 8798240514091 (r 187003 8211 (l 184617 4110) (l 190753 536870938)) (r 196583 1074005022 (l 195071 268439579) (l 209291 22)))) (r 219981 139919 (r 216341 268435745 (r 215443 26 (l 215401 26) (l 215447 1048604)) (r 218947 8914965 (l 218821 149) (l 219841 2199560651307))) (r 223087 8421414 (r 220543 26 (l 219983 268451868) (l 222501 134777751)) (r 246083 17104915 (l 245937 525466) .nil)))) (r 292381 2282225695 (r 286277 17842459 (r 279563 262174 (r 249727 557090 (l 247777 2068) (l 262111 137573171372)) (r 280843 536870942 (l 280783 2097175) (l 284407 134219797))) (r 290893 33554453 (r 288751 2199023255587 (l 288721 2078) (l 288767 17448566813)) (r 292363 23 (l 292223 65554) (l 292367 16781337)))) (r 336019 10737549343 (r 321183 22 (r 294141 657428 (l 293311 34493988896) (l 294911 20)) (r 333537 14 (l 322869 33554580) (l 334559 35))) (r 366973 137975832608 (r 365737 19 (l 364109 278549) (l 366787 2068)) (r 374723 1090785312 (l 371551 2629662) .nil)))))
def rr17 : Cache := (r 146203 131091 rr34 rr35)
def rr8 : Cache := (r 46821 33554452 rr16 rr17)
def rr36 : Cache := (r 550461 285741209 (r 437769 262671 (r 427681 8726 (r 393143 17179869215 (r 384977 1078214688 (l 374783 268440599) (l 388111 34362000030)) (r 410541 4241 (l 393213 50397211) (l 427269 270359))) (r 431229 1033 (r 428117 20752 (l 427963 131091) (l 429439 33554586)) (r 435737 268436758 (l 431611 524310) (l 437641 16)))) (r 499423 8224 (r 444643 29 (r 439961 24 (l 439121 16777500) (l 441887 4362355745)) (r 448439 4456473 (l 445001 4375) (l 448509 536920092))) (r 524221 8623489065 (r 499711 695784710188 (l 499651 10746331164) (l 499977 134512795)) (r 547387 524435 (l 524287 34359740592) (l 547597 524311))))) (r 597943 29 (r 582041 268435486 (r 569923 28 (r 559057 145 (l 557357 85899345952) (l 565531 22)) (r 570991 524314 (l 569983 24) (l 577531 149))) (r 584707 27 (r 584447 65552 (l 582167 4194320) (l 584581 134217755)) (r 584767 27 (l 584733 17104922) (l 589711 32915)))) (r 669261 16786070 (r 655321 2129945 (r 646203 530 (l 645737 275) (l 649023 16925458)) (r 658703 17056790 (l 656407 557204) (l 658751 17))) (r 741701 65553 (r 733529 67108891 (l 728171 276) (l 737811 136319512)) (r 749181 32917 (l 747871 2097173) .nil)))))
def rr37 : Cache := (r 984551 15 (r 854603 1048603 (r 786333 270540838 (r 776221 8589975584 (r 769907 72630560 (l 762889 534548) (l 770047 576460752446029877)) (r 780287 16793619 (l 780161 68719481124) (l 786271 2156003360))) (r 837103 131090 (r 822707 16777490 (l 786431 33) (l 837091 131220)) (r 842349 13 (l 839101 32788) (l 850523 22)))) (r 872679 2066 (r 863231 16847128 (r 858831 1048851 (l 856487 17104920) (l 858877 22)) (r 866163 2113558 (l 865363 25) (l 871427 16401))) (r 890003 70682 (r 879173 65561 (l 875911 8398994) (l 879933 8211)) (r 896927 67109157 (l 892351 8224) .nil)))) (r 1140079 32 (r 1100919 524316 (r 1040257 8388635 (r 1003677 4457618 (l 999241 34838) (l 1008057 1064981)) (r 1048573 537002020 (l 1048447 8913066) (l 1100867 16404))) (r 1124169 67109399 (r 1114653 131097 (l 1100921 65815) (l 1118113 131097)) (r 1137559 2129942 (l 1130989 2576) (l 1139311 169871893)))) (r 1164333 1035 (r 1154931 16 (r 1149943 2097688 (l 1145107 8388758) (l 1154837 17039386)) (r 1155071 287 (l 1155061 8220) (l 1163381 30))) (r 1179383 268439577 (r 1173463 22 (l 1173313 8228) (l 1178623 9007199825166388)) (r 1186561 2693267487 (l 1179421 2197) .nil)))))
def rr18 : Cache := (r 749543 1052695 rr36 rr37)
def rr38 : Cache := (r 1726183 536870936 (r 1498953 1180693 (r 1333929 4227094 (r 1312813 131088 (r 1251293 1042 (l 1231623 1036) (l 1283889 12)) (r 1317431 16777496 (l 1317363 37753365) (l 1317457 19))) (r 1484711 17830167 (r 1467857 17825810 (l 1345317 1040) (l 1479677 23)) (r 1498269 6291614 (l 1495231 524819) (l 1498831 10260)))) (r 1642791 133138 (r 1572511 571746046453803 (r 1564481 268435486 (l 1499133 268501014) (l 1568767 8390693)) (r 1572663 4630511645 (l 1572607 524324) (l 1572861 2181202074))) (r 1709949 67248148 (r 1705499 4457490 (l 1696593 1065742) (l 1709769 278547)) (r 1712973 4117 (l 1712849 14) (l 1723583 21))))) (r 1793983 538 (r 1756483 536870941 (r 1742947 134217751 (r 1732279 537 (l 1726447 2147483805) (l 1742821 32919)) (r 1746123 82961 (l 1745167 26) (l 1753743 2113555))) (r 1780003 8214 (r 1759847 4111 (l 1758727 8830452760615) (l 1770761 1168231104550)) (r 1793683 131605 (l 1784513 1090519072) (l 1793829 4194962)))) (r 2190197 262164 (r 1994623 139282 (r 1982089 26 (l 1965963 1057044) (l 1983103 28)) (r 2096893 33 (l 2080387 526368) (l 2176907 327699))) (r 2279863 529 (r 2225103 523 (l 2190973 29) (l 2227447 16)) (r 2290591 33562650 (l 2290213 8589934620) .nil)))))
def rr39 : Cache := (r 3120517 152 (r 2596089 4247058 (r 2339327 19 (r 2309721 8342 (r 2301671 4295032860 (l 2292049 2097686) (l 2309627 16416)) (r 2328663 17426 (l 2310141 2415921307) (l 2334767 17))) (r 2358841 2097689 (r 2352769 655504 (l 2340483 274882175266) (l 2358813 8592036891)) (r 2373247 156 (l 2358911 29) (l 2563809 645947417)))) (r 2959163 262177 (r 2625383 72369436 (r 2605151 65810 (l 2596091 16) (l 2621093 86042)) (r 2677053 1048594 (l 2637519 2229267) (l 2912683 18))) (r 2997723 1123346 (r 2996537 1065237 (l 2967101 23) (l 2997601 536870936)) (r 3104887 161 (l 3079627 31) .nil)))) (r 3446977 32790 (r 3145719 655517 (r 3128771 27 (r 3120771 1704472 (l 3120643 27) (l 3121087 25)) (r 3145327 32793 (l 3137153 68227095) (l 3145341 151003287))) (r 3425951 280 (r 3299729 262170 (l 3145721 68719480864) (l 3299917 146)) (r 3435321 65550 (l 3435277 143) (l 3446369 67109919)))) (r 3490143 67179028 (r 3452923 26 (r 3452671 536870935 (l 3449829 4210833) (l 3452893 8209)) (r 3485641 8552470 (l 3464511 19) (l 3485849 18))) (r 3559683 33554452 (r 3519939 134622231 (l 3519743 17) (l 3550793 271)) (r 3559991 65565 (l 3559937 67110166) .nil)))))
def rr19 : Cache := (r 2291969 16400 rr38 rr39)
def rr9 : Cache := (r 1195813 536879136 rr18 rr19)
def rr4 : Cache := (r 374771 26 rr8 rr9)
def rr40 : Cache := (r 4717631 15 (r 4472947 18 (r 3966337 32787 (r 3587707 8390680 (r 3587439 8592031771 (l 3587293 25) (l 3587657 266256)) (r 3753879 32782 (l 3587711 22) (l 3949081 26))) (r 4366441 2105874 (r 4194271 2097707 (l 3995647 22) (l 4353533 15)) (r 4454133 139285 (l 4378823 82192) (l 4457821 12)))) (r 4657217 272 (r 4603061 22 (r 4493023 8212 (l 4485693 4198416) (l 4524187 19)) (r 4620281 30 (l 4619441 4294967326) (l 4620283 30))) (r 4693443 4210960 (r 4681471 10518550 (l 4680839 262168) (l 4693061 16777241)) (r 4706301 11018275 (l 4705537 2067) (l 4717533 12306))))) (r 5353539 139586470047 (r 5192183 19 (r 5125403 4118 (r 4718583 1551 (l 4717821 557207) (l 4746493 8213)) (r 5169169 8914971 (l 5165521 35347) (l 5178549 530))) (r 5269449 176457750 (r 5225413 28 (l 5210021 1052696) (l 5228463 4263952)) (r 5275033 19 (l 5269723 2097683) (l 5352871 33718292)))) (r 6160337 16412 (r 5946267 71690 (r 5381049 2097299 (l 5353921 18) (l 5933819 16395)) (r 5996527 34493990941 (l 5965121 24) (l 6152191 8522258))) (r 6241161 33425 (r 6240907 8388630 (l 6209773 2097181) (l 6241033 20)) (r 6290047 160 (l 6273923 263187) .nil)))))
def rr41 : Cache := (r 7995331 536872988 (r 7070191 2149589148 (r 6851777 262164 (r 6565003 14 (r 6291437 16846874 (l 6290681 19) (l 6530721 65809)) (r 6599773 18 (l 6582143 21) (l 6781919 22))) (r 6905013 2113815 (r 6870639 51216 (l 6870319 526359) (l 6894101 17825811)) (r 6979909 545259543 (l 6971791 2069) (l 7026641 27)))) (r 7856479 2061 (r 7120031 18 (r 7070593 536879641 (l 7070207 16410) (l 7101203 266257)) (r 7691427 1175 (l 7157503 531) (l 7815453 69648))) (r 7898089 8388626 (r 7876149 8213 (l 7863279 16404) (l 7876711 14)) (r 7977547 15 (l 7928863 33554453) .nil)))) (r 9355789 15 (r 9162367 23 (r 8916797 17429 (r 8775911 1048593 (l 7995391 167905442) (l 8807363 1040)) (r 9119683 139801 (l 8980453 8209) (l 9160817 66592))) (r 9239071 32795 (r 9199543 22 (l 9198493 23) (l 9238881 10256)) (r 9314497 143 (l 9312529 32) (l 9314661 8388625)))) (r 9412511 16777492 (r 9385931 16842779 (r 9361551 2105361 (l 9357311 18) (l 9361929 540691)) (r 9388031 25 (l 9386313 12820) (l 9411459 133266))) (r 9437157 4194451 (r 9435263 4476950 (l 9427841 25) (l 9435641 20)) (r 9492991 538968089 (l 9437163 16652) .nil)))))
def rr20 : Cache := (r 6290679 163987 rr40 rr41)
def rr42 : Cache := (r 12580093 36 (r 10753793 16 (r 10501531 8388633 (r 10420603 25 (r 10332527 17039383 (l 9989831 65550) (l 10358013 15)) (r 10457547 16 (l 10456923 12) (l 10485089 1073741850))) (r 10670921 33 (r 10539247 2061 (l 10538903 262161) (l 10539959 18)) (r 10707077 68162581 (l 10679049 280592) (l 10735107 540947)))) (r 11992703 4112 (r 11889571 34078747 (r 11737169 67109910 (l 10762317 25429272) (l 11737183 131096)) (r 11961847 140 (l 11961473 4117) (l 11986147 32787))) (r 12474367 2155872285 (r 12451969 545784343 (l 12319217 16413) (l 12465941 23)) (r 12482321 19 (l 12474893 20) (l 12484543 21))))) (r 13785617 86038 (r 13608307 32784 (r 13196801 17 (r 12582813 8606736411 (l 12581357 67108890) (l 13139461 654)) (r 13394551 32918 (l 13199621 1048594) (l 13410301 524820))) (r 13703803 16 (r 13668121 163862 (l 13651097 71303448) (l 13703527 524306)) (r 13741061 1048848 (l 13740511 8388626) (l 13741249 14)))) (r 14351863 14 (r 14165897 4375 (r 14079183 4261136 (l 13809183 18874388) (l 14140381 661)) (r 14229389 16401 (l 14228503 23) (l 14349463 16))) (r 16048393 2199023387173 (r 15988771 22 (l 15724273 2097172) (l 15990781 36)) (r 16777183 45 (l 16646017 32922) .nil)))))
def rr43 : Cache := (r 20768689 34831 (r 18723483 8206 (r 18336641 14 (r 17891971 15 (r 17614787 15 (l 17611981 2097168) (l 17832443 4194321)) (r 18238903 525 (l 18228193 2097167) (l 18241217 1048))) (r 18481011 527 (r 18477721 8396820 (l 18395863 131095) (l 18480127 23)) (r 18711551 4118 (l 18711487 18) (l 18723099 1042)))) (r 18874367 65812 (r 18854531 1114135 (r 18775423 17 (l 18771967 34846) (l 18821769 1040)) (r 18870727 16 (l 18870141 8716) (l 18874311 1179666))) (r 20408099 1043 (r 19134103 8221 (l 18986881 536) (l 20020687 18)) (r 20664863 4113 (l 20501539 32914) .nil)))) (r 23986111 535 (r 23302849 33296 (r 21078527 67126295 (r 21005311 167774241 (l 20898221 13) (l 21076633 12)) (r 21079923 278797 (l 21078823 33554461) (l 21411703 2097170))) (r 23674771 8205 (r 23483597 262156 (l 23472881 1114138) (l 23486417 16777499)) (r 23982271 545292444 (l 23923693 8719) (l 23985993 24592)))) (r 24966167 66575 (r 24948263 285 (r 24638387 274877906979 (l 23986173 275) (l 24641489 35)) (r 24952831 536870941 (l 24948607 2081) (l 24966041 19))) (r 26786381 1048591 (r 25100287 151 (l 25034561 16777251) (l 25161727 35)) (r 26789101 35651604 (l 26789029 24) .nil)))))
def rr21 : Cache := (r 17552383 20 rr42 rr43)
def rr10 : Cache := (r 9568183 27 rr20 rr21)
def rr44 : Cache := (r 33292033 536870937 (r 28280761 10897 (r 27551207 83968021 (r 27359049 8 (r 27354779 16400 (l 27123223 13) (l 27355927 2063)) (r 27482451 134221845 (l 27481229 15) (l 27484049 1040))) (r 27915053 4115 (r 27620051 274 (l 27577153 533) (l 27717213 2376719)) (r 28103321 65553 (l 27919807 8390687) (l 28153369 2573)))) (r 31504593 15 (r 28480063 22 (r 28332049 142737432 (l 28280831 4119) (l 28332103 33554965)) (r 28703743 131091 (l 28555073 269549593) (l 28704549 2058))) (r 31977481 133140 (r 31959331 2754705 (l 31715329 26) (l 31975711 33562649)) (r 31981567 30 (l 31981507 2071) (l 33288097 26))))) (r 36957651 40980 (r 36457879 19 (r 35046017 1073741848 (r 33554167 2079 (l 33548287 30) (l 34931527 8388631)) (r 35670787 524430 (l 35668713 1550) (l 35791871 272))) (r 36671377 8390674 (r 36478903 131095 (l 36474523 19) (l 36482387 4113)) (r 36830951 21 (l 36673409 14) (l 36954737 1048597)))) (r 37417013 16405 (r 37250497 14 (r 36962257 26 (l 36962047 24) (l 37228001 16777249)) (r 37356287 1295 (l 37258607 1064987) (l 37397823 4194581))) (r 37539353 1298 (r 37423101 18882581 (l 37421311 2069) (l 37425151 150)) (r 37703173 538968101 (l 37547353 15) .nil)))))
def rr45 : Cache := (r 47966313 67175701 (r 42200303 1048592 (r 41321131 32780 (r 38268133 25 (r 37741471 134750229 (l 37741007 274) (l 37741567 24)) (r 38273023 570425376 (l 38272951 10873743390) (l 41003077 13))) (r 42006127 25 (r 41940497 68157466 (l 41682343 131084) (l 41973247 20)) (r 42155569 139295 (l 42010343 1327119) (l 42157783 16)))) (r 46972867 32792 (r 43005829 654 (r 42683611 657 (l 42674413 21) (l 42818969 262170)) (r 46964327 4112 (l 46605571 11012633) (l 46972543 8214))) (r 47589821 275 (r 47349481 2097167 (l 46972927 23) (l 47558527 16)) (r 47964541 134742037 (l 47962531 18) .nil)))) (r 50200543 25 (r 49891381 131095 (r 48892079 16404 (r 47972291 4113 (l 47970751 32783) (l 47972343 1049371)) (r 49277009 28 (l 49217527 148) (l 49282931 16777244))) (r 49938051 4112 (r 49929287 4111 (l 49929161 24) (l 49930303 24)) (r 50063201 16777248 (l 49938431 17) (l 50200193 16656)))) (r 54712547 16399 (r 50331549 3225419936 (r 50317313 20 (l 50200573 24) (l 50320351 8590100521)) (r 54433411 19 (l 52657149 6291985) (l 54678907 524301))) (r 55151441 4109 (r 55141903 17 (l 54815231 4109) (l 55145711 65557)) (r 55187589 38019092 (l 55154497 526486) .nil)))))
def rr22 : Cache := (r 37740279 278548 rr44 rr45)
def rr46 : Cache := (r 63962953 538 (r 56960643 13 (r 56561291 26 (r 56119649 1039 (r 55768367 1065234 (l 55395281 16777250) (l 55842097 14)) (r 56213431 131225 (l 56203211 19) (l 56315901 134418453))) (r 56663587 524430 (r 56561663 262160 (l 56561521 32790) (l 56564743 19)) (r 56908213 8215 (l 56664133 131091) (l 56951753 1295)))) (r 63015933 286 (r 57397783 526 (r 57260023 14 (l 57110527 524309) (l 57394049 4194328)) (r 57409463 278800 (l 57402309 131597) (l 62386019 21))) (r 63463423 2097684 (r 63455677 8388626 (l 63426721 21) (l 63463297 134217765)) (r 63926143 8220 (l 63831577 2062) (l 63955267 25))))) (r 73286911 41104 (r 70459331 65817 (r 66576067 2074 (r 64179629 262162 (l 63963007 34493958305) (l 66572383 20)) (r 67108351 2097694 (l 66584449 536870939) (l 70091843 1078984728))) (r 71896003 530 (r 71526881 15 (l 70966241 16) (l 71572093 21)) (r 72944593 13 (l 71896063 33685531) (l 72957463 26)))) (r 74845821 4294975515 (r 73912529 30 (r 73653191 13 (l 73530607 2073) (l 73908017 18)) (r 73924511 4115 (l 73924467 2063) (l 74841743 16409))) (r 75103683 275 (r 75074123 1049 (l 74850301 2075) (l 75090503 1048847)) (r 75485181 20 (l 75300861 33297) .nil)))))
def rr47 : Cache := (r 98553971 1048597 (r 86039479 8388759 (r 83872111 20 (r 80367087 20495 (r 76536631 32798 (l 76528513 33554967) (l 76545829 35652123)) (r 82660169 17 (l 82022849 15) (l 83586793 139283))) (r 84926813 4112 (r 84320183 18 (l 84300389 21) (l 84400417 524441)) (r 85366991 4374 (l 85366217 4363) (l 85665219 524305)))) (r 95929027 142639255 (r 95433341 15 (r 93945667 2067 (l 93945343 2097189) (l 95132671 14)) (r 95694787 144 (l 95444801 33) (l 95923171 8388760))) (r 95944701 18876436 (r 95944521 14 (l 95932443 272) (l 95944691 24)) (r 97795969 2105496 (l 97778189 19) .nil)))) (r 100650623 16782359 (r 99876099 655374 (r 99615751 526 (r 99356287 28 (l 98554111 34963) (l 99356671 2147491866)) (r 99793051 29 (l 99776671 2069) (l 99856417 23))) (r 100382767 18 (r 100126211 4295033117 (l 99876737 20) (l 100138817 272891944)) (r 100644861 4119 (l 100628483 84934676) (l 100646911 8220)))) (r 109924277 1048590 (r 108855293 67109141 (r 100663097 278549 (l 100662501 153092757) (l 107282347 2059)) (r 109630463 5132 (l 108866753 262158) (l 109901101 15))) (r 111677021 65562 (r 110480203 8208 (l 110308993 2097171) (l 111654971 1048592)) (r 111684003 15 (l 111679037 16) .nil)))))
def rr23 : Cache := (r 75938761 32788 rr46 rr47)
def rr11 : Cache := (r 55245823 2105363 rr22 rr23)
def rr5 : Cache := (r 26789201 16781330 rr10 rr11)
def rr2 : Cache := (r 3578369 21 rr4 rr5)
def rr48 : Cache := (r 140418791 16846867 (r 114793303 34 (r 113123071 43032 (r 112608893 266252 (r 112405093 525 (l 112251039 132240) (l 112426861 2198)) (r 112631423 18 (l 112630207 32791) (l 113123047 524439))) (r 113771783 14 (r 113327173 15 (l 113123327 17) (l 113328577 18)) (r 114220927 32802 (l 114220543 536) (l 114519991 527)))) (r 127860223 33562644 (r 114818303 17426 (r 114804399 4210704 (l 114800311 41943188) (l 114806623 131105)) (r 114819069 8912913 (l 114818853 4620) (l 126018381 16785815))) (r 128387143 15 (r 127926013 536879135 (l 127910473 8216) (l 128387071 20)) (r 133168771 131096 (l 133152769 2684487711) (l 140401931 65555))))) (r 147848793 9488 (r 146597887 21 (r 145816201 34112019 (r 140918601 8421523 (l 140917629 525) (l 140918781 2105360)) (r 146573071 33685651 (l 145929689 22) (l 146573821 16))) (r 147324647 65811 (r 147078977 285 (l 147052237 2065) (l 147306101 4113)) (r 147847807 15 (l 147822977 65810) (l 147848191 19)))) (r 150177761 25 (r 149685247 22 (r 149673197 4117 (l 149661961 131087) (l 149685121 8632533148)) (r 150157411 32911 (l 149790909 524306) (l 150175231 131097))) (r 150601629 16912 (r 150189603 4311875614 (l 150184063 8216) (l 150208321 131092)) (r 150862721 42 (l 150601719 2622999) .nil)))))
def rr49 : Cache := (r 191389573 17 (r 168602771 65554 (r 153064063 2236951 (r 150994647 275 (r 150964031 17 (l 150964027 18) (l 150966271 2062)) (r 151895047 23 (l 151887871 146) (l 153047683 24))) (r 165296671 17 (r 164045507 263182 (l 153073189 2066) (l 165284333 262160)) (r 167749951 33554456 (l 167213143 528) (l 168021983 13)))) (r 172077953 71320599 (r 168627967 16 (r 168622367 23 (l 168622229 16401) (l 168622417 2190)) (r 171313057 20 (l 168628223 20) (l 171313231 2097170))) (r 190228021 136316949 (r 172182147 278545 (l 172078957 524310) (l 187857247 32784)) (r 191389313 16793618 (l 190855031 11) .nil)))) (r 199621133 272912408 (r 191889021 8335 (r 191858053 28 (r 191846341 17 (l 191778429 8202) (l 191850367 23)) (r 191888859 133134 (l 191865801 13) (l 191888887 2062))) (r 197108221 19 (r 195591937 145 (l 191889371 17) (l 197096191 2129941)) (r 198712831 151 (l 197130737 28) (l 199233409 28)))) (r 200277443 1048 (r 199728201 524437 (r 199717149 262287 (l 199708897 2148007968) (l 199721089 2066)) (r 199753471 524303 (l 199753347 268) (l 200253377 268435487))) (r 201261061 15 (r 200777791 527 (l 200776643 1048593) (l 200801921 17825810)) (r 201325001 279 (l 201281407 34359740445) .nil)))))
def rr24 : Cache := (r 150961053 8718 rr48 rr49)
def rr50 : Cache := (r 255721471 151 (r 226246087 17 (r 220618561 33302 (r 218824873 14 (r 210275529 262163 (l 201326143 23) (l 218715437 4110)) (r 220616651 273 (l 219225241 12) (l 220617223 131090))) (r 224853721 8388761 (r 223358329 15 (l 220987111 10) (l 224812771 13)) (r 225213203 17 (l 225116993 17179869223) (l 225226951 2064)))) (r 229637487 4194320 (r 228400283 4194321 (r 226656823 131092 (l 226656751 8719) (l 227693069 15)) (r 229600621 2099345 (l 229566853 17) (l 229636607 1069075))) (r 252036761 271 (r 251584937 14 (l 229637851 144) (l 251616333 12301)) (r 255327769 2068 (l 255311743 8207) (l 255658267 14))))) (r 293322629 262160 (r 286334403 5131 (r 255852511 151 (r 255850531 8209 (l 255813121 2070) (l 255850591 8390802)) (r 266305411 41943188 (l 256773137 262165) (l 281836029 2066))) (r 291859471 17 (r 291791233 12 (l 287787081 143) (l 291859331 14)) (r 293146141 145 (l 292312217 18) (l 293195647 141)))) (r 300349601 4312793376 (r 295632209 4194327 (r 294613607 12 (l 293328551 4110) (l 294649013 271)) (r 299370241 33554581 (l 299317831 8214) (l 300314821 524430))) (r 301689761 32 (r 300378633 65557 (l 300367937 4194328) (l 300416451 524303)) (r 301940733 16843795 (l 301934583 15) .nil)))))
def rr51 : Cache := (r 400504843 27 (r 375780557 20 (r 335488253 17 (r 326565879 8331 (r 306151423 26 (l 303792127 20) (l 306181783 23)) (r 332298977 4195348 (l 328055723 262159) (l 333423641 15))) (r 337280659 524305 (r 337187833 20 (l 335524351 20) (l 337244833 8207)) (r 342593453 65805 (l 341390701 13) (l 342662781 164367)))) (r 383778743 18 (r 380530687 526355 (r 378772673 4115 (l 375783377 29) (l 378796153 131089)) (r 383777657 275 (l 383692867 32784) (l 383778039 1042))) (r 398982407 1310991 (r 397425151 133658 (l 391183873 18) (l 397425661 524314)) (r 399506313 67089 (l 399458671 141) .nil)))) (r 441902567 16397 (r 421212497 20492 (r 402513931 20 (r 401603459 4194320 (l 400506563 267286) (l 402497551 133143)) (r 402650111 65557 (l 402603647 262161) (l 402651967 134250530))) (r 437700863 1070102 (r 435421171 8340 (l 428625101 16842771) (l 437430683 16)) (r 441236931 145 (l 440823527 16397) (l 441237457 16)))) (r 450525693 4194837 (r 446715761 65552 (r 441973941 590349 (l 441918303 8206) (l 443108527 144)) (r 449707441 2197 (l 449704601 1048854) (l 450447761 15))) (r 453313429 2097169 (r 450552189 141 (l 450533283 393484) (l 451805157 524557)) (r 459124363 11 (l 455630081 15) .nil)))))
def rr25 : Cache := (r 303775741 139791 rr50 rr51)
def rr12 : Cache := (r 201325053 262421 rr24 rr25)
def rr52 : Cache := (r 591264371 280 (r 536866807 8388636 (r 511442941 24 (r 459275701 2576 (r 459182263 24 (l 459173431 23) (l 459201241 14)) (r 507707383 8211 (l 504073523 65548) (l 509533357 15))) (r 511703623 22 (r 511611391 17 (l 511595011 15) (l 511701181 17)) (r 532610821 526349 (l 511705021 32919) (l 532672417 25)))) (r 586391293 2228245 (r 579053971 32910 (r 575167361 16843038 (l 558809837 1034) (l 575168023 17)) (r 586292281 524303 (l 583663543 16) (l 586295249 17))) (r 588774301 13 (r 588208757 272 (l 586773521 4107) (l 588315907 18)) (r 589226933 11 (l 588775423 15) (l 589298587 20))))) (r 600832329 16400 (r 598802431 163861 (r 591392211 137230 (r 591288573 18 (l 591264511 2097685) (l 591291907 32782)) (r 598740481 8913045 (l 597700227 4294969370) (l 598766591 65556))) (r 600629647 16 (r 600621457 18 (l 599163267 11) (l 600629641 134217753)) (r 600702943 25 (l 600698393 273) (l 600760131 2060)))) (r 607501897 12 (r 602406887 15 (r 602308481 15 (l 600832711 8718) (l 602406527 13)) (r 603378371 268501014 (l 603319813 21) (l 603454337 68719477022))) (r 612228103 18 (r 607551487 12 (l 607551103 8212) (l 607576063 535)) (r 656050433 269 (l 612366631 21) .nil)))))
def rr53 : Cache := (r 805169153 273 (r 765534271 139280 (r 685252037 272 (r 672169951 8208 (r 670999807 14 (l 668852791 17) (l 672098047 524305)) (r 685172249 16397 (l 685094161 16) (l 685172963 14))) (r 751472237 65551 (r 688162309 557089 (l 685252801 13) (l 688166911 33686036)) (r 751566847 134217749 (l 751566707 4311748635) (l 760936387 16)))) (r 798355423 538 (r 782362799 16400 (r 767557533 65550 (l 767385673 19) (l 767557631 65805)) (r 794851327 32801 (l 788527601 279) (l 798353461 2129941))) (r 799014911 65550 (r 798489101 1052686 (l 798388583 1037) (l 798835969 33556499)) (r 804978721 16 (l 801105761 65562) .nil)))) (r 893433823 16 (r 882473671 534 (r 805300211 17 (r 805300003 14 (l 805203967 8388628) (l 805300007 65553)) (r 870842341 2684356633 (l 805304831 16781331) (l 882282449 19))) (r 886324097 40 (r 882474053 4113 (l 882473861 1048593) (l 883949567 275)) (r 892383407 18 (l 892324351 524) (l 893430371 20)))) (r 910013693 1296 (r 901103811 4108 (r 899414881 655376 (l 899302841 266) (l 900273151 131095)) (r 904984447 8912917 (l 904984351 131088) (l 906617407 2058))) (r 916159927 32785 (r 910628791 2097168 (l 910622773 15) (l 913764343 23)) (r 918396929 1035 (l 918346789 2064) .nil)))))
def rr26 : Cache := (r 664594949 15 rr52 rr53)
def rr54 : Cache := (r 1201519689 147467 (r 1172584529 26 (r 1073733343 2097178 (r 1023408163 21 (r 1015414657 2067 (l 1015407037 14) (l 1023279391 532496)) (r 1023410041 43034 (l 1023408223 529) (l 1073602561 145))) (r 1145090047 524307 (r 1144414489 131085 (l 1117619317 32781) (l 1145089987 12)) (r 1167319423 2097174 (l 1158199741 532493) (l 1167327013 20)))) (r 1197338273 20 (r 1178596051 8209 (r 1172783057 13 (l 1172781581 13) (l 1176624367 524305)) (r 1182728191 16 (l 1182601169 20) (l 1182789631 2105488))) (r 1201185967 12 (r 1197481951 19 (l 1197480961 2097174) (l 1201169587 23)) (r 1201398403 8210 (l 1201254713 1064983) (l 1201398977 65554))))) (r 1331606303 1043 (r 1215159241 32781 (r 1206762497 67108893 (r 1204813751 14 (l 1201664467 145) (l 1206496933 13)) (r 1207492653 11 (l 1206907523 4194581) (l 1214929627 16))) (r 1224734359 30 (r 1224579073 544 (l 1224512503 17) (l 1224596353 18)) (r 1281323971 20 (l 1224734431 23) (l 1323345833 5243927)))) (r 1521865027 16 (r 1349049271 141 (r 1342897999 524816 (l 1342088431 10771) (l 1344339967 140)) (r 1502941607 262156 (l 1370353591 18) (l 1503133649 22))) (r 1534865347 2061 (r 1527108221 14 (l 1522122751 524308) (l 1527119681 268439574)) (r 1535115063 11 (l 1534865407 15) .nil)))))
def rr55 : Cache := (r 1798832081 1052951 (r 1610416127 269 (r 1596784781 20 (r 1577045849 67108887 (r 1576769489 21 (l 1564725551 13) (l 1576865791 2066)) (r 1596516001 12 (l 1577046271 10394) (l 1596518101 8206))) (r 1610251231 2071 (r 1597671811 131092 (l 1596976679 22) (l 1610147873 268435478)) (r 1610407423 8206 (l 1610283007 25) (l 1610409967 17)))) (r 1764662561 17 (r 1741859453 262157 (r 1610600421 8207 (l 1610600063 17) (l 1689176719 8429586)) (r 1758782341 144 (l 1749716047 16) (l 1758801617 1294))) (r 1784648191 15 (r 1764947721 172559 (l 1764852223 20) (l 1764948487 2191)) (r 1798828697 1048596 (l 1798602251 14) .nil)))) (r 2045625097 14 (r 1821248311 10252 (r 1809969151 2097175 (r 1802108829 9 (l 1800937471 2097167) (l 1809960161 68719476769)) (r 1810070657 16 (l 1809972991 13) (l 1821053473 33685523))) (r 1836806071 15 (r 1822728189 33816595 (l 1821556663 13) (l 1827305617 32782)) (r 2016509853 65550 (l 2016294141 143) (l 2030829187 144)))) (r 2130702241 134217757 (r 2046816223 131097 (r 2046445507 13 (l 2045763583 2097168) (l 2046804187 23)) (r 2064500733 147474 (l 2046820351 524310) (l 2130434143 24))) (r 2147483647 44 (r 2147205121 8205 (l 2147074051 144) (l 2147477503 2097182)) (r 2288855609 11 (l 2246704871 4106) .nil)))))
def rr27 : Cache := (r 1564540559 17 rr54 rr55)
def rr13 : Cache := (r 918454269 2064 rr26 rr27)
def rr6 : Cache := (r 459143049 131087 rr12 rr13)
def rr56 : Cache := (r 2683999231 32785 (r 2402797763 4194332 (r 2365579261 19 (r 2334654403 523 (r 2333199361 10260 (l 2300669443 17) (l 2334654391 663575)) (r 2365056497 276 (l 2352970447 143) (l 2365057483 131089))) (r 2395066269 1041 (r 2382604097 1297 (l 2365582803 1038) (l 2384039809 2064)) (r 2395209631 536871065 (l 2395066367 268) (l 2402793571 8388628)))) (r 2415524351 25 (r 2412989263 14 (r 2403317283 8203 (l 2402807321 16777234) (l 2409627503 20975634)) (r 2413523843 268435479 (l 2413293061 131597) (l 2413817347 2070))) (r 2449024951 144 (r 2448903073 22 (l 2430205951 142) (l 2449008643 18)) (r 2449454191 34078870 (l 2449165183 19) (l 2667674497 142606362))))) (r 3070224489 272402 (r 3006261343 16 (r 2741011967 13 (r 2688679933 15 (l 2684194769 13) (l 2697520303 15)) (r 3006258791 271 (l 2753247247 21) (l 3006261329 17))) (r 3054239171 16 (r 3043739701 2105873 (l 3006267391 2061) (l 3053855261 15)) (r 3069541411 15 (l 3062234953 13) (l 3069724673 266)))) (r 3153731551 557587 (r 3129075149 11 (r 3070230431 65555 (l 3070230123 73745) (l 3070230523 35783193)) (r 3153539071 530 (l 3129469103 17039379) (l 3153719551 16))) (r 3179389247 274 (r 3154092541 33296 (l 3154092497 16406) (l 3154110403 33562648)) (r 3187736449 16 (l 3179401207 524308) .nil)))))
def rr57 : Cache := (r 3673385623 8210 (r 3529125401 4369 (r 3220289603 5259280 (r 3193438207 150 (r 3193030111 163857 (l 3192837091 8212) (l 3193432117 16)) (r 3204439087 142606358 (l 3195539329 15) (l 3204441953 4259869))) (r 3221200127 262161 (r 3220695041 15 (l 3220676611 32908) (l 3221200029 33686549)) (r 3429023671 131217 (l 3221219327 4366) (l 3501036989 15)))) (r 3603362107 32778 (r 3596949253 13 (r 3547634693 67174422 (l 3544526341 11) (l 3573724937 4109)) (r 3597653963 65552 (l 3597221657 1048595) (l 3597659551 8388631))) (r 3654388147 8388626 (r 3619941893 21 (l 3619938271 557202) (l 3626494271 65552)) (r 3664639639 144 (l 3655073791 8388626) .nil)))) (r 4580613761 17 (r 4093478401 32912 (r 4061658373 131091 (r 3674203077 1327119 (l 3673438213 15) (l 4043855513 1048590)) (r 4090777987 20 (l 4061659009 16) (l 4093132801 25))) (r 4261379209 131223 (r 4260632449 14 (l 4093609411 33554579) (l 4260888607 16)) (r 4294148101 526353 (l 4261412863 35) (l 4294434817 25)))) (r 4706524399 131221 (r 4669745489 12 (r 4669128193 529 (l 4668799873 16) (l 4669299511 18)) (r 4705931917 21 (l 4690356277 13) (l 4705940893 16))) (r 4730404351 131097 (r 4730116087 20 (l 4714388423 1310993) (l 4730398721 4367)) (r 4765183937 4194581 (l 4730404817 274) .nil)))))
def rr28 : Cache := (r 3191865343 15 rr56 rr57)
def rr58 : Cache := (r 6358026211 8720 (r 4898049901 144 (r 4826581519 19 (r 4805610059 16 (r 4804727491 14 (l 4790419261 34831) (l 4805032601 1052696)) (r 4805889857 65557 (l 4805623807 26) (l 4826001541 2099215))) (r 4860052891 12 (r 4827630091 134349334 (l 4827605921 22) (l 4830849021 11)) (r 4860673921 163864 (l 4860608503 19) (l 4897796803 529)))) (r 6011384713 2097168 (r 4898937727 18 (r 4898908381 2064 (l 4898413441 142606357) (l 4898909623 22)) (r 5463160419 139 (l 5368365521 19) (l 5505335287 13))) (r 6140448669 32911 (r 6012522611 22 (l 6012485503 14) (l 6108479297 19)) (r 6258932237 270 (l 6140461053 16397) (l 6307454977 134217877))))) (r 6440960011 19 (r 6387874733 4194325 (r 6386090677 11 (r 6375468961 139 (l 6358026527 15) (l 6375472771 14)) (r 6386858143 18 (l 6386843383 22) (l 6386876413 8209))) (r 6408105007 15 (r 6392106723 4119 (l 6390684577 12) (l 6407722817 16793619)) (r 6425661089 13 (l 6408845897 67174421) (l 6440609921 4105)))) (r 6858010039 2097692 (r 6442431487 147 (r 6441271103 65547 (l 6441005023 22) (l 6441383939 15)) (r 6442432511 270 (l 6442432509 32788) (l 6442450941 8423449))) (r 7058650961 9 (r 7053180647 11 (l 7035200687 14) (l 7058235857 16397)) (r 7147448723 262159 (l 7070445287 13) .nil)))))
def rr59 : Cache := (r 9338598949 131088 (r 8118620161 20 (r 7309213403 12 (r 7195328323 13 (r 7193884783 14 (l 7193241101 13) (l 7194549121 8388628)) (r 7240281089 1035 (l 7239844097 4460819) (l 7253036983 8721))) (r 7347219871 144 (r 7310147393 1073741848 (l 7310133641 13) (l 7346709219 657428)) (r 7347624833 1040 (l 7347224503 526) (l 8087710979 1041)))) (r 8522760703 20 (r 8182547209 14 (r 8181048163 17 (l 8123301889 12) (l 8182546303 17)) (r 8522758417 18 (l 8185765891 2621455) (l 8522760577 19))) (r 8971817597 13 (r 8588861443 20 (l 8588345347 19) (l 8588877823 23)) (r 9016893583 10 (l 8986820327 262160) .nil)))) (r 9654100993 20 (r 9530416387 524304 (r 9413039821 8421522 (r 9380676607 141 (l 9339503057 16) (l 9411908719 34831)) (r 9460225987 13 (l 9427068647 16393) (l 9460226129 20))) (r 9611247103 20 (r 9579741581 10 (l 9578749237 12) (l 9611187041 268435489)) (r 9613325859 1140883992 (l 9613317261 65548) (l 9651998479 131083)))) (r 10869468683 1038 (r 10580498671 8212 (r 9796099801 2097679 (l 9795640321 2097167) (l 9796817539 2064)) (r 10789996933 8207 (l 10754719463 1036) (l 10790075069 11))) (r 12216924023 65554 (r 11931058561 134775322 (l 10962263359 16) (l 12025068017 274)) (r 12517884031 40978 (l 12216934337 16398) .nil)))))
def rr29 : Cache := (r 7148203841 65548 rr58 rr59)
def rr14 : Cache := (r 4789158181 134217749 rr28 rr29)
def rr60 : Cache := (r 14620253339 12 (r 12882796543 131093 (r 12784238589 16400 (r 12717621247 148 (r 12716028797 1048591 (l 12614156287 2066) (l 12717604831 18)) (r 12717653887 143 (l 12717629759 19) (l 12767436263 16397))) (r 12880396651 2066 (r 12879905251 139279 (l 12817695041 21) (l 12879921631 143171605)) (r 12881213699 17 (l 12880437601 2061) (l 12881223937 13)))) (r 14296407491 19 (r 14106352583 270 (r 12884862973 2097173 (l 12882804607 2069) (l 14070401327 4109)) (r 14191213053 1109393432 (l 14117293039 559117) (l 14295551811 19))) (r 14390638111 142 (r 14389116881 16842770 (l 14387838181 140) (l 14389567279 524)) (r 14506008961 8334 (l 14479687043 65562) (l 14616945983 15))))) (r 19222343993 1038 (r 17943560513 16411 (r 16374007297 15 (r 14693542711 131091 (l 14692867201 11) (l 16366174207 150)) (r 16374560767 32790 (l 16374529663 19) (l 17176674313 131089))) (r 18823727621 10 (r 18677233303 11 (l 18675236803 2097172) (l 18678982097 19)) (r 19060735747 2067 (l 18840776509 655) (l 19160530149 8388626)))) (r 19591271299 8206 (r 19306229413 12 (r 19223560063 13 (l 19223560001 20) (l 19226537691 37388)) (r 19310537633 4123 (l 19307023363 13) (l 19327352823 13))) (r 24050008063 16 (r 22026125311 2059 (l 19595507713 15) (l 24036230143 2097169)) (r 24050135987 262158 (l 24050107903 11) .nil)))))
def rr61 : Cache := (r 32747983363 16 (r 25764036607 152 (r 25547304661 11 (r 25229852671 2097300 (r 24542145643 16 (l 24433868483 4112) (l 25228312567 16)) (r 25232740327 15 (l 25232739929 16406) (l 25435242493 18))) (r 25760744161 12 (r 25632420031 524304 (l 25551699967 18) (l 25759302691 32783)) (r 25763987467 17 (l 25760875267 13) (l 25764019711 33554451)))) (r 28589882177 270 (r 25766633469 1035 (r 25765406753 18 (l 25764487183 13) (l 25766559743 275)) (r 25769730047 272 (l 25769730043 20) (l 28556074961 15))) (r 29240394751 21 (r 29011953977 16 (l 28814779711 537004569) (l 29139779233 13)) (r 29390536607 11 (l 29240459263 20) .nil)))) (r 39186380833 8209 (r 37522704881 17 (r 34355273761 13 (r 32749121311 25 (l 32748875227 2059) (l 34355150881 17)) (r 36810783617 4194323 (l 36621190321 524303) (l 37354466533 529))) (r 38321060303 16660 (r 37840879627 2064 (l 37651970767 11) (l 38121665551 133137)) (r 38648389629 8332 (l 38620846217 69643) (l 38881230721 2063)))) (r 50456625151 18 (r 48100271927 15 (r 39191276911 8388630 (l 39187073953 2105871) (l 44052249473 19)) (r 48867829601 265 (l 48699680803 131091) (l 49098522621 14))) (r 51095011327 524305 (r 50465480671 527 (l 50465467121 16) (l 51088317121 8206)) (r 51527925793 15 (l 51521734027 141) .nil)))))
def rr30 : Cache := (r 24325505023 13 rr60 rr61)
def rr62 : Cache := (r 103056078847 8388626 (r 74708293633 33554457 (r 65497620481 24 (r 56522329527 10 (r 51539607551 30 (l 51528073213 20) (l 56465236369 41102)) (r 58474921793 18 (l 57918712843 11) (l 58481114623 14))) (r 68710170691 524307 (r 68182084489 15 (l 65497733923 527) (l 68706353251 18)) (r 68718952447 24 (l 68718821377 32792) (l 73621421057 23)))) (r 100930830337 2212 (r 78372612163 12 (r 76888712371 532498 (l 75681807857 272) (l 77241712001 20)) (r 78382534039 8211 (l 78382479361 16) (l 87397197697 13))) (r 102189303457 14 (r 100931600383 532 (l 100931442641 16) (l 100931731409 16407)) (r 102541560137 18 (l 102529240063 2097169) (l 103043541763 131089))))) (r 137437872127 524310 (r 130996485247 134252696 (r 115124336641 2571 (r 103062235169 21 (l 103058112511 131598) (l 108131089793 4194331)) (r 130979749921 2097680 (l 115259778367 17) (l 130996127683 14))) (r 137421389857 149 (r 136364134561 8421394 (l 130996502467 8388625) (l 137420996737 13)) (r 137422045183 529 (l 137421905953 12) (l 137437511683 525)))) (r 156766306231 151 (r 156745971841 2059 (r 152485885793 17 (l 150726212071 2066) (l 154483295233 8204)) (r 156764809219 14 (l 156749220769 524306) (l 156765857719 2097167))) (r 206110671211 2062 (r 201837789217 21 (l 200286404561 22) (l 205083068513 1043)) (r 233094835201 133647 (l 206158430111 16) .nil)))))
def rr63 : Cache := (r 807450492931 655 (r 410168203073 279821 (r 274842779647 19 (r 272730423169 22 (r 261992970751 524306 (l 261992970493 14) (l 272729642881 8205)) (r 274841862403 13 (l 274827034723 17) (l 274842255427 557078))) (r 384800956417 21 (r 307558873087 17 (l 274842779713 21) (l 313532612461 141)) (r 403677257681 16842770 (l 390942687041 11) (l 403725631489 655381)))) (r 523985940991 19 (r 412224585727 17 (r 410169376577 28 (l 410168594431 524310) (l 412224315127 32786)) (r 467799375871 134225947 (l 412249747423 13) (l 523681473379 131084))) (r 617937895423 16 (r 617858927683 2097173 (l 549686607871 524314) (l 617936716801 32795)) (r 807447679231 15 (l 627065224921 32785) .nil)))) (r 2508239190049 139 (r 1409365833727 34832 (r 1099373216131 136 (r 813929856833 268435483 (l 807452803063 532) (l 824633720831 15)) (r 1099503239167 20 (l 1099376361463 530) (l 1254122061823 14))) (r 2199002152993 13 (r 1648885369603 139283 (l 1614905606143 131091) (l 2199001759777 32778)) (r 2471753677697 20 (l 2199006445567 16) (l 2488665047551 34847)))) (r 9687868110847 32783 (r 6562697510911 8208 (r 4397484213313 16 (l 4191887556607 18) (l 6459622424503 8212)) (r 8795010891703 8205 (l 6595579218691 8912913) (l 8796067856383 13))) (r 20066086682623 525 (r 20063939713921 523 (l 9887006326783 17) (l 20066048409601 137)) (r 160528693460983 28 (l 35184094183423 24) .nil)))))
def rr31 : Cache := (r 261991981057 134250518 rr62 rr63)
def rr15 : Cache := (r 51528039391 524820 rr30 rr31)
def rr7 : Cache := (r 12614139907 17 rr14 rr15)
def rr3 : Cache := (r 2300169733 12 rr6 rr7)
def rr1 : Cache := (r 111690497 17 rr2 rr3)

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

/-! The frequently used multipliers from the middle residual forest.
Each stored multiplier is proved equal to the reference calculation. -/
namespace OMA.ElevenResidual283Memo
open ElevenMemo
private def l (p k : Nat) := Table.node p k .empty .empty
private abbrev n := Table.node
private def m8 := (n 3369727 23 (n 584767 23 (n 215443 23 (n 74167 23 (n 24571 1 (n 15583 23 (n 9343 23 (l 1951 4) (l 13723 23)) (n 16381 23 (l 15607 16) (l 18541 23))) (n 46831 23 (n 27583 4 (l 26947 23) (l 31231 23)) (n 70207 23 (l 49141 16) (l 73327 23)))) (n 146191 1 (n 107791 23 (n 98047 23 (l 82051 4) (l 106867 23)) (n 140407 16 (l 108193 23) (l 143743 4))) (n 183487 1 (n 146683 4 (l 146203 23) (l 149503 23)) (n 190753 23 (l 187003 23) (l 194911 23))))) (n 373987 16 (n 284407 16 (n 223087 23 (n 220543 23 (l 218947 16) (l 220663 23)) (n 262111 1 (l 249727 23) (l 280843 23))) (n 293311 23 (n 292363 23 (l 288751 23) (l 292381 23)) (n 366973 23 (l 366787 16) (l 373951 23)))) (n 524221 23 (n 437641 23 (n 419053 23 (l 388111 1) (l 431611 23)) (n 499711 23 (l 499423 23) (l 503407 23))) (n 570991 23 (n 550447 1 (l 547387 1) (l 569983 23)) (n 584707 23 (l 577531 1) .empty))))) (n 1712467 1 (n 1123327 23 (n 858877 23 (n 770047 23 (n 656407 1 (l 589711 1) (l 747871 23)) (n 786271 23 (l 776221 23) (l 854683 23))) (n 1048447 1 (n 892351 23 (l 865363 23) (l 1006231 23)) (n 1094773 23 (l 1048573 23) (l 1118113 23)))) (n 1312813 23 (n 1155061 23 (n 1145107 1 (l 1140967 23) (l 1149943 4)) (n 1178623 23 (l 1173463 23) (l 1179421 1))) (n 1572511 16 (n 1495231 4 (l 1345471 23) (l 1568767 16)) (n 1649887 23 (l 1572607 23) (l 1674181 1))))) (n 2290591 23 (n 1793983 4 (n 1756483 23 (n 1742947 23 (l 1726447 1) (l 1751821 23)) (n 1767487 23 (l 1758727 23) (l 1780003 23))) (n 2229103 4 (n 1994623 23 (l 1983103 23) (l 2096893 23)) (n 2287777 1 (l 2246527 1) (l 2290213 23)))) (n 2929603 23 (n 2582947 23 (n 2358841 4 (l 2339263 4) (l 2373247 1)) (n 2912617 16 (l 2646463 23) (l 2912683 23))) (n 3121087 23 (n 3104887 1 (l 3079627 23) (l 3120643 23)) (n 3290827 16 (l 3145327 23) .empty)))))) (n 12580093 23 (n 6839803 23 (n 4620283 23 (n 3485641 23 (n 3435793 4 (n 3421447 1 (l 3369931 16) (l 3424933 23)) (n 3452893 23 (l 3452671 23) (l 3452923 23))) (n 4403683 4 (n 3995647 23 (l 3587707 16) (l 4194271 4)) (n 4493023 23 (l 4457953 4) (l 4493053 23)))) (n 5983231 23 (n 5269723 4 (n 4705537 16 (l 4681471 23) (l 4746493 23)) (n 5938843 23 (l 5936233 23) (l 5949247 16))) (n 6209773 23 (n 5996527 16 (l 5983807 23) (l 6152191 4)) (n 6290047 1 (l 6241033 23) (l 6599833 23))))) (n 9199543 23 (n 7995391 1 (n 7070191 1 (n 6971791 16 (l 6870553 23) (l 7006303 23)) (n 7876927 23 (l 7157503 4) (l 7928863 23))) (n 9047911 1 (n 8993791 23 (l 8971147 16) (l 9029953 23)) (n 9114487 16 (l 9101023 23) (l 9162367 23)))) (n 10672891 4 (n 10420603 23 (n 9239071 23 (l 9224191 23) (l 9492991 23)) (n 10539247 16 (l 10501531 23) (l 10540027 23))) (n 11986147 23 (n 11737183 23 (l 10762243 23) (l 11961847 1)) (n 12484543 23 (l 12474367 23) .empty))))) (n 18714103 23 (n 16099711 23 (n 13858231 4 (n 13674943 23 (n 13478911 23 (l 13408963 23) (l 13479727 23)) (n 13741291 23 (l 13703803 23) (l 13797247 23))) (n 14349463 23 (n 14239747 23 (l 14203171 16) (l 14240047 23)) (n 15983203 23 (l 14351863 23) (l 15990781 23)))) (n 18336391 23 (n 17608831 1 (n 17515291 1 (l 16777183 23) (l 17552383 23)) (n 17973247 23 (l 17834203 23) (l 18238903 4))) (n 18628993 23 (n 18480127 23 (l 18445183 23) (l 18628867 23)) (n 18711487 23 (l 18629371 4) .empty)))) (n 23982271 1 (n 20663053 23 (n 18870727 23 (n 18771967 16 (l 18726523 4) (l 18775423 23)) (n 20020687 23 (l 18874111 16) (l 20554441 23))) (n 21005311 16 (n 20717167 23 (l 20716543 23) (l 20984377 1)) (n 23923693 4 (l 23797183 23) (l 23936383 23)))) (n 27287983 23 (n 25100287 1 (n 24948607 16 (l 23986111 4) (l 24952831 23)) (n 26278921 23 (l 25161727 23) (l 26789101 23))) (n 28480063 23 (n 28029151 23 (l 27399487 23) (l 28478971 1)) (n 31975711 23 (l 28703743 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok8 : correct m8=true := by decide +kernel
private def m9 := (n 143777791 4 (n 71341573 23 (n 50200543 23 (n 37741471 23 (n 36191647 23 (n 34931527 23 (n 33548287 23 (l 33292033 23) (l 33554167 16)) (n 35884591 23 (l 35053321 23) (l 36191641 23))) (n 37257481 23 (n 36896767 23 (l 36457951 16) (l 36962047 23)) (n 37425151 1 (l 37421311 16) (l 37650043 23)))) (n 46972543 23 (n 41324167 23 (n 38273023 23 (l 37741567 23) (l 41003077 23)) (n 42006127 23 (l 41973247 23) (l 42157783 23))) (n 47964541 23 (n 47558527 23 (l 46972927 23) (l 47962591 16)) (n 49217527 1 (l 47970751 23) (l 49930303 23))))) (n 56958991 1 (n 55141903 23 (n 53638147 16 (n 50320351 16 (l 50200573 23) (l 52391557 23)) (n 54743167 23 (l 54604387 23) (l 54964243 4))) (n 56315647 23 (n 55246783 23 (l 55245823 23) (l 56017921 1)) (n 56564743 23 (l 56561521 23) (l 56663587 1)))) (n 63926143 23 (n 62909647 23 (n 57110527 23 (l 56960191 23) (l 57260023 23)) (n 63463423 4 (l 63171571 23) (l 63918661 23))) (n 70435327 16 (n 66572383 23 (l 63963007 1) (l 67108351 4)) (n 71337547 23 (l 71334121 23) .empty))))) (n 99615751 4 (n 85367221 1 (n 74903551 23 (n 72957463 23 (n 71896063 23 (l 71888863 23) (l 72808447 16)) (n 73785343 4 (l 73286911 1) (l 74850301 16))) (n 75497467 23 (n 75480511 16 (l 74907631 16) (l 75497251 23)) (n 81646387 16 (l 79949161 16) (l 82870261 16)))) (n 95876041 23 (n 93945667 16 (n 93211903 23 (l 86011657 23) (l 93945343 23)) (n 95021503 23 (l 94922143 23) (l 95132671 23))) (n 98554111 1 (n 95932987 16 (l 95900227 16) (l 98435053 23)) (n 99356671 23 (l 99356287 23) .empty)))) (n 113123047 1 (n 109436863 23 (n 105096247 23 (n 100382767 23 (l 99793051 23) (l 100646911 23)) (n 105306463 23 (l 105115687 16) (l 107282407 23))) (n 110308993 23 (n 109629901 23 (l 109597951 16) (l 109901227 23)) (n 112426861 1 (l 110480203 23) (l 112630207 23)))) (n 127926013 23 (n 114220543 4 (n 113124883 23 (l 113123071 16) (l 113327173 23)) (n 114806623 23 (l 114220927 23) (l 127860223 23))) (n 140917807 1 (n 140122327 23 (l 128387143 23) (l 140213287 16)) (n 143167483 23 (l 142668751 23) .empty)))))) (n 220617223 23 (n 171313231 23 (n 150964027 23 (n 149422087 23 (n 146597887 23 (n 146573071 1 (l 145911223 23) (l 146573821 23)) (n 147847807 23 (l 147587071 1) (l 147848191 23))) (n 150157411 1 (n 149685247 23 (l 149425147 23) (l 149812183 23)) (n 150184063 23 (l 150175231 23) (l 150577183 23)))) (n 165413407 23 (n 151895047 23 (n 150994603 23 (l 150966271 16) (l 151887871 1)) (n 163977271 23 (l 153064063 4) (l 165296671 23))) (n 167749951 23 (n 165740527 23 (l 165730303 23) (l 166149691 23)) (n 168800833 23 (l 168627967 23) (l 170739991 1))))) (n 195591937 1 (n 191389573 23 (n 187852393 23 (n 186422791 23 (l 172078957 23) (l 187794703 23)) (n 190375903 23 (l 190359283 23) (l 191389543 23))) (n 191858053 23 (n 191846341 23 (l 191748181 23) (l 191850367 23)) (n 191888863 23 (l 191865007 23) (l 191888887 16)))) (n 201281407 16 (n 198712831 1 (n 197096191 23 (l 196870111 23) (l 197108221 23)) (n 200777791 4 (l 199753471 23) (l 200800771 16))) (n 215662591 23 (n 214272361 4 (l 201326143 23) (l 214518211 23)) (n 219850207 23 (l 218799103 23) .empty))))) (n 299370241 1 (n 255311743 23 (n 226246093 23 (n 223097311 1 (n 223073467 23 (l 220755967 23) (l 223085311 23)) (n 225226951 16 (l 224853721 1) (l 226246087 23))) (n 229600621 1 (n 227807011 1 (l 226656823 23) (l 227840383 23)) (n 229637851 1 (l 229610047 23) (l 251407327 23)))) (n 291663583 23 (n 255852511 1 (n 255721471 1 (l 255582673 23) (l 255850591 1)) (n 281821951 1 (l 278161321 4) (l 287769451 23))) (n 293386783 23 (n 293146141 1 (l 291859471 23) (l 293195647 1)) (n 299236351 23 (l 298069951 4) .empty)))) (n 337255903 23 (n 306151423 23 (n 300362011 16 (n 299425663 4 (l 299423743 23) (l 300314821 1)) (n 303775741 4 (l 301932031 23) (l 303792127 23))) (n 333441343 23 (n 326529583 23 (l 325207261 1) (l 328025791 23)) (n 336080383 23 (l 335524351 23) (l 337244833 23)))) (n 344046631 4 (n 341464867 23 (n 337278103 23 (l 337256431 23) (l 337278763 23)) (n 341468887 23 (l 341467963 23) (l 341484067 23))) (n 383639551 23 (n 378796213 23 (l 372844567 23) (l 380530687 16)) (n 397425151 4 (l 391183873 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok9 : correct m9=true := by decide +kernel
private def m4 := (n 31981567 23 m8 m9)
set_option maxRecDepth 100000 in
private theorem ok4 : correct m4=true := correct_node (by decide +kernel) ok8 ok9
private def m10 := (n 1149497983 23 (n 612366631 23 (n 558904447 23 (n 459182263 23 (n 435421171 1 (n 402651967 23 (n 400504843 23 (l 399458671 1) (l 401554051 23)) (n 428349721 4 (l 416835961 1) (l 429619711 4))) (n 446146681 23 (n 441918583 23 (l 439744783 23) (l 441970303 23)) (n 454476991 23 (l 449707441 1) (l 455682043 23)))) (n 510591253 23 (n 459275701 4 (n 459217741 4 (l 459201241 23) (l 459259903 23)) (n 504126757 16 (l 504072973 4) (l 507707383 23))) (n 511703623 23 (n 511611391 23 (l 511442941 23) (l 511701181 23)) (n 532610821 16 (l 511705021 1) (l 536866807 23))))) (n 597700591 23 (n 586292281 23 (n 575168023 23 (n 574712167 23 (l 563673631 4) (l 575106943 23)) (n 582430207 23 (l 578738773 4) (l 584171551 23))) (n 588775423 23 (n 586744063 23 (l 586391293 23) (l 588315907 23)) (n 591264511 4 (l 589298587 23) (l 591291907 23)))) (n 603213943 23 (n 600629641 23 (n 598740481 1 (l 598473727 23) (l 598802431 23)) (n 600702943 23 (l 600629647 23) (l 600817663 4))) (n 607551487 23 (n 603971551 23 (l 603856831 23) (l 607551103 23)) (n 612228103 23 (l 607576063 4) .empty))))) (n 886217053 23 (n 796926007 23 (n 685252927 23 (n 672098047 23 (n 664598047 23 (l 662953183 23) (l 670999807 23)) (n 682753783 23 (l 672169951 23) (l 685214791 23))) (n 765534271 23 (n 751566847 23 (l 688166911 4) (l 759501823 23)) (n 767555923 23 (l 767532991 1) (l 794851327 23)))) (n 875389663 23 (n 838178917 1 (n 805203967 23 (l 798355423 4) (l 805300003 23)) (n 870842341 16 (l 859235527 16) (l 874758211 4))) (n 882279487 23 (n 877042687 23 (l 876468223 23) (l 879482047 16)) (n 883948543 23 (l 882466603 23) .empty)))) (n 911228047 23 (n 900273151 23 (n 897898003 23 (n 893433823 23 (l 892324351 4) (l 893452243 23)) (n 899240743 23 (l 897914383 23) (l 899414881 23))) (n 904984351 23 (n 901067707 23 (l 900907807 23) (l 901104367 23)) (n 905035903 23 (l 904984447 23) (l 906617407 16)))) (n 1022698591 23 (n 918550531 1 (n 913764343 23 (l 911363071 4) (l 916159927 23)) (n 1006465237 23 (l 991753057 23) (l 1008147043 23))) (n 1073733343 23 (n 1023408223 4 (l 1023279391 23) (l 1023410041 16)) (n 1145090047 23 (l 1141102111 4) .empty)))))) (n 1802208763 23 (n 1519057663 4 (n 1224512503 23 (n 1182789631 1 (n 1173362143 23 (n 1166529607 23 (l 1158107941 4) (l 1167319423 23)) (n 1178596051 23 (l 1173484063 23) (l 1182728191 23))) (n 1197539263 4 (n 1197480961 23 (l 1197458671 23) (l 1197481951 23)) (n 1201398403 23 (l 1201185967 23) (l 1207956031 23)))) (n 1337705143 23 (n 1322551231 23 (n 1279186591 16 (l 1224734431 23) (l 1311888001 16)) (n 1331594317 23 (l 1323298057 23) (l 1331611507 23))) (n 1359629443 23 (n 1349119423 23 (l 1344339967 1) (l 1350403843 23)) (n 1491378271 16 (l 1490530927 23) (l 1491390463 23))))) (n 1749919267 23 (n 1597737187 23 (n 1574961151 23 (n 1534865407 23 (l 1522122751 23) (l 1535110627 23)) (n 1577046271 1 (l 1576865791 16) (l 1595929627 23))) (n 1610407423 23 (n 1610251231 16 (l 1606222327 23) (l 1610283007 23)) (n 1714386943 23 (l 1610409967 23) (l 1714508863 23)))) (n 1784648191 23 (n 1764852223 23 (n 1754087407 23 (l 1750755451 4) (l 1758888331 23)) (n 1764948487 1 (l 1764943903 23) (l 1772325913 23))) (n 1795828513 23 (n 1786953151 4 (l 1786563391 23) (l 1793613823 23)) (n 1800937471 23 (l 1798818403 23) .empty))))) (n 2352835027 23 (n 2229152767 23 (n 2030764543 23 (n 1813254007 16 (n 1809972991 23 (l 1809969151 23) (l 1809973183 23)) (n 1837092847 23 (l 1836806143 23) (l 2013034567 1))) (n 2046820351 23 (n 2045763583 23 (l 2042610463 23) (l 2046816223 23)) (n 2147205121 23 (l 2130434143 23) (l 2147477503 23)))) (n 2315048737 23 (n 2282700031 23 (n 2254575601 23 (l 2235055903 23) (l 2254575607 23)) (n 2300393203 23 (l 2290167163 23) (l 2300669443 23))) (n 2338354987 23 (n 2329870303 23 (l 2316265087 23) (l 2334872767 23)) (n 2347058047 23 (l 2345136721 23) .empty)))) (n 2430205927 23 (n 2395209631 1 (n 2365148287 23 (n 2356911103 23 (l 2352979423 23) (l 2365057483 23)) (n 2365580683 23 (l 2365579261 23) (l 2395185151 1))) (n 2409120907 23 (n 2402793571 23 (l 2396913151 23) (l 2403328933 23)) (n 2415376351 23 (l 2413817347 16) (l 2415376891 23)))) (n 2644916803 23 (n 2550001543 23 (n 2449165183 23 (l 2430205951 1) (l 2521136587 23)) (n 2624728111 23 (l 2624201731 23) (l 2644746751 23))) (n 2683999231 23 (n 2667674623 23 (l 2658391627 23) (l 2676918163 23)) (n 2688679933 23 (l 2688641023 4) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok10 : correct m10=true := by decide +kernel
private def m11 := (n 5326435363 23 (n 3619938271 1 (n 3204439087 23 (n 3069844027 23 (n 3005716927 23 (n 2741305051 23 (n 2740669951 23 (l 2698098541 23) (l 2741008147 16)) (n 2752373047 23 (l 2748187327 16) (l 2753247247 23))) (n 3043745791 23 (n 3006267391 16 (l 3006261343 23) (l 3030370687 1)) (n 3062232703 4 (l 3044239411 23) (l 3063857023 23)))) (n 3154092541 4 (n 3070230523 4 (n 3070221823 23 (l 3069855583 23) (l 3070226623 4)) (n 3153719551 23 (l 3153539071 4) (l 3153731551 4))) (n 3192853471 16 (n 3179401207 23 (l 3154110403 23) (l 3191865343 23)) (n 3195474367 16 (l 3193438207 1) (l 3195669361 16))))) (n 3508174783 23 (n 3432291391 23 (n 3363683683 4 (n 3220676611 1 (l 3212444671 23) (l 3363656143 23)) (n 3406216453 23 (l 3364435873 23) (l 3410106463 23))) (n 3456509977 23 (n 3436957687 23 (l 3433035103 23) (l 3450449383 23)) (n 3507602731 23 (l 3500426491 23) (l 3508170751 23)))) (n 3535757311 4 (n 3529883647 16 (n 3529117951 23 (l 3517564681 23) (l 3529692223 23)) (n 3534888751 23 (l 3529896973 23) (l 3535536127 16))) (n 3597659551 23 (n 3586032577 23 (l 3535798267 16) (l 3597211363 23)) (n 3619937407 23 (l 3604417507 23) .empty))))) (n 4705671583 4 (n 4093140991 23 (n 4025861617 23 (n 3655073791 23 (n 3645500863 4 (l 3642723583 23) (l 3645505531 23)) (n 3673462783 23 (l 3664641901 4) (l 3674205607 23))) (n 4084987903 23 (n 4059577351 23 (l 4026264337 16) (l 4061658373 23)) (n 4091543551 16 (l 4085219953 4) (l 4092891007 23)))) (n 4565383807 23 (n 4294148101 16 (n 4260888607 23 (l 4123476703 23) (l 4261412863 23)) (n 4485914623 23 (l 4470088873 23) (l 4508666947 16))) (n 4669300021 1 (n 4629910183 23 (l 4565399941 23) (l 4666617727 1)) (n 4690362367 23 (l 4677558271 23) .empty)))) (n 4830855151 23 (n 4781505283 4 (n 4730212351 16 (n 4730046511 23 (l 4705940893 23) (l 4730116087 23)) (n 4730564611 23 (l 4730404351 23) (l 4731168703 23))) (n 4806661687 1 (n 4805623807 23 (l 4790419261 16) (l 4806508543 23)) (n 4827630091 4 (l 4818470911 4) (l 4830753691 23)))) (n 4898908381 16 (n 4860411901 23 (n 4830920671 23 (l 4830908287 1) (l 4860062161 1)) (n 4898049901 1 (l 4860608503 23) (l 4898342047 23))) (n 5316783067 23 (n 5289023587 23 (l 4898937727 23) (l 5289491971 23)) (n 5316790207 23 (l 5316783631 4) .empty)))))) (n 7347219871 1 (n 6705369367 23 (n 6124470271 16 (n 5463437887 23 (n 5395917343 23 (n 5377286143 23 (l 5330312761 23) (l 5395912831 1)) (n 5396300863 23 (l 5396102911 4) (l 5435316031 4))) (n 5992234033 23 (n 5505335287 23 (l 5463487423 23) (l 5962123711 4)) (n 6012485503 23 (l 6011433667 23) (l 6087296671 23)))) (n 6391207951 23 (n 6357662671 23 (n 6140444383 23 (l 6136907263 23) (l 6249586687 23)) (n 6386876413 23 (l 6386843383 23) (l 6391074847 23))) (n 6441353221 4 (n 6425624671 4 (l 6408105007 23) (l 6441005023 23)) (n 6441664507 16 (l 6441639871 1) (l 6442431487 1))))) (n 7071018307 16 (n 7003213807 1 (n 6967453183 4 (n 6858047341 4 (l 6858010111 23) (l 6900505561 23)) (n 6998077951 23 (l 6998065687 16) (l 7002823423 23))) (n 7035123841 23 (n 7016340703 23 (l 7004596861 1) (l 7016349631 16)) (n 7053108991 1 (l 7035206467 23) (l 7059789367 23)))) (n 7207262431 23 (n 7138592767 23 (n 7071580807 23 (l 7071465343 23) (l 7090601983 23)) (n 7195328323 23 (l 7138594807 23) (l 7206969151 23))) (n 7290904063 23 (n 7284251263 23 (l 7239876541 23) (l 7289822047 23)) (n 7329279277 1 (l 7290912703 23) .empty))))) (n 9427590463 23 (n 8940957391 23 (n 8187218911 23 (n 8182546303 23 (n 8169495127 23 (l 8085951871 23) (l 8170488607 23)) (n 8186956801 23 (l 8186019871 23) (l 8187218821 23))) (n 8522758417 23 (n 8214955687 1 (l 8187265783 23) (l 8246953471 23)) (n 8588877823 23 (l 8522760703 23) (l 8916611071 23)))) (n 9333216877 23 (n 9017333707 16 (n 8986802623 23 (l 8971046911 1) (l 9016783807 23)) (n 9200697343 4 (l 9131190511 4) (l 9264863527 23))) (n 9380676607 1 (n 9337442263 23 (l 9333235447 23) (l 9380546887 23)) (n 9413048797 23 (l 9380724607 23) .empty)))) (n 9661710271 23 (n 9580265467 23 (n 9578101747 16 (n 9461158561 23 (l 9460225987 23) (l 9530416387 23)) (n 9579084607 23 (l 9578755327 23) (l 9579855871 4))) (n 9611247103 23 (n 9580321843 23 (l 9580314103 23) (l 9611193343 23)) (n 9660072271 23 (l 9612160567 23) (l 9661507567 23)))) (n 10579648831 4 (n 9796632583 23 (n 9720307711 23 (l 9661841407 23) (l 9796099801 4)) (n 10496825197 23 (l 10496787967 23) (l 10497104671 16))) (n 10736707447 23 (n 10652857003 23 (l 10633568767 23) (l 10699109503 23)) (n 10791239743 4 (l 10754647807 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok11 : correct m11=true := by decide +kernel
private def m5 := (n 2698047487 23 m10 m11)
set_option maxRecDepth 100000 in
private theorem ok5 : correct m5=true := correct_node (by decide +kernel) ok10 ok11
private def m2 := (n 397425661 23 m4 m5)
set_option maxRecDepth 100000 in
private theorem ok2 : correct m2=true := correct_node (by decide +kernel) ok4 ok5
private def m12 := (n 24050107903 23 (n 14582021851 4 (n 12851249407 23 (n 12516372223 23 (n 12176981983 23 (n 12025035163 23 (n 11019645121 23 (l 10962679807 23) (l 11931058687 23)) (n 12121513861 23 (l 12120731647 23) (l 12174983167 16))) (n 12278898691 23 (n 12248939011 1 (l 12248932351 23) (l 12253134847 1)) (n 12279376111 23 (l 12278922751 23) (l 12280512511 23)))) (n 12717621247 1 (n 12614909953 23 (n 12599687167 23 (l 12517884031 23) (l 12614156287 16)) (n 12717556987 23 (l 12715292581 1) (l 12717604831 23))) (n 12774217327 16 (n 12750937921 23 (l 12717653887 1) (l 12767360923 23)) (n 12781635631 23 (l 12775752511 4) (l 12782677447 23))))) (n 14071085971 4 (n 13515689983 4 (n 12883279741 4 (n 12882796543 23 (l 12879921631 23) (l 12882804607 16)) (n 12884877307 23 (l 12884862973 23) (l 13410862687 23))) (n 14001815551 1 (n 13732099327 23 (l 13716077041 1) (l 13997787967 23)) (n 14006427613 23 (l 14006412031 23) (l 14069280517 23)))) (n 14344811527 23 (n 14138958331 23 (n 14116471807 23 (l 14116440223 4) (l 14116501603 23)) (n 14191165447 23 (l 14141465983 23) (l 14276701951 23))) (n 14416870651 23 (n 14389581001 23 (l 14389498663 23) (l 14390638111 1)) (n 14479753087 23 (l 14417670031 4) .empty))))) (n 18773027263 23 (n 16374560767 23 (n 16105150807 23 (n 14696742847 23 (n 14694439741 23 (l 14694350863 23) (l 14695043071 23)) (n 14696822527 1 (l 14696822431 16) (l 16049065183 23))) (n 16366108543 23 (n 16246512103 23 (l 16245556981 23) (l 16340961631 23)) (n 16372540543 23 (l 16366174207 1) (l 16374529663 23)))) (n 18325388803 23 (n 17833221127 23 (n 17042530303 23 (l 16493906431 23) (l 17043546271 23)) (n 18262702021 23 (l 18034666591 23) (l 18263473687 23))) (n 18677110783 23 (n 18530123263 23 (l 18403080103 23) (l 18531195733 23)) (n 18761353213 23 (l 18677235223 23) .empty)))) (n 21156419071 23 (n 19159486207 23 (n 18921619267 23 (n 18857553691 4 (l 18826079641 23) (l 18921594883 23)) (n 19072211791 4 (l 19060735747 16) (l 19076476927 23))) (n 19307039743 23 (n 19223560063 23 (l 19159851727 23) (l 19306344487 23)) (n 19592200063 23 (l 19327351807 23) (l 20572611973 23)))) (n 22026125311 16 (n 21403291501 4 (n 21173533327 23 (l 21171333487 23) (l 21305700847 23)) (n 21582404743 23 (l 21473558527 23) (l 21606413161 23))) (n 24047202961 23 (n 24036230143 23 (l 23848494847 23) (l 24037750783 23)) (n 24050008063 23 (l 24049369087 23) .empty)))))) (n 29240394751 23 (n 25769752831 16 (n 25228312567 23 (n 24506236927 23 (n 24325505023 23 (n 24241451071 4 (l 24136782883 23) (l 24242965381 23)) (n 24368674831 23 (l 24349917607 23) (l 24497861623 23))) (n 24561774463 23 (n 24556060831 23 (l 24543669013 23) (l 24561024511 23)) (n 25032744193 23 (l 24561844183 23) (l 25035728947 23)))) (n 25565355007 16 (n 25435242493 23 (n 25229852671 1 (l 25229852407 23) (l 25232740327 23)) (n 25551699967 23 (l 25435307773 23) (l 25562751007 16))) (n 25699532863 23 (n 25632420031 23 (l 25568404027 16) (l 25697988607 23)) (n 25764036607 1 (l 25764019711 23) (l 25769730043 23))))) (n 28697821183 23 (n 28140495367 23 (n 27432154327 23 (n 26956072603 23 (l 26915464441 23) (l 26957599807 16)) (n 27992311807 23 (l 27866954911 1) (l 28012855231 23))) (n 28239003907 23 (n 28141930567 23 (l 28140825871 23) (l 28212435967 23)) (n 28556422801 23 (l 28239164347 23) (l 28583562103 23)))) (n 28959376387 23 (n 28805224171 23 (n 28777800703 23 (l 28775676361 23) (l 28781276221 23)) (n 28833742843 23 (l 28833611263 4) (l 28835340283 23))) (n 29012064127 23 (n 29011757023 23 (l 28959498751 16) (l 29012017921 23)) (n 29159296951 23 (l 29086527487 23) .empty))))) (n 37681332223 23 (n 35942688643 23 (n 32493269023 23 (n 29387097247 23 (n 29313980161 23 (l 29240459263 23) (l 29317134631 16)) (n 29393485567 23 (l 29388898303 23) (l 32200525471 23))) (n 32748867967 23 (n 32732348413 23 (l 32679903103 23) (l 32743892101 23)) (n 32867108863 23 (l 32749121311 23) (l 35887022851 23)))) (n 37353025543 23 (n 36074958463 23 (n 36073207903 23 (l 36067135231 16) (l 36073209631 23)) (n 37037315053 23 (l 36810503923 23) (l 37040779807 23))) (n 37553505343 23 (n 37522898431 23 (l 37515995533 23) (l 37553440513 23)) (n 37674727423 23 (l 37647616921 23) .empty)))) (n 42345832447 23 (n 38621040727 23 (n 38144325301 23 (n 37842108481 23 (l 37681553017 16) (l 38121665551 16)) (n 38319423487 23 (l 38312682367 23) (l 38446337983 23))) (n 38883294847 16 (n 38874111481 23 (l 38646837247 23) (l 38880645631 23)) (n 39186755071 23 (l 39182374423 23) (l 42322030591 1)))) (n 43482479527 16 (n 43167290623 4 (n 43014275071 23 (l 42946829791 4) (l 43164309283 23)) (n 43167346687 23 (l 43167338623 23) (l 43168823167 23))) (n 48100272067 16 (n 47724104671 16 (l 44051955967 23) (l 48100269247 23)) (n 48707921971 23 (l 48485868421 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok12 : correct m12=true := by decide +kernel
private def m13 := (n 102809993731 23 (n 73046399071 23 (n 56281653247 23 (n 51103010047 23 (n 50456625151 23 (n 49115691103 4 (n 49095262207 23 (l 48995760223 23) (l 49115661823 23)) (n 50062416511 23 (l 49115692567 23) (l 50065488133 4))) (n 50465480671 4 (n 50459705311 1 (l 50459704831 23) (l 50459705341 23)) (n 51094359361 23 (l 50864209687 23) (l 51095011327 23)))) (n 51533242351 1 (n 51395453023 23 (n 51129468547 16 (l 51103302463 23) (l 51130435711 23)) (n 51528039391 4 (l 51399114751 23) (l 51528073213 23))) (n 54864378727 23 (n 54863713921 23 (l 51539509183 23) (l 54864080311 23)) (n 55733909887 1 (l 55733909821 23) (l 56006823871 1))))) (n 58024128223 4 (n 57112911487 23 (n 56469208063 23 (n 56425410331 23 (l 56287332223 23) (l 56425447423 23)) (n 56478351583 23 (l 56478339391 4) (l 56513620927 23))) (n 57814120927 23 (n 57668333563 23 (l 57169833631 23) (l 57813831463 4)) (n 58024036351 23 (l 57919012351 16) (l 58024071607 23)))) (n 64417033987 23 (n 58481114623 23 (n 58279945951 23 (l 58024295863 23) (l 58473707077 23)) (n 58785265663 23 (l 58777796023 23) (l 58786971391 16))) (n 65490255871 23 (n 64986545023 23 (l 64974326497 23) (l 65489881087 16)) (n 72150354943 23 (l 68718952447 23) .empty))))) (n 86324605027 1 (n 76880594431 23 (n 75045797887 23 (n 74662379551 23 (n 74555850751 23 (l 73621555723 23) (l 74657894911 23)) (n 74708793343 23 (l 74708728957 23) (l 75044342341 23))) (n 76293209647 23 (n 75694604287 23 (l 75106686463 23) (l 76289273887 1)) (n 76642254847 23 (l 76638846967 16) (l 76879106533 23)))) (n 77766541183 23 (n 76906587007 23 (n 76904136703 23 (l 76888785697 16) (l 76906150381 16)) (n 77294501887 16 (l 77242155103 23) (l 77296594981 23))) (n 84691664383 23 (n 83955801697 23 (l 78368798407 16) (l 83974531357 23)) (n 86318328703 23 (l 86037753727 23) .empty)))) (n 98222182081 23 (n 95448468487 23 (n 87702334903 23 (n 86425652647 23 (l 86334605311 1) (l 87415600123 23)) (n 88084692697 23 (l 87712260703 23) (l 95442705367 23))) (n 97399365631 16 (n 96200281123 23 (l 96182910463 23) (l 96200556511 4)) (n 97988386687 23 (l 97735659583 23) (l 98175006751 23)))) (n 102006530047 23 (n 100919410621 23 (n 98244222847 23 (l 98231386111 4) (l 100913249791 4)) (n 101728550431 23 (l 100931600383 4) (l 101994534643 23))) (n 102238538473 23 (n 102177548287 1 (l 102171311071 23) (l 102206020087 23)) (n 102809534977 23 (l 102529240063 23) .empty)))))) (n 155524923391 23 (n 129035549563 23 (n 112956703231 1 (n 107661857767 23 (n 103058112511 4 (n 103056078847 23 (l 103043468053 23) (l 103057457311 4)) (n 103066238971 23 (l 103066237927 23) (l 103078920187 1))) (n 112574854207 23 (n 109727860447 23 (l 107830399231 4) (l 112051420927 23)) (n 112930472737 23 (l 112850822911 1) (l 112955724547 23)))) (n 115125106687 23 (n 114357269503 23 (n 113137156063 23 (l 113127057151 16) (l 113145544543 23)) (n 115112935423 23 (l 114359528707 23) (l 115116538231 23))) (n 116048144383 4 (n 115338228751 23 (l 115125253183 23) (l 115844497423 23)) (n 117561885211 23 (l 116928429811 23) (l 117561997327 23))))) (n 150726212071 16 (n 137437872127 23 (n 130996485247 1 (n 129403375663 23 (l 129374514091 4) (l 130979762047 1)) (n 137412739231 1 (l 136348565503 23) (l 137422045183 4))) (n 147243137023 4 (n 143788841983 4 (l 143079538687 23) (l 143789111743 23)) (n 149331470047 23 (l 148249566847 23) (l 150091464703 23)))) (n 153284241211 23 (n 151397072767 16 (n 150860438527 1 (l 150860294527 23) (l 151370728447 23)) (n 152578547521 23 (l 152577301207 23) (l 153225695071 23))) (n 153809321983 23 (n 153778995583 23 (l 153293416351 1) (l 153794593153 23)) (n 154432049311 23 (l 154216160191 1) .empty))))) (n 204501909511 23 (n 175404095743 23 (n 172057100287 23 (n 169286557567 23 (n 155539472383 23 (l 155533180927 23) (l 156765068191 23)) (n 171787319167 23 (l 171185752063 23) (l 171922423807 16))) (n 172675293151 16 (n 172649237503 23 (l 172075511407 23) (l 172669141531 16)) (n 173911498927 1 (l 172852010467 23) (l 175386497023 23)))) (n 196450747903 23 (n 195447295951 23 (n 192399697537 23 (l 192399599311 1) (l 194949336193 23)) (n 195471318403 23 (l 195469851523 23) (l 196450386007 23))) (n 203481841663 23 (n 201861660673 23 (l 200284876543 23) (l 201861922687 1)) (n 204411985363 23 (l 204354316927 23) .empty)))) (n 228718395967 16 (n 206157840373 4 (n 206114652481 23 (n 205621428223 23 (l 204547555327 23) (l 206091064351 23)) (n 206132150143 23 (l 206116487167 23) (l 206157807103 23))) (n 216262590463 23 (n 215660736001 16 (l 206158036927 23) (l 216214620031 4)) (n 225864025663 4 (l 223964785117 23) (l 226272531907 23)))) (n 234536936863 23 (n 231676571647 23 (n 230250059491 4 (l 230220865723 23) (l 231676018687 1)) (n 233119783807 23 (l 233096021761 23) (l 233893780453 23))) (n 257626475107 23 (n 235149160447 23 (l 235123963903 23) (l 255441239407 23)) (n 261456134143 23 (l 259945440991 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok13 : correct m13=true := by decide +kernel
private def m6 := (n 48995664127 23 m12 m13)
set_option maxRecDepth 100000 in
private theorem ok6 : correct m6=true := correct_node (by decide +kernel) ok12 ok13
private def m14 := (n 807305998327 23 (n 412172692831 23 (n 307626641407 23 (n 301181079007 16 (n 274842255487 23 (n 262936647823 23 (n 261992970493 23 (l 261959524093 23) (l 261992970751 23)) (n 272729643007 23 (l 272696870911 23) (l 274825478461 23))) (n 298649518207 23 (n 274842779713 23 (l 274842779647 23) (l 296325645127 23)) (n 298835762047 23 (l 298835732263 23) (l 300181649407 23)))) (n 306553049071 1 (n 302733590527 23 (n 302690476111 23 (l 301415787391 23) (l 302727231427 1)) (n 302745518143 23 (l 302741456383 23) (l 306507696127 23))) (n 307522086463 23 (n 306586844671 4 (l 306555127807 23) (l 307521206527 23)) (n 307558873087 23 (l 307557503887 23) (l 307626103423 4))))) (n 387886671841 23 (n 350810518711 23 (n 313496591623 23 (n 311066329087 23 (l 308912635903 23) (l 313475201023 23)) (n 313532612461 1 (l 313498161247 23) (l 340890461473 23))) (n 352415348737 23 (n 350849039887 23 (l 350813677153 23) (l 352339102207 23)) (n 384603553603 23 (l 384579682303 23) (l 384800129023 23)))) (n 403723845373 23 (n 390942636043 23 (n 389599461343 23 (l 389208080383 23) (l 389663424511 23)) (n 403653001183 4 (l 400572021307 23) (l 403723845367 23))) (n 408685232233 23 (n 406963879423 23 (l 403726131583 23) (l 408683147647 23)) (n 410168594431 23 (l 408756972031 23) .empty))))) (n 523985940991 23 (n 457719892897 16 (n 438912103423 23 (n 412224585727 23 (n 412199034943 23 (l 412174003231 23) (l 412224315127 23)) (n 412313713663 23 (l 412249747423 23) (l 412316045311 23))) (n 451825639423 4 (n 451753377247 23 (l 447927290077 23) (l 451753646557 23)) (n 457436345347 23 (l 456869937151 23) (l 457436939263 23)))) (n 467849437183 23 (n 464193173503 23 (n 463352102911 1 (l 463350022207 23) (l 464188104703 23)) (n 467799375871 23 (l 466317190267 23) (l 467846316031 16))) (n 519623950081 23 (n 470247931903 23 (l 470193359743 23) (l 470298317791 16)) (n 523981871383 23 (l 523889967121 1) .empty)))) (n 617859451903 23 (n 605586194431 23 (n 597669832831 1 (n 588971377663 23 (l 549686607871 23) (l 593002215313 23)) (n 605454462853 23 (l 603441718111 23) (l 605466411007 23))) (n 615154471543 23 (n 613110775807 23 (l 609943543903 23) (l 615117750271 23)) (n 617802986791 23 (l 616763883583 23) (l 617825253391 23)))) (n 695715798571 23 (n 618374627263 23 (n 618236172811 23 (l 617937895423 23) (l 618349395967 23)) (n 627065224921 23 (l 621985783711 23) (l 677533319167 23))) (n 775774521343 23 (n 704836009951 16 (l 704745937327 23) (l 769160904703 23)) (n 785803018261 23 (l 781789183807 23) .empty)))))) (n 1253976162157 23 (n 935696057473 23 (n 824395186753 23 (n 817513931881 23 (n 813825298567 23 (n 807447679231 23 (l 807306002431 23) (l 807452803063 4)) (n 813926709247 23 (l 813827355007 23) (l 817117528063 23))) (n 820332299263 23 (n 817648160767 23 (l 817520180863 23) (l 818008162303 23)) (n 824348508163 23 (l 824314984447 1) (l 824394138367 23)))) (n 907399921663 4 (n 864858480127 23 (n 824528863363 23 (l 824464900087 23) (l 824627207167 23)) (n 903451581853 23 (l 900505684927 23) (l 907397142361 4))) (n 926704001023 23 (n 914870632447 1 (l 907481069983 23) (l 920994693127 23)) (n 935579313247 23 (l 928388733823 23) (l 935580475903 23))))) (n 1210908148063 23 (n 1099376361463 4 (n 1047843897367 23 (n 1029764364931 23 (l 940496125951 23) (l 1047837999367 23)) (n 1051742769151 23 (l 1047964007263 23) (l 1099374264577 23))) (n 1186004446687 23 (n 1099503239167 23 (l 1099500093463 23) (l 1148384755711 4)) (n 1200929374207 23 (l 1195214935063 4) (l 1205809696543 23)))) (n 1226347378687 23 (n 1225955213311 23 (n 1211176583167 23 (l 1211113668607 23) (l 1219893297631 23)) (n 1226220511231 23 (l 1226219212783 23) (l 1226280173311 23))) (n 1235457572863 4 (n 1230232552447 23 (l 1230226114591 1) (l 1230257782783 23)) (n 1244199383071 23 (l 1235874408511 16) .empty))))) (n 1806908379391 23 (n 1614895380991 23 (n 1409670815743 23 (n 1361098151767 23 (n 1254128058367 23 (l 1254122061823 23) (l 1354303829887 1)) (n 1376436019207 23 (l 1374207606271 23) (l 1403242077037 23))) (n 1602291236863 23 (n 1571698033153 23 (l 1563767582911 23) (l 1602289155967 23)) (n 1614708260863 4 (l 1614706934017 23) (l 1614710554111 23)))) (n 1648627872127 23 (n 1635040231423 23 (n 1614905606143 23 (l 1614900985861 23) (l 1634831416831 23)) (n 1640474882047 23 (l 1640377041151 23) (l 1640672812291 23))) (n 1648898342911 16 (n 1648697065471 16 (l 1648629968767 23) (l 1648787228293 23)) (n 1649262460927 23 (l 1649064538111 23) .empty)))) (n 2401169239423 4 (n 1864758681607 23 (n 1843759413247 23 (n 1807012311421 23 (l 1806914452543 23) (l 1842001676287 23)) (n 1853408395231 16 (l 1844159971327 1) (l 1856769147007 1))) (n 2199006445567 23 (n 2060905511491 16 (l 1864967912887 23) (l 2198746432261 16)) (n 2389461434221 23 (l 2355881836543 23) (l 2390681330797 23)))) (n 2488665047551 16 (n 2460465496063 23 (n 2452443102943 23 (l 2422355329027 23) (l 2452694661631 23)) (n 2473424060383 4 (l 2471734157887 23) (l 2488530894847 23))) (n 2508253724671 23 (n 2507801549023 23 (l 2507682726271 23) (l 2507801608063 23)) (n 3078392643583 23 (l 2750758780927 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok14 : correct m14=true := by decide +kernel
private def m15 := (n 19125488771071 23 (n 6156835615807 23 (n 4191887527903 23 (n 3613779820543 23 (n 3255719394943 23 (n 3229224009463 23 (n 3143404224511 23 (l 3127535190271 23) (l 3204578312191 23)) (n 3255110674693 23 (l 3229786570783 23) (l 3255711014911 1))) (n 3272697970687 23 (n 3270080724991 1 (l 3268463683327 23) (l 3272031868927 1)) (n 3281348559871 23 (l 3281329096207 23) (l 3515422910431 23)))) (n 3713538326527 23 (n 3683997658111 1 (n 3683307803047 23 (l 3659504943103 23) (l 3683978772511 1)) (n 3706798391311 23 (l 3688319942653 23) (l 3713530133503 23))) (n 3761549344621 1 (n 3742366454767 23 (l 3729517512703 23) (l 3761376395263 4)) (n 4191855312901 23 (l 3946798431181 23) (l 4191879624703 23))))) (n 4921231213567 23 (n 4819476388351 23 (n 4593551491327 16 (n 4397207655391 23 (l 4191887556607 23) (l 4593539022847 23)) (n 4781372192767 23 (l 4711780450303 23) (l 4818897264127 23))) (n 4844708626441 23 (n 4843637725183 23 (l 4823238786271 23) (l 4844454674431 16)) (n 4920852807217 16 (l 4904882020351 23) (l 4920927862783 23)))) (n 5594635828993 23 (n 5015945465983 23 (n 5015856746623 23 (l 5015603216383 23) (l 5015871098911 1)) (n 5501517561823 23 (l 5016478380097 1) (l 5565139413487 23))) (n 6108685402111 23 (n 5613591953407 16 (l 5612968299391 23) (l 5637425635327 23)) (n 6156823298047 23 (l 6156823198783 23) .empty))))) (n 8796067856383 23 (n 6562659958783 23 (n 6459581421823 23 (n 6409156623871 16 (n 6286808711167 23 (l 6286423752967 23) (l 6287832111103 23)) (n 6458827736071 23 (l 6458447986687 23) (l 6458842284031 23))) (n 6539304591487 23 (n 6459622424503 23 (l 6459603943447 23) (l 6511422029821 23)) (n 6561908916223 23 (l 6540127895551 1) (l 6562658198527 23)))) (n 8382688004191 23 (n 7227550255231 23 (n 6562697510911 23 (l 6562691249167 23) (l 6595541478751 16)) (n 7459034726431 23 (l 7413632589823 23) (l 8318276347903 23))) (n 8727304620031 23 (n 8383775112703 23 (l 8382704771071 23) (l 8412152320063 23)) (n 8795010891703 23 (l 8794949820703 23) .empty)))) (n 11274926686207 23 (n 9886986426367 23 (n 9638961969151 23 (n 9562679525383 23 (l 9187078045687 23) (l 9563634138661 23)) (n 9759097094143 23 (l 9687868110847 23) (l 9841755183487 23))) (n 10031206498303 4 (n 9953595097087 16 (l 9887006326783 23) (l 9954660190207 23)) (n 11012832493567 23 (l 10032956760193 23) (l 11051373953023 4)))) (n 14734447345663 23 (n 12572841869311 16 (n 12306533852191 23 (l 11277366591487 23) (l 12313671237631 1)) (n 13123767762943 23 (l 12919224664063 23) (l 14521540542463 23))) (n 16636553739271 23 (n 14971082112991 23 (l 14827199532031 16) (l 15049546169311 4)) (n 16767552315391 23 (l 16767550226431 23) .empty)))))) (n 105003059986687 23 (n 39239056130047 23 (n 26382171811927 16 (n 19773861789823 23 (n 19681357217791 4 (n 19374555496447 23 (l 19374542822671 23) (l 19619528179711 1)) (n 19684913119231 1 (l 19683711059203 23) (l 19769583300967 23))) (n 25835368865791 4 (n 21681698127871 23 (l 20066086682623 4) (l 25835344494403 23)) (n 26045654687743 4 (l 25838523240703 23) (l 26045688119287 16)))) (n 29938561659007 23 (n 28910201020927 23 (n 26383967320063 23 (l 26382876803071 23) (l 28538783936023 23)) (n 29472064815103 23 (l 29275949969407 23) (l 29654401421311 23))) (n 34909394288767 23 (n 33268856479933 23 (l 29939160055807 1) (l 33535104647167 23)) (n 35184036545023 23 (l 35177828993023 23) (l 35184094183423 23))))) (n 70359751589887 16 (n 59012668848127 16 (n 45099706679263 23 (n 40132059594751 23 (l 40122981023743 23) (l 40132096819201 23)) (n 52501279669507 23 (l 50291286824983 23) (l 52764746973151 23))) (n 67070075076607 23 (n 59878205902783 23 (l 59309069139967 23) (l 59878320111487 23)) (n 67311837194743 23 (l 67070200446463 23) (l 69818436895231 23)))) (n 78478112718847 23 (n 70368542818303 23 (n 70367987107381 23 (l 70359915184837 23) (l 70368206127103 23)) (n 75388272377983 23 (l 74799364963327 23) (l 77498102994967 23))) (n 80264195735551 1 (n 79095891427327 16 (l 78733644915487 23) (l 79637281521631 23)) (n 104182619045887 23 (l 99299058526207 23) .empty))))) (n 422117698691071 23 (n 211033173530623 23 (n 140719234778623 23 (n 134038291005823 23 (n 105531641429503 23 (l 105512318001151 23) (l 133092180230143 23)) (n 134140148056063 23 (l 134139894301183 23) (l 140711445970951 23))) (n 160511517711367 23 (n 157467289830943 23 (l 150776672681983 23) (l 157469754195967 23)) (n 209257738540063 23 (l 160528693460983 23) (l 210006307831807 23)))) (n 316383599002111 23 (n 211063014422527 23 (n 211058849345023 23 (l 211057327309183 23) (l 211058987892607 23)) (n 281474439839743 23 (l 235776212336647 1) (l 312291094495231 23))) (n 419960568413443 23 (n 321057395159551 23 (l 321057386921983 23) (l 416732086796287 1)) (n 420012640698367 16 (l 420012240011263 23) .empty)))) (n 1284089616539647 23 (n 839917932584911 1 (n 562879086460927 23 (n 477378222491647 23 (l 474470385024991 23) (l 558550841556991 1)) (n 826830093289471 23 (l 721595306868223 23) (l 826831670336383 23))) (n 1125761394137983 23 (n 1073121176059903 23 (l 840025281396607 23) (l 1073121201225727 16)) (n 1125891048464383 23 (l 1125762467889151 23) (l 1265376157798651 23)))) (n 7553679242559487 23 (n 3360101125578751 23 (n 2251512050876383 23 (l 1675279642462207 23) (l 3307326681380863 23)) (n 4503032691679231 23 (l 4292484804902911 23) (l 5136908392857727 23))) (n 72057452270452801 23 (n 30365872966608847 23 (l 20156120525963263 23) (l 34339878439223263 23)) (n 216124266163208191 23 (l 105833646351417343 23) .empty)))))))
set_option maxRecDepth 100000 in
private theorem ok15 : correct m15=true := by decide +kernel
private def m7 := (n 3078400999423 23 m14 m15)
set_option maxRecDepth 100000 in
private theorem ok7 : correct m7=true := correct_node (by decide +kernel) ok14 ok15
private def m3 := (n 261858787327 23 m6 m7)
set_option maxRecDepth 100000 in
private theorem ok3 : correct m3=true := correct_node (by decide +kernel) ok6 ok7
private def m1 := (n 10927004287 1 m2 m3)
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

/-! The original 61, 73, 127 balance and the list of fourteen possible minima are
due to RGerhardt-Pressmind, PR 76219. The finite forests exclude every listed
minimum except 383 across all five possible partitions of the four factors of three. -/
namespace OMA.ElevenMiddleOutside
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenGuidedFullChunks

def encode (v : Pattern) : List ℕ :=
  List.replicate v.fives 5 ++ List.replicate v.fours 4 ++ List.replicate v.threes 3 ++
  List.replicate v.twos 2 ++ List.replicate v.ones 1

def jobs (present : Bool) := (if present then presentPatterns else absentPatterns).map encode

theorem job_names :
    jobs true = [[5],[4,1],[3,2],[3,1,1],[2,2,1],[2,1,1,1],[1,1,1,1,1]] ∧
    jobs false = [[4],[3,1],[2,2],[2,1,1],[1,1,1,1]] := by decide

private theorem encode_sum (p : Pattern) : (encode p).sum=value p := by
  simp [encode,value,List.sum_replicate]
  omega

private theorem encode_positive (p : Pattern) : 0∉encode p := by simp [encode]

private theorem encode_counts {S : Finset ℕ} (small : ∑p∈S,cost p ≤ 5) (j : ℕ) (hj : 0<j) :
    (encode (partition S)).count j = count S j := by
  by_cases bound : j≤5
  · interval_cases j <;> simp_all [encode,partition,List.count_replicate]
  · have ne (k : ℕ) (hk : k≤5) : k≠j := by omega
    have zero : count S j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
      exact ne (cost p) (bounded_cost small p mem) eq
    simp [encode,List.count_replicate,ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
      ne 4 (by decide),ne 5 (by decide),zero]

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


def origin (ps : List Nat) : Node := ⟨[47,61,73,127],ps,553314964869,40,128⟩

private theorem realizes_start
    {p : ℕ} {S : Finset ℕ} (pp : p.Prime) (large : 53≤p)
    (pr : ∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661} : Finset ℕ))
    (bal : ((2^(8*p)+1)/257)*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r))
    (no257 : ∀r∈S,¬257∣r+1) (total : ∑r∈S,cost r=4) :
    ∃ ps ∈ jobs false, Realizes true (8*p) (origin ps) S := by
  have dvd : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    change (256+1:Nat)∣256^p+1
    simpa only [one_pow] using (pp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 256 1
  have natbal : (2^(8*p)+1)*2^40*(∏r∈S,(r+1)) =
      2^(8*p+1)*553314964869*(∏r∈S,r) := by
    calc
      _ = (((2^(8*p)+1)/257)*257)*2^40*(∏r∈S,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^40*(∏r∈S,(r+1))) := by ring
      _ = _ := by rw [bal]; ring

  have small : (∑r∈S,cost r)≤5 := total.le.trans (by decide)
  have budget := (partition_value S (bounded_cost small)).trans total
  let ps := encode (partition S)
  have member : ps∈jobs false := List.mem_map_of_mem (f:=encode) (four budget)
  have sum : ps.sum=4 := (encode_sum _).trans budget
  have fixed : Disjoint (excluded true).toFinset S := by
    apply disjoint_left.mpr
    intro q hq hs
    have cover : ∀x∈(excluded true).toFinset,x≤127 ∨ x∈({257,331,661}:Finset Nat) := by decide
    rcases cover q hq with lo|hi
    · exact (Nat.not_le_of_gt (pr q hs).1) lo
    · exact (pr q hs).2.2 hi

  have ds : Disjoint (origin ps).openPrimes.toFinset S := by
    have old : ∀q∈([47,61,73,127]:List Nat).toFinset,q≤127 := by decide
    exact disjoint_left.mpr fun q hq hs => (Nat.not_le_of_gt (pr q hs).1) (old q hq)
  have st : State (8*p) 40 4 ([47,61,73,127]:List Nat).toFinset S :=
    ⟨(by decide +kernel),fun q hq => ⟨(pr q hq).2.1,by have := (pr q hq).1; omega⟩,ds,no257,total,natbal⟩
  refine ⟨ps,member,?_,?_,(by decide : ([47,61,73,127]:List Nat).Nodup),encode_positive _,encode_counts small,?_,?_,fixed,(by decide : 2≤128)⟩
  · change State (8*p) 40 ps.sum _ S
    rwa [sum]
  · change 553314964869=denominator ps.sum ([47,61,73,127]:List Nat).toFinset
    rw [sum]; decide +kernel
  · change ps.sum≤5
    omega
  · exact fun q hq=>(pr q hq).1

structure Excluded : Prop where
  m191p31 : Closed true (80,after (origin [3,1]) 191)
  m191p211 : Closed true (80,after (origin [2,1,1]) 191)
  m191p1111 : Closed true (80,after (origin [1,1,1,1]) 191)
  m281p31 : Closed true (80,after (origin [3,1]) 281)
  m281p211 : Closed true (80,after (origin [2,1,1]) 281)
  m281p1111 : Closed true (80,after (origin [1,1,1,1]) 281)
  m431p31 : Closed true (80,after (origin [3,1]) 431)
  m563p31 : Closed true (80,after (origin [3,1]) 563)
  m563p211 : Closed true (80,after (origin [2,1,1]) 563)
  m563p1111 : Closed true (80,after (origin [1,1,1,1]) 563)
  m647p4 : Closed true (80,after (origin [4]) 647)
  m751p4 : Closed true (80,after (origin [4]) 751)
  m751p31 : Closed true (80,after (origin [3,1]) 751)
  m751p22 : Closed true (80,after (origin [2,2]) 751)
  m751p211 : Closed true (80,after (origin [2,1,1]) 751)
  m751p1111 : Closed true (80,after (origin [1,1,1,1]) 751)
  m761p31 : Closed true (80,after (origin [3,1]) 761)
  m761p211 : Closed true (80,after (origin [2,1,1]) 761)
  m761p1111 : Closed true (80,after (origin [1,1,1,1]) 761)
  m863p31 : Closed true (80,after (origin [3,1]) 863)
  m1097p22 : Closed true (80,after (origin [2,2]) 1097)
  m1097p211 : Closed true (80,after (origin [2,1,1]) 1097)
  m1151p22 : Closed true (80,after (origin [2,2]) 1151)
  m1151p211 : Closed true (80,after (origin [2,1,1]) 1151)
  m1523p31 : Closed true (80,after (origin [3,1]) 1523)
  m1523p211 : Closed true (80,after (origin [2,1,1]) 1523)
  m1523p1111 : Closed true (80,after (origin [1,1,1,1]) 1523)
  m1951p4 : Closed true (80,after (origin [4]) 1951)
  m1951p31 : Closed true (80,after (origin [3,1]) 1951)
  m1951p22 : Closed true (80,after (origin [2,2]) 1951)
  m1951p211 : Closed true (80,after (origin [2,1,1]) 1951)
  m1951p1111 : Closed true (80,after (origin [1,1,1,1]) 1951)
  m2591p4 : Closed true (80,after (origin [4]) 2591)

private theorem selected (cuts : Excluded) {m : Nat} {ps : List Nat}
    (known : m∈({191,281,431,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset Nat)) (shape : ps∈jobs false)
    (ok : cost m=0 ∨ cost m∈ps) : Closed true (80,after (origin ps) m) := by
  rw [job_names.2] at shape
  simp only [List.mem_cons,List.not_mem_nil,or_false] at shape
  simp only [mem_insert,mem_singleton] at known
  rcases known with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬(cost 191=0 ∨ cost 191∈([4]:List Nat))) ok).elim
    · exact cuts.m191p31
    · exact ((by decide +kernel : ¬(cost 191=0 ∨ cost 191∈([2,2]:List Nat))) ok).elim
    · exact cuts.m191p211
    · exact cuts.m191p1111
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬(cost 281=0 ∨ cost 281∈([4]:List Nat))) ok).elim
    · exact cuts.m281p31
    · exact ((by decide +kernel : ¬(cost 281=0 ∨ cost 281∈([2,2]:List Nat))) ok).elim
    · exact cuts.m281p211
    · exact cuts.m281p1111
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬(cost 431=0 ∨ cost 431∈([4]:List Nat))) ok).elim
    · exact cuts.m431p31
    · exact ((by decide +kernel : ¬(cost 431=0 ∨ cost 431∈([2,2]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 431=0 ∨ cost 431∈([2,1,1]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 431=0 ∨ cost 431∈([1,1,1,1]:List Nat))) ok).elim
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬(cost 563=0 ∨ cost 563∈([4]:List Nat))) ok).elim
    · exact cuts.m563p31
    · exact ((by decide +kernel : ¬(cost 563=0 ∨ cost 563∈([2,2]:List Nat))) ok).elim
    · exact cuts.m563p211
    · exact cuts.m563p1111
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact cuts.m647p4
    · exact ((by decide +kernel : ¬(cost 647=0 ∨ cost 647∈([3,1]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 647=0 ∨ cost 647∈([2,2]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 647=0 ∨ cost 647∈([2,1,1]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 647=0 ∨ cost 647∈([1,1,1,1]:List Nat))) ok).elim
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact cuts.m751p4
    · exact cuts.m751p31
    · exact cuts.m751p22
    · exact cuts.m751p211
    · exact cuts.m751p1111
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬(cost 761=0 ∨ cost 761∈([4]:List Nat))) ok).elim
    · exact cuts.m761p31
    · exact ((by decide +kernel : ¬(cost 761=0 ∨ cost 761∈([2,2]:List Nat))) ok).elim
    · exact cuts.m761p211
    · exact cuts.m761p1111
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬(cost 863=0 ∨ cost 863∈([4]:List Nat))) ok).elim
    · exact cuts.m863p31
    · exact ((by decide +kernel : ¬(cost 863=0 ∨ cost 863∈([2,2]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 863=0 ∨ cost 863∈([2,1,1]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 863=0 ∨ cost 863∈([1,1,1,1]:List Nat))) ok).elim
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬(cost 1097=0 ∨ cost 1097∈([4]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 1097=0 ∨ cost 1097∈([3,1]:List Nat))) ok).elim
    · exact cuts.m1097p22
    · exact cuts.m1097p211
    · exact ((by decide +kernel : ¬(cost 1097=0 ∨ cost 1097∈([1,1,1,1]:List Nat))) ok).elim
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬(cost 1151=0 ∨ cost 1151∈([4]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 1151=0 ∨ cost 1151∈([3,1]:List Nat))) ok).elim
    · exact cuts.m1151p22
    · exact cuts.m1151p211
    · exact ((by decide +kernel : ¬(cost 1151=0 ∨ cost 1151∈([1,1,1,1]:List Nat))) ok).elim
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact ((by decide +kernel : ¬(cost 1523=0 ∨ cost 1523∈([4]:List Nat))) ok).elim
    · exact cuts.m1523p31
    · exact ((by decide +kernel : ¬(cost 1523=0 ∨ cost 1523∈([2,2]:List Nat))) ok).elim
    · exact cuts.m1523p211
    · exact cuts.m1523p1111
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact cuts.m1951p4
    · exact cuts.m1951p31
    · exact cuts.m1951p22
    · exact cuts.m1951p211
    · exact cuts.m1951p1111
  · rcases shape with rfl|rfl|rfl|rfl|rfl
    · exact cuts.m2591p4
    · exact ((by decide +kernel : ¬(cost 2591=0 ∨ cost 2591∈([3,1]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 2591=0 ∨ cost 2591∈([2,2]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 2591=0 ∨ cost 2591∈([2,1,1]:List Nat))) ok).elim
    · exact ((by decide +kernel : ¬(cost 2591=0 ∨ cost 2591∈([1,1,1,1]:List Nat))) ok).elim

theorem finish (cuts : Excluded) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
  refine ⟨0,?_⟩
  intro p S
  dsimp only
  rintro ⟨pp,big,_,pr,bal,free,total,_⟩ ⟨m,hm,listed,least⟩ _ off
  have neq : m≠383 := by rintro rfl; exact off ⟨hm,least⟩
  have known : m∈({191,281,431,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset Nat) := by
    simp only [mem_insert,mem_singleton] at listed ⊢
    omega
  obtain ⟨ps,shape,real⟩ := realizes_start pp big pr bal (fun t ht=>(free t ht).2.2) total
  have ok : cost m=0 ∨ cost m∈ps := by
    by_cases z : cost m=0
    · exact .inl z
    · right
      apply List.count_pos_iff.mp
      change 0<(origin ps).parts.count (cost m)
      rw [real.counts _ (by omega)]
      exact count_pos hm
  have below : m+1<2^128 := by
    have cap : ∀t∈({191,281,431,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset Nat), t+1<2^128 := by decide +kernel
    exact cap m known
  exact (close (selected cuts known shape ok) _ _ (by omega) (after_realizes real hm least below)).elim
end OMA.ElevenMiddleOutside



/- Each prefix-code symbol gives the child count and scan scale of a node.
Six exceptional cuts retain their explicit prices. References name earlier,
individually certified subtrees. The kernel checks every decoded tree. -/
