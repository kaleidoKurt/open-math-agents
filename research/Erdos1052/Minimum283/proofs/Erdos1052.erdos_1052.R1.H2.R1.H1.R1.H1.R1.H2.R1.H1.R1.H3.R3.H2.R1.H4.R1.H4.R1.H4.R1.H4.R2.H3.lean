import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2

/-! In the normalized tail beyond 991, all larger prime successors together contain exactly one factor of three. The finite forest excludes this balance for every p at least 53. This uses RGerhardt-Pressmind’s residual balance, the cancellation in PR 109296, and the verified dyadic rows of PR 67114. -/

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

/-! The normalized tail beyond 991 has exactly one remaining three-adic recipient. -/
namespace OMA.ElevenTail991
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenGuidedFullChunks

def origin : Node := ⟨[47,73,127,283,383,991],[1],36085911612411273,56,992⟩

private theorem one_recipient {S : Finset Nat} (total : ∑r∈S,cost r=1) :
    ∀j, 0<j → ([1] : List Nat).count j=count S j := by
  have small (r : Nat) (hr : r∈S) : cost r≤1 := by
    rw [←total]
    exact Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hr
  have eq := (partition_value S (fun q h => (small q h).trans (by decide))).trans total
  change count S 1+2*count S 2+3*count S 3+4*count S 4+5*count S 5=1 at eq
  intro j pos
  by_cases e : j=1
  · subst j
    have yes : count S 1=1 := by omega
    rw [yes]; decide
  have none : count S j=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro r h
    obtain ⟨m,eq⟩ := mem_filter.mp h
    have := small r m
    omega
  simp [none,Ne.symm e]

set_option maxRecDepth 100000 in
theorem registered (done : Closed true (78,origin)) : R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2.H3 := by
  refine ⟨0,?_⟩
  intro p S pp large pr bal no257 total
  exfalso
  have dvd : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    change (256+1:Nat)∣256^p+1
    simpa only [one_pow] using (pp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 256 1
  have natbal : (2^(8*p)+1)*2^56*(∏r∈S,(r+1)) =
      2^(8*p+1)*36085911612411273*(∏r∈S,r) := by
    calc
      _ = (((2^(8*p)+1)/257)*257)*2^56*(∏r∈S,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^56*(∏r∈S,(r+1))) := by ring
      _ = _ := by rw [bal]; ring
  have old : ∀r∈origin.openPrimes.toFinset,r≤991 := by decide
  have ds : Disjoint origin.openPrimes.toFinset S :=
    disjoint_left.mpr fun r h m => (Nat.not_le_of_gt (pr r m).1) (old r h)
  have fixed : Disjoint (excluded true).toFinset S := by
    have bounded : ∀r∈(excluded true).toFinset,r≤991 := by decide
    exact disjoint_left.mpr fun r h m => (Nat.not_le_of_gt (pr r m).1) (bounded r h)
  have real : Realizes true (8*p) origin S := by
    refine ⟨⟨(by decide +kernel),fun r m=>⟨(pr r m).2.1,by have := (pr r m).1; omega⟩,ds,no257,total,natbal⟩,
      (by decide),(by decide),(by decide),one_recipient total,(by decide),fun r m=>(pr r m).1,fixed,(by decide)⟩
  exact close done (8*p) S (by omega) real
end OMA.ElevenTail991


/- Each prefix-code symbol gives the child count and scan scale of a node.
Six exceptional cuts retain their explicit prices. References name earlier,
individually certified subtrees. The kernel checks every decoded tree. -/
namespace OMA.ElevenResidual283Trees
open ElevenCensusReplay ElevenGuidedFullChunks
private def codebook : Nat := 0x3213203003014415604405613213203003017a05024229263213203003014415ff4405233213203003016805424227a13213203003014415604405613213203003018825024226433213203003014415ff4405233213203003018635424226813213203003014415604405613213203003017625024227c03213203003014415ff4405233213203003016805424227443213203003014415604405613213203003017245024226433213203003014415ff4405233213203003017035424226813213203003014415604405613213203003017a05024228c13213203003014415ff4405233213203003016805424227a13213203003014415604405613213203003019a25024226433213203003014415ff4405233213203003018255424226813213203003014415604405613213203003017625024227c03213203003014415ff4405233213203003016805424227443213203003014415604405613213203003017245024226433213203003014415ff4405233213203003017035424226813213203003014415604405613213203003017a05024229643213203003014415ff4405233213203003016805424227a13213203003014415604405613213203003018825024226433213203003014415ff4405233213203003018635424226813213203003014415604405613213203003017625024227c03213203003014415ff4405233213203003016805424227443213203003014415604405613213203003017245024226433213203003014415ff4405233213203003017035424226813213203003014415604405613213203003017a05024228c13213203003014415ff4405233213203003016805424227a13213203003014415604405613213203003019455024226433213203003014415ff4405233213203003018255424226813213203003014415604405613213203003017625024227c03213203003014415ff4405233213203003016805424227443213203003014415604405613213203003017245024226433213203003014415ff440523321320300301703542422681
private def extra : List (Nat × Nat × Bool × List Nat) := [(0,4,false,[0,0,1,0,0,0,0,0]),(1,4,false,[0,0,0,1,0,0,0,0]),(0,4,false,[1,0,0,0,0,13,0,0,0,0])]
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
private def x0 : Box := ⟨(72,⟨[47,73,283,1523,7927,8191,48991,524287],[],633827908470371930798445645407,100,524288⟩),u 69 0x2100ef133e885af106a0681c2bb628b65daf0752ed2d514856c1aa6fd30e2cff6c0025a7f3⟩
private def x1 : Box := ⟨(73,⟨[47,73,283,1523,7927,8191,48991],[],1208933100516266721849761,81,48992⟩),u 57 0x82608a101653cb7ac8f134340594f2975e9e05d5df44ae1d4f6698280702bc9⟩
private def x2 : Box := ⟨(75,⟨[47,73,283,991,1531,6091],[],2306097800643919771,62,6092⟩),u 77 0x90a1ff27216fc9296e916dc48c9b849a1991f46d9abffff2461b2f17ef977e611b7f828fd⟩
private def x3 : Box := ⟨(74,⟨[47,73,127,1531,1697,7927,8191],[],18891236260016815674491,75,8192⟩),u 92 0x10ce4440e5b81e597a646c102221145d301f2c6329267bb9f9de0ec2f08eb0cd97116131cff73ed7ec52e32fb5fdd49⟩
private def x4 : Box := ⟨(68,⟨[47,283,6121,6143,7927,74167,131071,524221],[],5192313540834557769893026475564249,113,524222⟩),u 77 0x409efc43ad7f68b9b138248909fee5ef5a5661ffdf917140ae865d6032eb0c79f3ffe629df079a⟩
private def x5 : Box := ⟨(71,⟨[47,283,6121,6143,7927,8191,74167],[],618980273011411469980476749,90,74168⟩),u 92 0x22800e05210ffed5de0fe31118350ca58ddb4cc6d67458478d3a9ea3a6e3a5fdcc735e5f7fffd7f8f27ff70237806dccf99⟩
private def x6 : Box := ⟨(67,⟨[47,6143,7927,18541,131071,391711,524287,579583],[],170141640864691996400061315376755669179,128,579584⟩),u 60 0x1008a1b7259eb5867e4e90684a16cc6df23f5fc728b0e6289dbffbffef5ffe5⟩
private def x7 : Box := ⟨(68,⟨[73,127,283,7927,12241,49141,131071,770047],[],324518703422480594383821818851319,109,770048⟩),u 55 0x43981142d2d3ad016bfbf970c4f2b74419e9c6261b94d7f896fe9f49⟩
private def x8 : Box := ⟨(68,⟨[47,127,283,12241,49141,131071,1157341],[],39614116754058697703255154949,96,1157342⟩),u 47 0x130774a33f3fc9752c200eed2f74d82e40e4735b9bcf2f9⟩
private def x9 : Box := ⟨(66,⟨[73,127,7927,49141,391711,524287,579583,770047],[],85070753814792329088060689055946047653,127,770048⟩),u 56 0x219e941784c290cff66f714b47e5f6296be60846ae71774c322eae795ba⟩
private def x10 : Box := ⟨(69,⟨[47,73,127,283,7927,12241,49141,131071],[],19807075491309735556452561319,95,131072⟩),u 89 0x8cac3573105569e867d9c666f30cd79b79287f72ffdd867b4c03c0a00e0561a09f972e1ce9da68cb4cc0703fa2f3c9304add6⟩
private def x11 : Box := ⟨(69,⟨[47,73,127,283,7927,49141,391711],[],4835736338541605947517719,83,391712⟩),u 81 0x14200381506a414749e4154d007edb2b65c12b6eee514ad92f128a5659bf9bebd816789495bbdffadaf23⟩
private def x12 : Box := ⟨(70,⟨[47,73,127,283,7927,24571,97927],[],604474713453475465254673,80,97928⟩),u 89 0x1ec508d3b40cb2e2c09ad9a2df718dd08534cec0a3c09d320278844363f2244fbccf3133d79a46f98717eff79fd⟩
private def x13 : Box := ⟨(70,⟨[47,73,7927,12241,24571,71881],[],151118119202745037587619,78,71882⟩),u 84 0x23dddd0636e19b31ecd1d0b3e3589a3b9d0b2da5ff8a5b4b81b34ac030129eff1022b6daee5bf77f7fd⟩
private def x14 : Box := ⟨(70,⟨[47,283,7927,12241,24571,74167],[],604472736003270151862743,80,74168⟩),u 65 0x7e065944508f7ebd190bdf76fcf34c3cfe5ff48aa08ab6641ef74bddfcbb9fa⟩
private def x15 : Box := ⟨(71,⟨[47,283,6143,7927,12241,18541],[],37779555349948648778537,76,18542⟩),u 82 0x7d88a3f2e7af3485001c0ac0242271dae5c5299fbcbcbdad4c1ed0db21c03999bfcfde8fe2effdfc9ffcd49⟩
private def x16 : Box := ⟨(72,⟨[47,73,127,283,6121,6143,7927,8191],[],77373577346917035045087437,87,8192⟩),u 84 0x469a11323b8dd19a4fe74d0307fd4786729725df0ddfd422670cfbfcf6effffd0071a76dff403815fdf9⟩
private def x17 : Box := ⟨(72,⟨[47,73,127,283,6143,7927,12241],[],18890796486132027551147,75,12242⟩),u 63 0x100bc0a45df19fcf8c273c8608a04e0513c823f07ce23e366024a66c3c16ef9a10ac9ba07c0a902e0500f02803815a⟩
private def x18 : Box := ⟨(69,⟨[47,127,283,991,6121,9343,24571,262111,524287],[],83076977773305254881676701057071409,117,524288⟩),u 77 0x3e04ecffaffcc8b919fb98701466a41807f31e89f9d7b2891e8f7dc08dddf5d2052edbbe3bfa⟩
private def x19 : Box := ⟨(69,⟨[47,127,991,6121,8191,9343,24571,524287,579583],[],5316937688780851416493201285800816829,123,579584⟩),u 76 0x10d037dc763f17f9bf94085b0fbee451a1dbffbfbf17fd11a9e94d23ec3ddfb78042df7fa9⟩
private def x20 : Box := ⟨(70,⟨[47,127,283,991,6121,8191,9343,24571,131071],[],649037651200973758142492268803857,110,131072⟩),u 60 0x83220ff2ed1a065637333d0620d8f165b62fdcf60e0e2ff79a6ffc9fa⟩
private def x21 : Box := ⟨(67,⟨[73,127,283,991,6143,97927,524287,770047,33548287],[],5444517925281600030242429154530004591493,133,33548288⟩),u 55 0x119483004acd42a9e13aea29f6fd6629595d279a12fb1ff516eb79aee56e⟩
private def x22 : Box := ⟨(68,⟨[73,127,283,991,6143,16381,97927,524287,770047],[],2658456097446581701635056120163631759,122,770048⟩),u 78 0x194a40835bfbfc9bf8927b7dade500e055dc8acac11d534a64f6dc9d8f5a9b8fcd62965e3e4eb5a92e16f136⟩
private def x23 : Box := ⟨(68,⟨[47,73,127,283,991,6143,16381,97927,1048573],[],324518678523780741553697083283261,109,1048574⟩),u 69 0x32a8a6822da2bb96ee6a8b96d2ee6c37f11b2b3ff46cacf1e2cde1ab51b3c067b17359⟩
private def x24 : Box := ⟨(65,⟨[127,283,991,6143,131071,391711,770047,16777183,153064063],[],5708990787960483299259837952928778336122552443,153,153064064⟩),u 34 0x1e0816932b999262f6615e9a5c0da6fcdf9⟩
private def x25 : Box := ⟨(65,⟨[73,127,283,991,6143,391711,524287,770047,33548287,67108351],[],1461501673036280852326252314084928020688592808499,161,67108352⟩),u 57 0x21c95054c1db918dff97ff2b859d97f9ad09a51b6efc7eff1f1f8e63⟩
private def x26 : Box := ⟨(66,⟨[73,127,283,991,16381,131071,391711,524287,770047,25161727],[],5708990938649714932141429081534717933687577753,153,25161728⟩),u 92 0x1194cc5e66426fa6ce1e34654a8022adb91f7f25fe301626673f099d97b0127656f97cbc57e6bf24da134a36dddeae⟩
private def x27 : Box := ⟨(66,⟨[73,127,991,16381,131071,391711,524287,770047,27815503],[],22300745938658754378458576743956666474283499,145,27815504⟩),u 82 0x275608f095b988fbe619be1004ed974bde2bb750f1440d8c3fe6c4e26c46cbfcb628595b2b6c52b656eae⟩
private def x28 : Box := ⟨(66,⟨[73,127,283,991,6143,16381,131071,391711,770047,16777183],[],44601490822332276750930129183919684716939193,146,16777184⟩),u 65 0x63a9017ba29eb6d161d6a68a9db82ebc80702b02d3b9d2ba43e173293d3650ecdb3ad00062f5823d6⟩
private def x29 : Box := ⟨(64,⟨[47,73,991,6143,131071,783421,16777183,33548287,1177714687],[],365375409715323607583658551755201925369670601547,159,1177714688⟩),u 40 0x2850b3f753e9853506b72d4d0ec2be595df17269⟩
private def x30 : Box := ⟨(64,⟨[47,73,127,283,991,6143,131071,783421,16777183,33548287,2147483647],[],23945242860285031032799653887818705780716149833332887,175,2147483648⟩),u 40 0x30c78ad8357f7f935fc1d31e5c71b2f43fd79fa⟩
private def x31 : Box := ⟨(64,⟨[73,127,283,991,6143,783421,16777183,33548287,1577046271],[],2854495389014697276367049711621247607729626343,152,1577046272⟩),u 32 0xcc045cb1b674cee49883f6e9b9b15bc76⟩
private def x32 : Box := ⟨(64,⟨[47,73,127,283,991,16381,783421,16777183,67108351,100646911],[],45671926480220729643135278814475177971288968251,156,100646912⟩),u 90 0x94a45d313c899a48145045affefc86c395ffdb70bc6dd46a9a6fe88cbcbe61f3f38e310767f3cba721bcdce9⟩
private def x33 : Box := ⟨(65,⟨[47,73,127,283,991,6143,131071,783421,16777183,33548287],[],11150372620409076871913266721988084028802921,144,33548288⟩),u 75 0x262856b2ab089ccd92b39c4f5b7cde51649a4ea1f668b542fc36dfbefe9f205c0a6737c5ca03c0ad7f803815a⟩
private def x34 : Box := ⟨(65,⟨[47,127,283,991,6143,16381,131071,783421,16777183,38273023],[],2854495401328458900355667057832685447433641373,152,38273024⟩),u 45 0x101bf68bf2496bfdff5fc7f3234e4d0d938eb35cf3⟩
private def x35 : Box := ⟨(65,⟨[47,73,283,991,6143,131071,783421,16777183,66572383],[],174224574770069935735367614433090295276407,138,66572384⟩),u 29 0x6993bd98d1bd18874cff6451a49ae⟩
private def x36 : Box := ⟨(66,⟨[47,73,127,283,991,6143,16381,131071,783421,16777183],[],5444518043348117542896041820939674340923,133,16777184⟩),u 70 0x54af86ba48f28fb7c96ff6f01f0280b814c10da19717300f028a156376280702aee63bfe6bdb5e5bf991b6⟩
private def x37 : Box := ⟨(66,⟨[47,73,127,283,991,16381,131071,524287,783421,25161727],[],696898323390256557917983859993699066981083,140,25161728⟩),u 53 0x18aa9c3475515f45085b2e2580b124df0dd9c3b5acfe316c5f9c0b8ba⟩
private def x38 : Box := ⟨(64,⟨[47,127,991,6143,16381,391711,1048573,4194271,21154813],[],5575186488364693770309417367237099146229781,143,21154814⟩),u 73 0x102050299feebe7cf993413469c2b9b9fe73310347e580903766efd98d02637665f6bbfecea704e9⟩
private def x39 : Box := ⟨(65,⟨[73,127,283,991,16381,391711,1048573,4194271,9239071],[],174224583611109919970226221461705429140533,138,9239072⟩),u 53 0x71f0276514b6ea04266a1b51d3d40bf2058bb8f2fb9bdcd3b0b5⟩
private def x40 : Box := ⟨(66,⟨[47,73,127,283,991,6143,16381,391711,1048573,4194271],[],5444518827140008687423625696419591667483,133,4194272⟩),u 94 0x804712e25433b2b3b2b001e05618070287812de9d96c4a76d1b6680e592dd3161054ee9089659bdf9c8a350eb43a9b9fc1cf5fd7b8ce⟩
private def x41 : Box := ⟨(65,⟨[47,73,127,283,16381,391711,524287,1572607,2029567,4194271],[],1427247693759324873876501460506923763289146601,151,4194272⟩),u 59 0x13a8a1483616a8dae5b5b48faeb9bfb8a46476a467e2a35effe6bf27c7e39⟩
private def x42 : Box := ⟨(66,⟨[47,73,127,283,16381,131071,391711,524287,1572607,2029567],[],44601501063886542034090530375863410966547401,146,2029568⟩),u 87 0x8601c0a405a732c0fe4b344c0edd6f2f046b8c591a2f9a9518c2fa3f22d278bf93eef58009cf361dc4667ff75eff3⟩
private def x43 : Box := ⟨(67,⟨[73,127,283,6143,16381,131071,391711,524287,745231],[],1361129502931488119783306616672345675031,131,745232⟩),u 89 0x41c7cb730cb9e1bbbfb066520f7d46d72d4f7d8728f23e95b30b0952fde56632e5fa1fb9e01f2f9bff89b43fb09⟩
private def x44 : Box := ⟨(67,⟨[47,73,127,283,991,6143,16381,131071,524287,783421],[],170141198995853743874185378926545597147,128,783422⟩),u 73 0x10ca27224ec1b78a6edf9ad87ce0e8a06b00f0280381506a9461c7a10fd797eb61d8fe5e29b46a14f40d73d9⟩
private def x45 : Box := ⟨(67,⟨[73,127,283,991,6143,16381,131071,391711,524287,770047],[],1393796671274797585560991057881987681793177,141,770048⟩),u 61 0x34280f81405c0a01e0554d1ad5de68ca11fa6199fd842400c370c97e3dfcb3e803815af69ebcb16cce7f39⟩
private def x46 : Box := ⟨(67,⟨[47,73,127,283,991,16381,131071,391711,524287,1572607],[],21778087421756248084337060861987133348073,135,1572608⟩),u 35 0xa78038158112023c9420d8e5946697c8f1b75e⟩
private def x47 : Box := ⟨(64,⟨[73,127,991,16381,391711,770047,4636663,67108351,100646911],[],365375413207116489664092589775815535479445463347,159,100646912⟩),u 61 0xf0c3d5fe77223f7fbc9141abfd295f3d990d9a59cbdd2f25c2d3fa1bac535e⟩
private def x48 : Box := ⟨(65,⟨[73,127,991,6143,16381,391711,770047,4636663,67108351],[],22300745656578735893906577808362492460898611,145,67108352⟩),u 45 0x29c80702bd8a106afef14dde7fcb7fc8bcde68c27fc7cbe5⟩
private def x49 : Box := ⟨(65,⟨[73,127,991,6143,131071,391711,770047,4636663,33548287],[],89202981296610174968507082559827204827736337,147,33548288⟩),u 36 0x278687d8b608ab6eb2b72b7484b6f27cc2c6c6⟩
private def x50 : Box := ⟨(66,⟨[73,127,991,6143,16381,391711,579583,770047,4194271],[],174224574074911459927574370036047976739771,138,4194272⟩),u 62 0x62a99e38c192751042179de2ffecf96f4223fa378f0ee600cf2d8f9f9783d369⟩
private def x51 : Box := ⟨(65,⟨[47,73,127,991,6143,131071,783421,4636663,33548287],[],10889036044209127389330887537569576147907,134,33548288⟩),u 92 0x14ca7765f3dffdbf1f19a50231ee8df4669c347fee1dddf8f16fcfd14b3553c0dda63af1a65c0b8f47777ee59fe9⟩
private def x52 : Box := ⟨(66,⟨[47,73,127,991,6143,16381,131071,783421,4636663],[],5316912289446841675243486165267610441,123,4636664⟩),u 81 0x9d4f04200ec5e6a575612ddb9a70c9e436c7927c71a12ee12a6f4dc9ff79401b8038144f012b87f314dddcdb51de⟩
private def x53 : Box := ⟨(66,⟨[47,73,127,991,6143,16381,131071,579583,6267367],[],5316912587809113152541435496481092787,123,6267368⟩),u 69 0x98b32b1777e8c1e3cf75d96f35e4aef323173f9442cd1a9a4653a68e02b28ed73abb9⟩
private def x54 : Box := ⟨(67,⟨[73,127,991,6143,16381,131071,391711,579583,770047],[],5444519237925427318398620464675469076571,133,770048⟩),u 66 0x1202e05342a407815c6a776e8b8e157d0b18925e8d264a2ec52b46d90a697f967b162ee2e500e056b9⟩
private def x55 : Box := ⟨(67,⟨[47,73,127,991,6143,16381,131071,579583,783421],[],664614179519725466065281311608002881,120,783422⟩),u 63 0x132752032f7acef9ae3a3523f8fdf70e8ac1db2ef2b840012b6f1293a475bfd3203c0a00e056⟩
private def x56 : Box := ⟨(66,⟨[73,127,283,6143,16381,745231,783421,4194271],[],166153568987415657366058985517680443,118,4194272⟩),u 76 0x1489fb84abda262d2fbb9475f97ffd80ddfe56fec38808220ebc7d8f0fe3ae7d701dabc79e6⟩
private def x57 : Box := ⟨(62,⟨[73,127,283,16381,770047,6267367,64946143,67108351,100646911],[],23384026373404996674173917109024061542158380315887,165,100646912⟩),u 43 0x46503f1eb48df995e0811d389cd4d4f67cf653afebf399⟩
private def x58 : Box := ⟨(63,⟨[73,127,283,6143,16381,770047,6267367,64946143,67108351],[],1427247717635635082426428097736003145227963631,151,67108352⟩),u 78 0x66500702848491e18accacfd4a2493be7cd4b7cc441eb7dcb63295d7006cd7984572dcbfdcdffbb97e⟩
private def x59 : Box := ⟨(64,⟨[73,127,283,6143,16381,131071,770047,6267367,64946143],[],2787593240045792898244726013284928849587951,142,64946144⟩),u 72 0x1e04fcace0996e0016300e05203c4330cb89900a2d95e16cb28e92ba5f134fd5cdfcfffca599⟩
private def x60 : Box := ⟨(64,⟨[127,283,6143,16381,131071,770047,2029567,6267367,38273023],[],45671927154818942015245258013897281659963307369,156,38273024⟩),u 62 0x29cb3bf9e12ddd3412fd8e7ca4e6db9b44d4cc1f27f2ea9e406cf32b6603dc9⟩
private def x61 : Box := ⟨(64,⟨[73,127,283,6143,131071,770047,2029567,6267367,33548287],[],178405964792028030381269086475610807150219013,148,33548288⟩),u 55 0x2194ce466704ecfbee68de7dcc6d0b248d9247cd0865faf381bf3fe9⟩
private def x62 : Box := ⟨(64,⟨[73,127,283,6143,16381,770047,2029567,6267367,67108351],[],44601491862859400093011811263953991778247439,146,67108352⟩),u 52 0x1a7863684bdda83141156f9d2feeb9b17301ff9afff802ff8c5cba⟩
private def x63 : Box := ⟨(64,⟨[73,283,6143,131071,770047,2029567,6267367,66572383],[],2787593241094288390535017880138780967290971,142,66572384⟩),u 24 0x903f795b28f81bc7773de25⟩
private def x64 : Box := ⟨(65,⟨[73,127,283,6143,16381,131071,770047,2029567,6267367],[],87112290092731446040018940625999194293519,137,6267368⟩),u 80 0x8952014dc0b80942e6d4a0c8bfe9f43736bd21f951775dcd2d39ed0270280f814cd0d01db7dc94278a696ee8170280781401c0a⟩
private def x65 : Box := ⟨(66,⟨[73,127,6143,16381,131071,770047,783421,2243623],[],42535306683140158524519404626114422871,126,2243624⟩),u 81 0x24801cdd897b33f934fe5c3a457f18a261c5e32f93777c63bfc5cbe79fffcf8ccf1d4c7cdff8b9a3⟩
private def x66 : Box := ⟨(66,⟨[73,127,283,991,6143,16381,770047,783421,4194271],[],170141262000654820485717541283635372981,128,4194272⟩),u 66 0x654d9e9ca5eed8c4e553d7be507e57095bae735812240e5fb7965e6d73196f7e59266⟩
private def x67 : Box := ⟨(68,⟨[73,127,283,991,6143,16381,131071,391711,770047],[],2658461245987021584668303921100442471,122,770048⟩),u 94 0x10aaa9e23c3fe087236da494f711c166ad00ecccb2f9fff97c881702b4de089367ec2ea257d1f64f9fcd23eff300f0287dd9201c0a⟩
private def x68 : Box := ⟨(68,⟨[47,73,127,283,991,6143,16381,131071,391711,524287],[],85070708086539505408587501438812723177,127,524288⟩),u 87 0x14a81381407c0a02e05332b4d098c247477ef0334c03c0af1d900e050c8457613378000b0015c844feec908d4f2fe6078e02fa5e7abfcfd8f2ef9⟩
private def x69 : Box := ⟨(68,⟨[73,127,283,6143,16381,131071,391711,745231],[],2596153448266861699380886073223913,112,745232⟩),u 70 0x726cfcfc2e4e7a77335fcbeb9c52d4d1d4acc9d70f67bb5ed367e56637347dd81bba3a600e056⟩
private def x70 : Box := ⟨(68,⟨[47,73,127,991,6143,16381,131071,391711,579583],[],332307513934208021023048153995466571,119,579584⟩),u 63 0x1f0fa01e050070290bc89e3388acde596842c8e619a5f2cf83a369b5fcf3f946fd9⟩
private def x71 : Box := ⟨(66,⟨[73,127,12241,16381,131071,524287,579583,745231,1572607],[],22300750049650204916846181557807865594693989,145,1572608⟩),u 76 0x113268745b2466ba434875eb4e73efe268977cf01932a26ddcf37ab8fedd9ff7ce63f6f8ffd⟩
private def x72 : Box := ⟨(64,⟨[73,127,991,6143,16381,524287,770047,1566847,4636663,67108351],[],46768053697743025889611767060185433480817496926189,166,67108352⟩),u 42 0x213f970f8a0479c6c38da0da8dac26f37bbdef00e986⟩
private def x73 : Box := ⟨(64,⟨[127,991,6143,16381,131071,524287,770047,1566847,4636663,38273023],[],47890486448832478030479052914215391588346979127498619,176,38273024⟩),u 26 0x10fad095cebf1e3e6bfb77b79⟩
private def x74 : Box := ⟨(65,⟨[73,127,991,6143,16381,131071,524287,770047,1566847,4636663],[],91343856239544258007133924663795791253524172269,157,4636664⟩),u 69 0x885588917a666af159d8dd4a1d8f1c016751fec2700f02b03ab9ef09988e8c6cdf9ffe08335e00e056⟩
private def x75 : Box := ⟨(64,⟨[73,127,991,12241,131071,524287,770047,1572607,4636663,33548287],[],374144424879368641849496467782543434317552088316161,169,33548288⟩),u 67 0x2857c27ca0d20ecf1f9a9434ccc753f79a036f94d6f7e027adedc45bcc7c0119a619a6e⟩
private def x76 : Box := ⟨(65,⟨[73,127,991,12241,16381,131071,524287,770047,1572607,4636663],[],182687712906144439569644841739485655334825911043,158,4636664⟩),u 64 0x19942bf27e0a01c0a4358c69cfd9cd2c5f77b8c598f9f896f1bcf28689ff8b9599335e76⟩
private def x77 : Box := ⟨(63,⟨[73,127,12241,16381,579583,770047,2029567,4194271,16777183,25161727],[],766247821141768907229666186957320838865321010295671819,180,25161728⟩),u 79 0x1868104c46c7a037f3b176eee597ff78c46fccc7f20979e06095c4f20437f4fd3a9e6694bbf585ebc5⟩
private def x78 : Box := ⟨(65,⟨[73,127,6143,12241,16381,524287,579583,770047,2029567,4194271],[],5846007516988374918970922321511982878001954651819,163,4194272⟩),u 87 0x480070290404eccae7df9677014b4ca2908ff2e9869a26665ee9009902221969e75e7f361e79d7f608e598b9e0f66fdf3⟩
private def x79 : Box := ⟨(65,⟨[73,127,6143,12241,16381,131071,524287,770047,2029567,4636663],[],1461501912493486383937919557853135869215505303459,161,4636664⟩),u 60 0x2d040043e2594de93ff2a04421d74667f96fb3ba006fe0406afdd1de39b0031a⟩
private def x80 : Box := ⟨(65,⟨[73,12241,16381,131071,524287,579583,770047,2029567,3120643],[],730750879682752173885348538278097119442090201697,160,3120644⟩),u 47 0x121048d3fff9cc334635130a574bceffacc66a5cb604c5⟩
private def x81 : Box := ⟨(66,⟨[73,127,6143,12241,16381,131071,524287,579583,770047,2029567],[],182687778462379586107916670048954182455686387019,158,2029568⟩),u 49 0x4561e1cc4fb8adbd8734a575cb783dfacc63869735e09f1f0170280781401c0a⟩
private def x82 : Box := ⟨(66,⟨[73,127,991,6143,16381,131071,524287,579583,770047,1566847],[],11417984492486035687421902661120024483576076229,154,1566848⟩),u 35 0x7e1a9311c455c5df745bd7af1b4fc01330d4601c0a⟩
private def x83 : Box := ⟨(65,⟨[73,127,991,6143,131071,579583,1048573,1566847,3079627],[],5575187853257760960272510091279235277277751,143,3079628⟩),u 85 0x48993a45599bd21d14b2d4b0b95d47aea119548a96dcb8b48a94da04a3b8bf235f6ff91f38f5ac4c45737f735fae0ace⟩
private def x84 : Box := ⟨(65,⟨[73,127,991,12241,131071,579583,1048573,1572607,3079627],[],11150375732580953091130684493491429612991897,144,3079628⟩),u 62 0x258268209dbb2d673c8ed2866cf033676a3dda1a45f7dc5e34cce27fd80fad763d⟩
private def x85 : Box := ⟨(66,⟨[47,73,127,991,6143,16381,131071,579583,1048573,1566847],[],1393797415900731798896596057524668472715391,141,1566848⟩),u 83 0x32abb07854d9a36bb86c57d9c315c33d9b18bffbefcf180702a42919778975dec21ee54463fdf9e0086eecfd63⟩
private def x86 : Box := ⟨(67,⟨[47,73,127,991,6143,12241,16381,131071,579583,1048573],[],10889049261377057204879118599428959416273,134,1048574⟩),u 83 0x46500f0290f020896d7e4737379c7fec52d9800702a4290456b49d77bfe284cad9aee5bc4d1ffe7b4b81893cfefe707d6⟩
private def x87 : Box := ⟨(67,⟨[73,127,991,6143,12241,16381,131071,524287,579583,770047],[],89203060779081533072298386807882466956540587,147,770048⟩),u 83 0x2181702861152f381bed43de6fffb62c4be3d203c0a00e0578244753668920472365db86c3bc617fb0f2c74c481b6ecdfdb06⟩
private def x88 : Box := ⟨(67,⟨[73,127,6143,12241,16381,131071,524287,579583,745231],[],87112360275009082882237007281293875932261,137,745232⟩),u 77 0x201bc340568cf29d35777ff6eee79a403815ede17fca4f4db914d8cb2dc7fe1fe3b149ef3497eb9⟩
private def x89 : Box := ⟨(65,⟨[73,127,283,12241,16381,131071,770047,1048573,1572607,2029567],[],45671950818473984003355085144377021835362932549,156,2029568⟩),u 90 0x19cd003a6822c1abd40afff3fd7f8cf3fe723b1d5ffa71e7e052b6617c256a6bdb3b2f9d007b607bcb4eb9bde70f7a⟩
private def x90 : Box := ⟨(68,⟨[47,73,127,991,6143,12241,16381,131071,524287,579583],[],5444529823006689272730137485076204370587,133,579584⟩),u 82 0x13a80b81403c0a00e0520801eea2d1329f29dfeb1f725de2964d633d81aff706734be3ff8b61bbd22fe0ae1bbd3be⟩
private def x91 : Box := ⟨(68,⟨[73,127,283,991,6143,12241,16381,131071,524287,770047],[],43556257171932361472749275714834179312887,136,770048⟩),u 79 0x14131e29e2119ace6cd6a7352413bcce77bd8211389bf7825bbb7d80de2dff24cf932800e057972999fbb0⟩
private def x92 : Box := ⟨(69,⟨[47,73,127,283,991,6143,12241,16381,131071,524287],[],2658466414492649135986785168434142887,122,524288⟩),u 58 0x4c07815c45a629eb3d31f72f7eebb073cb2797616c5b3dbde2f6af401c0a11c13be⟩
private def x93 : Box := ⟨(67,⟨[47,127,283,991,6143,16381,149503,524287,783421],[],2658458734900568088049981559263169027,122,783422⟩),u 56 0x438355e2c03b6cf1b95bf0957f3148ffb9287a9e2706b8f8ff7bf319ef48fe⟩
private def x94 : Box := ⟨(67,⟨[47,127,991,6143,16381,149503,391711,524287,579583],[],2722260522447499187643017073968882930957,132,579584⟩),u 44 0x10240841d7bef0d53d159a4526d2897f98e6feff1349⟩
private def x95 : Box := ⟨(69,⟨[47,127,283,991,6143,16381,149503,391711],[],2535311888620073327985340329311,102,391712⟩),u 89 0x9a180f02859a08d6a036cad9b53e5732821c10d65bf2b46361af803814267f0e03336fd44e3e843ae88d889f2b37bcf8f67f3⟩
private def x96 : Box := ⟨(70,⟨[47,73,127,283,991,6143,16381,97927],[],309486014348815715790600257,89,97928⟩),u 85 0x19fc00781401c0a41a40cf2ff22848dbfdbb8f885727fdfcb27f7e911f7377c87eeff931032ebde6323ce0a3d4f9⟩
private def x97 : Box := ⟨(65,⟨[47,8191,18541,97927,524287,2029567,4194271,27815503],[],22300746388016466672775803933981348172711771,145,27815504⟩),u 41 0x21001895acc534b8b02dfc2cfcbf9c8c46a7347afa199⟩
private def x98 : Box := ⟨(67,⟨[47,283,6143,8191,18541,97927,131071,524287,2029567],[],43556157239665586924481333288175260655433,136,2029568⟩),u 68 0x10caa672c69c83e272b33338c37a504186c488ccf919900e0508446d85cfd7fa19d49fc9ffddd⟩
private def x99 : Box := ⟨(67,⟨[47,6143,8191,18541,97927,131071,524287,2243623],[],170141247215482882537918669518807652019,128,2243624⟩),u 48 0x5e1f924d9e9a1f34add22d317d4e01ae170088d4695dbfbf1f9⟩
private def x100 : Box := ⟨(66,⟨[47,991,6143,18541,131071,579583,1048447,50138623],[],5444518026793511226629051631174466312931,133,50138624⟩),u 57 0xe082098ebcc4cbdbb2fa7ae3dac00f73c2194fb4fdff9b02cc5b79e3bbfa⟩
private def x101 : Box := ⟨(65,⟨[47,6143,8191,18541,97927,2029567,4194271,4636663],[],43556145387199209461821635425900107448099,136,4636664⟩),u 91 0x404e514ad96e567b286376fdca85928caf4de2692129d379b8fbcc465beff9de3dfa1169ec5bc7d7eeee479f9a⟩
private def x102 : Box := ⟨(68,⟨[47,991,6143,8191,18541,97927,131071,579583],[],83076833012676679648748854890261707,117,579584⟩),u 94 0x9a081c6259900e7fb5bff9cd807815763ee79cc7cd730fc1814d2cc638190e0214d3dfe7e53fdd100e054fef911c5b9f9ffa⟩
private def x103 : Box := ⟨(68,⟨[47,283,991,6143,8191,18541,97927,131071,524287],[],21267665381092911267359491600219004009,125,524288⟩),u 55 0x988a83bf72d99f8180781401c0a147923efa2bbee1837be37d1790db3f125⟩
private def x104 : Box := ⟨(68,⟨[47,283,991,6143,18541,97927,131071,1048447],[],5192306069600012638759596962762519,113,1048448⟩),u 53 0x20d408a15ebd1c38f477fef02eeccb888d92447cb7fb29fcf4bdce⟩
private def x105 : Box := ⟨(68,⟨[47,283,991,6143,18541,97927,524221],[],19807132423301106255482818427,95,524222⟩),u 84 0x930450900256d4ecaddc76ff0e34eb0bfc0bfde1ff4f8f49cae61b41ed3373b14f6687cf2793432fa66⟩
private def x106 : Box := ⟨(69,⟨[47,283,991,6143,8191,18541,97927,131071],[],40564929859204808182082507482007,106,131072⟩),u 74 0x14c0b81403c0a663e69209ed3f7be5dde5f164a00629a5e39d3b23947b027f1cfbefe22f0b4ddcd3c601c0a⟩
private def x107 : Box := ⟨(64,⟨[283,991,6143,18541,131071,391711,524221,770047,1048573],[],178406051523438528469730104438380670493879113,148,1048574⟩),u 50 0x30e48c04e222b2d987fe4c7d0a32da9bcdef4e0d541db37d5cad9⟩
private def x108 : Box := ⟨(64,⟨[47,283,6143,18541,131071,524221,524287,783421,2029567],[],22300767214594437407817156156144621673242329,145,2029568⟩),u 60 0x38b3430ccfe544b8e7fbc14bfed3c4c207df9f1f299f63fcade3896e5⟩
private def x109 : Box := ⟨(64,⟨[47,283,991,6143,18541,131071,524221,783421,1048573],[],21778082944158019187450359426227971992043,135,1048574⟩),u 54 0x78099899e98c99940971e70cc71b5e71831a3f1b340cce847efed8fd5de9⟩
private def x110 : Box := ⟨(65,⟨[283,991,6143,18541,131071,391711,524221,524287,770047],[],89203110832597268645873379598449785175876547,147,770048⟩),u 78 0x298aa6892b6e1a90363668b8d181abbb6e48b162e364b38362e4038148fc513534dcfdcbbb7bfe8b8f5afe73⟩
private def x111 : Box := ⟨(65,⟨[47,991,6143,18541,131071,391711,524221,524287,579583],[],11150384095583213790517599838885476163720247,144,579584⟩),u 67 0x9ffa1f3e640db921166903dd0bf3c7a210e0c1e7fec3ff777e3ff78c47137bf93e⟩
private def x112 : Box := ⟨(65,⟨[283,6143,18541,131071,391711,524221,524287,745231],[],87112409155393429633534044630683382280141,137,745232⟩),u 46 0x30d1f4844b5d3949fb5cf3ad0c7cc6ee56fe2fbcf170f6e73⟩
private def x113 : Box := ⟨(65,⟨[6143,18541,131071,391711,524221,579583,745231],[],340282910185729472889805109704974098743,129,745232⟩),u 62 0x2408cb961937f39dcd7e2232e9a3e228d66e7f9321fbcbb8cbfbfd9a⟩
private def x114 : Box := ⟨(65,⟨[47,991,6143,18541,131071,524221,579583,783421],[],42535366555574986346226107908380666491,126,783422⟩),u 58 0x6128514665ef188dbe783522d95c334b5f2b7888ff7c7fd8392574efe3⟩
private def x115 : Box := ⟨(66,⟨[47,283,991,6143,18541,131071,391711,524221,524287],[],5444532878034810376971858654247260106547,133,524288⟩),u 60 0x5304e0501f0280b8140aa01e052028b737f811d6c23b04f3c0dc2c6bc01c0af8117f778f6983e375ef4c9⟩
private def x116 : Box := ⟨(64,⟨[6143,18541,131071,262111,524287,579583,745231,783421],[],178406018731419417610907618206973859993576841,148,783422⟩),u 85 0x146a45fb8d165aedc9fc0c63d14086fcb79d7d62c4b1f922353dae7f920c7ef2f10db80163b1b1196cc3e0b999⟩
private def x117 : Box := ⟨(61,⟨[47,18541,131071,262111,579583,1048573,2029567,6267367,25161727],[],1496577701277729134517948136502726137265922376454143,171,25161728⟩),u 51 0x821dc4636fb2822d91f1cf9bb4343b6d990922fadd10a6ddfee⟩
private def x118 : Box := ⟨(64,⟨[47,991,6143,18541,131071,262111,579583,783421,1048573],[],22300760998320699977011858959155186154842213,145,1048574⟩),u 86 0x8321d1770d4fb01ac0663100702af0060506c3bb19af5e19e30fdf5ff83f31dbec021fa6697898981b53ffe781fc74b0⟩
private def x119 : Box := ⟨(65,⟨[47,991,6143,18541,131071,262111,524287,579583,783421],[],11150391133022273917836542136902814666755447,144,783422⟩),u 83 0x2280381424686eeec475a05c9fe443b7ff0d16c2e6568fc05f891f1111fbd18efdde36cf7b7e7bbb9bfb99⟩
private def x120 : Box := ⟨(65,⟨[6143,18541,131071,262111,391711,524287,579583,745231],[],89203123229148863116748509467415269276600931,147,745232⟩),u 75 0x18601c0a40ca6705e2568de0660e7525f3f4f49f8c085656c434b694f2ffdfcef111be8c07b5f7e3d⟩
private def x121 : Box := ⟨(66,⟨[283,991,6143,18541,131071,262111,391711,524287,770047],[],44601640497887155764531595262168573258671777,146,770048⟩),u 86 0x6011327f6bf0ca4a2163f7a17be28dc218295b2f16b947f076dbe295b2eac5bc1c12dcbf9e9fbc7f7dde⟩
private def x122 : Box := ⟨(66,⟨[47,991,6143,18541,131071,262111,391711,524287,579583],[],5575202682985633444380058432169087165048477,143,579584⟩),u 76 0x80078148103af62d87f1d1ab460f7de88bdcd5fff0896b431ce7f6313ffe8bb23f2eeee78c03814236364cc9⟩
private def x123 : Box := ⟨(67,⟨[47,283,991,6143,18541,131071,391711,524221],[],10384642148355405297045051001163981,114,524222⟩),u 59 0x9817029001e0520cfef7e511bff80217efabbbff8318797778c01c0afd87b67efeffd⟩
private def x124 : Box := ⟨(63,⟨[12241,18541,131071,524221,579583,745231,1048573,1572607],[],2854497247959641473835656310931374048120659541,152,1572608⟩),u 53 0x8c875aff1358900457b7ed87a5b49bb96c40e51c73c76e5fffffd⟩
private def x125 : Box := ⟨(65,⟨[6143,12241,18541,131071,524221,524287,579583,745231],[],5575198799544792091466909370037366774793671,143,745232⟩),u 81 0xcd089f8865e4d9be1e3291c8ee5c212b452b65c4adf763700702bc78e22306dcde8c9f187c7821dbd⟩
private def x126 : Box := ⟨(68,⟨[47,283,991,6143,12241,18541,131071,524221],[],324520895604204416626360937796611,109,524222⟩),u 75 0x742001c0a409d1ab681f9f317cfcd33ccfed63ac8845f9db8478c4fffb3dafff2fca008d8d92b2b664cb0⟩
private def x127 : Box := ⟨(66,⟨[991,6143,8191,18541,131071,391711,524287,579583,770047],[],2854510957196507447531174443760161522013277037,152,770048⟩),u 85 0x1e226622435df0704b6c4adbbe22b4aada0d565b534295993e3d5e2f5eeef5fffc1f2b6c656dde052b79ff36⟩
private def x128 : Box := ⟨(70,⟨[47,283,991,6143,8191,12241,18541,131071],[],5070668011953047238829658562881,103,131072⟩),u 96 0x106804e051303e055888b0e3fe816dee93ff439ed301702bf709233cdef1ef17a01e0571dd87b45ff897111befd881eb7137ff7f3480702be⟩
private def x129 : Box := ⟨(67,⟨[47,991,6143,8191,24481,71881,131071,149503,524287],[],10889074042291223585764295663110278261287,134,524288⟩),u 91 0x2300e3f024e117875c0f7fffcc28e32bb024f94bfc56f5ff839f3840f77fbfa3f97f1966ff7ffddbc631a⟩
private def x130 : Box := ⟨(67,⟨[47,73,127,283,991,8191,97927,524287,1572511],[],20769201973360926241426985245632373,115,1572512⟩),u 52 0x425037f9ee568a110f911df35fc29be3796d63189bdddd93b0⟩
private def x131 : Box := ⟨(67,⟨[73,127,283,991,8191,49141,97927,524287,770047],[],10633824363367801770774936220917409463,124,770048⟩),u 31 0x10fb483719f1a43a3596d2cdf7fe5⟩
private def x132 : Box := ⟨(68,⟨[47,73,127,283,991,8191,49141,97927,524287],[],649037974407129283311826424079463,110,524288⟩),u 76 0xf800f0299fd212df0da06e933ed03352c99bf22804b3978a1e1db65e5c3ff9dff3d7403814331ecf2de⟩
private def x133 : Box := ⟨(68,⟨[73,127,283,991,8191,49141,97927,770047],[],20282449046739289302948454226249,105,770048⟩),u 51 0x5a1ea10c7ec61d37d9f8e7813cba930d5e61ffcdcf66b4899239⟩
private def x134 : Box := ⟨(63,⟨[47,127,283,991,12241,49141,262111,16777183,38273023,536866807],[],23384026209190211584600086266417549139157195301617,165,536866808⟩),u 48 0x2952106abfe1be4a09dac0ce90251d46a3d53df9dc88acac7af581a3⟩
private def x135 : Box := ⟨(65,⟨[47,127,283,991,12241,49141,131071,262111,16777183,38273023],[],5708990869433226522058231674258853152041625001,153,38273024⟩),u 85 0x823a80381548a94d3fa8f4501d3139b31dc924c4364de99ef3f7d2d265813f2a2def6ee34b8eb5a5f04ef2fdbb86⟩
private def x136 : Box := ⟨(65,⟨[73,127,283,12241,262111,745231,1572511,67108351],[],170141186465901148677894860688209993741,128,67108352⟩),u 47 0x108259e4689fd2c1de366fa5cfe3fb16e3fb8032f66e6c6⟩
private def x137 : Box := ⟨(66,⟨[73,127,283,12241,131071,262111,745231,1572511],[],332307009768011278631482947409397261,119,1572512⟩),u 62 0x21dc912037df87f6987f9239f892810fa28fb0bfbf47f2337dfc92bb00702be⟩
private def x138 : Box := ⟨(66,⟨[73,127,283,12241,49141,131071,262111,770047,2029567],[],21778076252750322587752832625837618880289,135,2029568⟩),u 78 0xd024eef0b1b199e9d96d6f8d35e38e0d553ccf4c4a2229592295d37f2dddce043c467f266bbc17b0da⟩
private def x139 : Box := ⟨(66,⟨[73,127,12241,49141,131071,262111,770047,2243623],[],85070614361325104757808997112529109627,127,2243624⟩),u 54 0x248024f93cdb931f3a42d0e3296f46efbbd230168f7b9b5e4f36⟩
private def x140 : Box := ⟨(67,⟨[47,73,127,991,12241,49141,131071,262111,579583],[],1329228374587026034735226741231223997,121,579584⟩),u 81 0x40898b0fdf66c4bdd9096621925cfb308564dcdbc7745c5138dadfeba03b42c021331bec9b9ae68ce⟩
private def x141 : Box := ⟨(67,⟨[47,73,127,283,991,49141,131071,262111,1566847],[],83076863728878835622968785315348799,117,1566848⟩),u 67 0x30c9d2686f328d7ae76e3d04a100796bcf6eca0263184eb3a73003fbbe63f452990280e1a⟩
private def x142 : Box := ⟨(67,⟨[73,127,283,991,12241,49141,131071,262111,770047],[],10633831534743898419940340541704255297,124,770048⟩),u 67 0x23aa34084d8a56cd773ec5818b9afdff2f16bc03c0a00e050cf7ff467663f4b2b9be257799⟩
private def x143 : Box := ⟨(67,⟨[47,73,127,283,991,12241,49141,131071,262111,524287],[],340282401971885989728000085857953408239,129,524288⟩),u 57 0x87946195b73308a26802dcbd7379b70300702ac442becd24fffac71d28ce9⟩
private def x144 : Box := ⟨(64,⟨[47,73,127,283,991,8191,49141,783421,16777183,67108351],[],11150372758920341656585846869946154384111491,144,67108352⟩),u 79 0x1f047ffed7ff249a07a34c064ff783ffc93b0daedcf1f9872b66683533b27e7378f9dddf97886676⟩
private def x145 : Box := ⟨(65,⟨[47,73,127,283,991,8191,49141,131071,783421,16777183],[],21778072119287331337799725329128000795011,135,16777184⟩),u 51 0xf823a8114368edd0fb524e401d9304d1fa6667b4cf6b69f803815259199⟩
private def x146 : Box := ⟨(64,⟨[47,127,991,49141,391711,524287,1048447,4194271,10577407],[],713623902389379431117572611881382370471485349,150,10577408⟩),u 66 0x197fc05c57657d981bcc65959caec5431bfffd7e468998c3caec4aea6f5f4f5fcb5⟩
private def x147 : Box := ⟨(65,⟨[47,73,127,283,991,131071,391711,524287,1048447,6290047],[],5575187707389436352156426166895455067819171,143,6290048⟩),u 58 0x42fcf2236cd00c918dae08b6e9fa04d4de38da363bcb3ff37d5f4477d⟩
private def x148 : Box := ⟨(61,⟨[47,127,991,8191,49141,391711,1048573,21154813,1073733343],[],5708990774442627446140437410079978408333565261,153,1073733344⟩),u 35 0x1343d2d38e2b675f0d2d38e2b6663c3995dd7e⟩
private def x149 : Box := ⟨(64,⟨[47,73,127,283,991,8191,391711,1048573,4194271,6290047],[],2787593189394969693295139637595501826915977,142,6290048⟩),u 92 0x6550cc886597e2546513968774fcc20087bcfa2bd3c9f1c9fc9c6dd0dba6379a2cb189081991998eeec81f5cd9c78f3af7a⟩
private def x150 : Box := ⟨(65,⟨[47,73,991,8191,49141,131071,391711,1048573,4600447],[],87112302851556899209144796252459827064377,137,4600448⟩),u 78 0x223b2aa0d5656cc0aabce56cd50555d4a69a7b757f0a0993daeec8ae6bdabfb0ce5f85531b452b6533be9⟩
private def x151 : Box := ⟨(65,⟨[47,73,127,283,991,8191,49141,391711,1048573,4194271],[],21778075254454888126943480220589854936931,135,4194272⟩),u 76 0x2003c0adc450ab833232d5e62d397d8c03814325e92f0ad1e7c91de35a3cffee6c666c5e132f723739abf4d⟩
private def x152 : Box := ⟨(64,⟨[47,127,8191,131071,391711,524287,1572511,2029567,10577407],[],11417983164076006549668421327134326503364843119,154,10577408⟩),u 44 0x6066838ef6506ac6277bee8fb1f1cdee38bfcd7725cad⟩
private def x153 : Box := ⟨(66,⟨[47,73,127,283,991,8191,131071,391711,524287,1572511],[],10889043683402821519596129873399015668419,134,1572512⟩),u 83 0x10626833441aa76189974e98a7ec2c254aea9df7f95000dfa8efcdd138bbbcc038151c91810ba87b6dfd17be7e34dbd⟩
private def x154 : Box := ⟨(66,⟨[73,127,283,991,8191,49141,131071,391711,524287,770047],[],5575186671248274282277149611446764986928689,143,770048⟩),u 48 0x19c2a8a60edf6d1a9e634003cae61a97b9c828fb8a2f853d99a399⟩
private def x155 : Box := ⟨(66,⟨[47,73,127,283,991,49141,131071,391711,524287,1048447],[],43556160888594996473209013902028006704513,136,1048448⟩),u 50 0xc34082eeb3c2579fb129a7efe700f02bdffe6e3c9cb696d2fb6bfc01c0a⟩
private def x156 : Box := ⟨(66,⟨[47,73,127,283,991,8191,49141,131071,524287,783421],[],680564794292629286162105080074082290979,130,783422⟩),u 47 0x4050c34180d7de2044b39c6c6f46c9cffbaff91ea2d8f5201c0a9⟩
private def x157 : Box := ⟨(66,⟨[47,73,127,283,991,8191,49141,131071,391711,1048573],[],680565013962296819086465537394444201731,130,1048574⟩),u 46 0x400781401c0a14fafd02746d16a494bab9066fe397be079b1c49d5⟩
private def x158 : Box := ⟨(65,⟨[73,127,991,8191,49141,131071,391711,770047,4636663],[],174224577605348590353012659534159413339067,138,4636664⟩),u 74 0x148ac1e7e1fb65378361e312f6748ae284ddd19fe5e7f007273af25c00b29b4bcdb13700464c9af35⟩
private def x159 : Box := ⟨(63,⟨[47,73,127,991,8191,49141,579583,783421,1073733343],[],21778071518734528461350403296545318117561,135,1073733344⟩),u 88 0x1014c74bc84c4c5ffddcc9c326cdc3dca446ee8ee658779f3df0fa16efb79eca17793837f34c2cf98ff6376cec5f3⟩
private def x160 : Box := ⟨(65,⟨[47,73,127,991,8191,49141,579583,783421,4194271],[],85070594484606770215681583229929023417,127,4194272⟩),u 68 0x783329023f02eb87f7a85e97cd6c3ff8115e52e1793b184ab98f00702913770ffffbeb4d7a4d⟩
private def x161 : Box := ⟨(66,⟨[47,73,127,991,8191,49141,131071,579583,783421],[],2658456711474269063429521076613797017,122,783422⟩),u 77 0x4001c0a47fcc423ef926bb0211565ace36f4d45ab3d955860eea3f012c251ec66bb90334433bcfb9a4d⟩
private def x162 : Box := ⟨(66,⟨[73,127,991,8191,49141,131071,391711,579583,770047],[],21778076897596558568645195100611520669347,135,770048⟩),u 74 0xd04d861ce195bbe517fbcfec3fe7d9dd1fb401c0ab4131f2ddfe6c02d7f3f604d680aca8d7ad63e⟩
private def x163 : Box := ⟨(66,⟨[47,73,127,991,8191,131071,391711,579583,1572511],[],42535334628596204060246718917116598137,126,1572512⟩),u 57 0x15e1e2144d2d5e68515be5e8590adb2cbffe99395b2b4565b9700a65⟩
private def x164 : Box := ⟨(65,⟨[73,127,283,8191,49141,745231,783421,4194271],[],664614274298504189687143631476523651,120,4194272⟩),u 60 0x206432284accd37e77f0503f9147b7ffc4916065734de9e7c9b1193ec9⟩
private def x165 : Box := ⟨(61,⟨[73,127,283,391711,1048447,1572511,33554167,47694781],[],696898294369032395616535686512710018778849,140,47694782⟩),u 57 0x15ca4da401a09657529f325c91881c9c4d216ef9f727d85fde36fb9a⟩
private def x166 : Box := ⟨(65,⟨[73,127,283,131071,391711,745231,1048447,1572511],[],42535310371587321930963618321062513987,126,1572512⟩),u 71 0x698be11c465b4d79b7a840b4c6ccff300702bf6724792ff2bfd9e4a379cbfbaf5e597606⟩
private def x167 : Box := ⟨(66,⟨[73,127,283,49141,131071,391711,745231,1048447],[],1329229294402501850231561603012845697,121,1048448⟩),u 62 0x40038148408659a51338110a5df7f9b8a52ec12bbcd24232cdc52ddd7fe6b9⟩
private def x168 : Box := ⟨(64,⟨[73,127,283,8191,49141,131071,770047,2029567,6267367],[],348449159505243548915294759097446957417783,139,6267368⟩),u 67 0x100c80f77f7369ff7e6c48d082115037ff35d83572ff7a114b3895fbbdde8e47c7a⟩
private def x169 : Box := ⟨(65,⟨[73,127,283,991,8191,131071,770047,783421,1572511],[],680564775783898062789641184663634468007,130,1572512⟩),u 70 0x20427da46b2e162538897bf5c7c96fc698036a6fcfe94ffc797e1bb0cdc7be3b5e9d9⟩
private def x170 : Box := ⟨(64,⟨[73,127,283,49141,391711,770047,1048447,2029567,4194271],[],89203006580771573766229287895897995324976463,147,4194272⟩),u 76 0xb8fdfcf7fcc37e4b3420f47b3b3b09b4ecdae368b0774fc4d2ff922c383847ff8e4fb1b92f3⟩
private def x171 : Box := ⟨(65,⟨[73,127,283,49141,131071,391711,770047,1048447,2029567],[],2787594620268530799539047189321635665706863,142,2029568⟩),u 69 0x9c1a9c30ff89b11f7ee763d9883bbef8dbaf698a6f288193f6c9acdb12ffff98038152309⟩
private def x172 : Box := ⟨(65,⟨[73,127,283,991,131071,391711,770047,1048447,1572511],[],43556159704035815966531165134976554486829,136,1572512⟩),u 64 0x78eb402b2f0d9cc44656b011b3006f30540657cb2e983b7fa36e7d83c95d35⟩
private def x173 : Box := ⟨(66,⟨[73,127,283,991,8191,49141,131071,770047,783421],[],21267662767889404082735038073218986317,125,783422⟩),u 87 0x2328078140c038144c5a7c3e5e5ed7ac0cc6e7cdc77b7b983c49337892894dcd8cf1dc229128d6c12f932f28cb9e61b5e6e4f9⟩
private def x174 : Box := ⟨(62,⟨[47,73,991,1048447,1572511,4600447,6267367,67108351],[],2787593190599346538437156258603458871070351,142,67108352⟩),u 55 0x104398877a294e987f96e48f95be6b40b4e65c8a5f4cdc653db2e⟩
private def x175 : Box := ⟨(64,⟨[47,73,127,283,991,783421,1048447,1572511,4194271],[],170141212050625341346925857914336699319,128,4194272⟩),u 79 0x8353428565b978f232a66e5c3f7712ff2e12b97f673314b69afebe03b1be9c255e97c9c189f4df9bbf9c5e⟩
private def x176 : Box := ⟨(64,⟨[47,73,127,283,49141,783421,1048447,2029567,4194271],[],10889039130654679064765488882719553772893,134,4194272⟩),u 64 0x1552897f2dde1f31ffe0c877bb33139c6cb77df47c3cb98ddb6fad69c99b98ed⟩
private def x177 : Box := ⟨(64,⟨[47,73,127,283,991,49141,783421,2096893,4194271],[],10633827444255737750756445930486351991,124,4194272⟩),u 67 0x30f20ceab9452e3d665414aed27cb87afd625f5902959932e8c59ba699beef286fafe⟩
private def x178 : Box := ⟨(65,⟨[47,73,127,283,991,49141,131071,783421,2096893],[],332307186861803589403116328094864791,119,2096894⟩),u 60 0x87803815282f2cc5a11d2294e9bfc5d6ce796be0f7fb1a21668b37c77e6bbbf3a⟩
private def x179 : Box := ⟨(65,⟨[47,73,127,283,49141,131071,783421,1048447,2029567],[],340282553963260704827579666012743247293,129,2029568⟩),u 46 0x21e3cfe300e054a7e295eb5cd36892fe5bbdc0d7bf279476⟩
private def x180 : Box := ⟨(67,⟨[47,73,127,283,991,8191,49141,131071,783421],[],1298076805819387637233242632516317,111,783422⟩),u 91 0x41994801f02a51abca34c529d35f9fa10b3672fe9fdc4f8f6ee6902e050dc86a5b4c03c0a00e050840c588cae96ee6fbb0c1a10ff8df7bda⟩
private def x181 : Box := ⟨(67,⟨[47,73,127,283,991,8191,49141,131071,391711,524287],[],340282831500764097862891527060033938689,129,524288⟩),u 60 0x8855931ffd98457c7cd339ab2dbf9af137ec01381407c0a02e0500f02803814295cbfcad96a443351e⟩
private def x182 : Box := ⟨(67,⟨[47,73,127,991,8191,49141,131071,391711,579583],[],1329230052434511468425075572956899347,121,579584⟩),u 52 0x632ba2c565b0452fad7eb002e0500f028a738f9ae69c3ae7fa01c0ab196f325d⟩
private def x183 : Box := ⟨(64,⟨[73,127,991,8191,131071,524287,579583,770047,1566847,6290047],[],5846007116223157989991191441964035055875156457751,163,6290048⟩),u 67 0x1206682047d51f57fcc62b9be717dfe8c9da7406e8ef65fa357ed34d2124c967a3⟩
private def x184 : Box := ⟨(63,⟨[73,127,991,8191,12241,131071,524287,770047,4636663,50320351],[],2923003341035074230873124361270251334890995117089,162,50320352⟩),u 65 0xf04089bf3a29e413f52b746cc4e5c32691de02e560372f3c601d9d51f12f1ee0edb1f3⟩
private def x185 : Box := ⟨(64,⟨[73,127,991,8191,12241,131071,524287,770047,1572511,4636663],[],91343856222592835528204635585022930322580095329,157,4636664⟩),u 82 0x11948b1d3e3f2f7fa81f386e503cffc0b98038144fdf9ea03762d8517b537f3814d73fdf193bcfafb5e⟩
private def x186 : Box := ⟨(62,⟨[73,127,8191,12241,524287,770047,2029567,4636663,6290047,67108351],[],383123889778286041329388562076618473430620791252674401,179,67108352⟩),u 61 0x9a0802553a21928b58fd2cda6459dfeee2cc2232c3f8c6e59c380875cd72e⟩
private def x187 : Box := ⟨(65,⟨[73,127,8191,12241,49141,131071,524287,579583,770047,2029567],[],730751112034050466789313807720171140999209547283,160,2029568⟩),u 85 0x45583d318018969b434177bb015def6f130631a35bb0fcf69a091d70e75bc5b9bde9a256cd373600e055fc00fefe4ede3⟩
private def x188 : Box := ⟨(65,⟨[73,127,991,8191,12241,131071,524287,579583,770047,1572511],[],11417984490367107420561603745252640751581889689,154,1572512⟩),u 59 0x1845407fea7fb1317c3e3e7be066b7c4ffc92cba109199df13dd7d7f7201c0a⟩
private def x189 : Box := ⟨(62,⟨[47,73,127,991,49141,579583,1048447,1048573,33554167,100278271],[],11692013182078836000772263264391196785422647565919,164,100278272⟩),u 50 0x3c05bcb3660f9d8ed2e1f9b3401cd69971d7f11456b0d28129357cf9⟩
private def x190 : Box := ⟨(64,⟨[47,73,127,991,12241,49141,579583,1048447,1048573,4194271],[],178405969957373313670377516087445526517732937,148,4194272⟩),u 56 0x8989013beff7fa0fc63bc7fc72fee9ac529e6b2ffff300e057fee6b9a⟩
private def x191 : Box := ⟨(62,⟨[47,73,127,12241,131071,579583,1048447,2029567,16777183,50320351],[],187072215356821139073828002162768831612906655803689,168,50320352⟩),u 85 0x59a0120b91d16c70b3780f777487924652ffa906db44d7ceaeeef660c7dcbbed8f3fbb8b123173beae6⟩
private def x192 : Box := ⟨(60,⟨[47,127,991,12241,579583,2096893,16777183,38273023,50320351,67108351],[],49039857586229797514820872696269373612183222328145937533,186,67108352⟩),u 92 0x219a007b7c8c0f8f090de4b5afc9cff3c72477f76118e07dff9cfd33401dda56cce189b4d04113eccb6f2297ba6e605fe7a⟩
private def x193 : Box := ⟨(58,⟨[47,127,991,1048447,4636663,16777183,33554167,38273023,50320351,100278271],[],803469025029332562603070743674133707858489732225161221548929,200,100278272⟩),u 74 0x820e3e5af8be4a249f9f5621fed3fca3ff186c7fe5c4b9fa1031c2f46de3e6afeb5cd7a⟩
private def x194 : Box := ⟨(64,⟨[47,73,127,12241,131071,524287,579583,1048447,1572511,2029567],[],182687724828946917440413237217641267793749540681,158,2029568⟩),u 87 0x402404c9eb65cd22db8b6ee3c5ffe8b4c7e9efd19c7d773d9dcd8a5c85fd4b57e46e42b77b03e803815c0f637a6⟩
private def x195 : Box := ⟨(64,⟨[47,73,991,131071,524287,579583,1048447,1572511,3109213],[],178406011801940836987960499482917990334645867,148,3109214⟩),u 49 0x4857c5e5fee10104602fd3ebc7de331673fd195ac3e31249⟩
private def x196 : Box := ⟨(62,⟨[47,73,127,12241,49141,524287,579583,2029567,2096893,33554167],[],2923003278090091981608048089925099910184941270993,162,33554168⟩),u 73 0x10c9a1e196edf91a06d8ff9ae73231175373d43f7ee6f8c96d1eaf8cbdef97233e3c036edf3⟩
private def x197 : Box := ⟨(60,⟨[47,73,127,12241,524287,579583,2096893,12580093,64946143,67108351],[],47890485682001287399408342266013642240099847897264593,176,67108352⟩),u 81 0x4d214cfef45eca871e2a2e379cc4769f3bfa2133d307d4d73cb0bb9b94c9b3b6a7aef51956ebf7d1e99f73⟩
private def x198 : Box := ⟨(63,⟨[47,73,127,12241,131071,524287,579583,2029567,2096893,6290047],[],1461501798701938108040339301519127644578351779003,161,6290048⟩),u 68 0x113780f3d59d58912f2efb699807028423e5d363734802b1d2d886f4f347c3ee6b880d29773⟩
private def x199 : Box := ⟨(64,⟨[47,73,127,12241,49141,131071,524287,579583,2029567,2096893],[],11417984617604914648047989723439499193285008009,154,2096894⟩),u 78 0x4d003c0a1c03f25dfb6b033bf6c653a547f730893d6271c4306a9f3eef5f3f6849c9ffcbf5e6efccc003815a⟩
private def x200 : Box := ⟨(65,⟨[47,73,127,12241,49141,131071,524287,579583,1048447,2029567],[],5708995031398368895314148447999479520749073411,153,2029568⟩),u 84 0x4001c0a07fca3def1b0e047a30f568d47f535fcdaf7784ad2dfb41e03e79d8768cf3757e8808dbde7cff9ff9f5e3⟩
private def x201 : Box := ⟨(65,⟨[47,73,127,991,12241,131071,524287,579583,1048447,1572511],[],89203034590869084481295526623502696084241513,147,1572512⟩),u 83 0xa637c81f02ae0d428c5d18cc62101702a0ef71c77fcec6700f02b88dcb2baf00a108454b5332bbfc8039a47fe95b362e600e0569⟩
private def x202 : Box := ⟨(65,⟨[47,73,127,991,12241,49141,131071,524287,579583,2096893],[],5575190548548764547420980837749403542994857,143,2096894⟩),u 72 0x469fbd7bd0da3ca4d4586a1fbc88dd91bf663010242e94095d8687fafc87915bd378f1cc71f9⟩
private def x203 : Box := ⟨(65,⟨[47,73,127,991,12241,49141,131071,579583,1048447,1048573],[],5575187890406432392205952216987784672522537,143,1048574⟩),u 66 0x40070285c50073025c66f1937dcbbfd740705d0859b34102b6fd9971d3a6c0079c6a648ce⟩
private def x204 : Box := ⟨(63,⟨[47,73,991,8191,579583,1048573,1572511,3109213,4194271],[],89202984643377851563166539637953546184764129,147,4194272⟩),u 63 0x419d4f09582facc71775e7a007bcde60766653697cb129ab3170d27cff1095b2b65⟩
private def x205 : Box := ⟨(60,⟨[47,73,127,8191,12241,1048573,2029567,4636663,12580093,33554167],[],46768053518851468288437285776201270728875565084417,166,33554168⟩),u 53 0xa1079994ccded9b849f3ef16c0480da80fbfd1bb67ece73f7f23a9⟩
private def x206 : Box := ⟨(65,⟨[47,73,127,991,8191,12241,131071,579583,1048573,1572511],[],1393797415642073473973099245348091215820731,141,1572512⟩),u 84 0x2637e86c40f35ceeff99007028432d3668283b6cb6984ce574b72d8852b65b9753fff049f27f146bd7b4e5b49⟩
private def x207 : Box := ⟨(65,⟨[47,73,127,8191,12241,49141,131071,579583,1048573,2029567],[],89203047375823133306386563642270787680024457,147,2029568⟩),u 84 0x86719e1e95b34428df61334103db79c0c18946ed001c0a166861ed3cbc3fb0df332633493a8e6b9bfe333f4f9⟩
private def x208 : Box := ⟨(66,⟨[47,73,127,991,8191,49141,131071,524287,579583,1566847],[],2787597483341196829086956019104685489450253,142,1566848⟩),u 71 0x8101fe1c0dce217b2dcde7103d6dcb62372b465bdc4bf9e052fa1bc56697e5fbfb0⟩
private def x209 : Box := ⟨(66,⟨[73,127,8191,12241,49141,131071,524287,579583,745231],[],348449440234353398844679273108680578715677,139,745232⟩),u 70 0x20019ebfdf3d3115158cb1665c81b6c5f5b5c43251d7ddebf8c1c447f3b918f93801ddbe⟩
private def x210 : Box := ⟨(66,⟨[47,73,127,991,12241,49141,131071,524287,579583,1048447],[],2787596603667572233514006244665726337224803,142,1048448⟩),u 57 0x47501f02a1553c52dc3e9db2d3dc3438d0ff25ff1b812d7e2bdf405c0ac3faff9b87901e0500702bf3⟩
private def x211 : Box := ⟨(62,⟨[73,127,283,131071,745231,1048447,1048573,50320351,100278271],[],365375410455418243279856851606501192884163211351,159,100278272⟩),u 54 0x2046e3ef39a98fbfe30f8feff3fa073cf408d3ccf3bffec1d3bdf3⟩
private def x212 : Box := ⟨(62,⟨[73,127,283,745231,1048447,1048573,1572511,67108351,100278271],[],5846006596349530073813218639137170746201303219991,163,100278272⟩),u 72 0x53c0e94088eef7c89b27f55397fcdf4fc3b66d4b8174bcb8452d775e6116bee5b1c4be5⟩
private def x213 : Box := ⟨(63,⟨[127,283,12241,131071,745231,1048447,1048573,1572511,38273023],[],730750823626936039809357012707101890656803980431,160,38273024⟩),u 76 0x10871e1cb3c36e06d1c7c34ef7df7400b03b21e5031afd8f9396cce5b4b1b59cb6f636ddc926fa⟩
private def x214 : Box := ⟨(63,⟨[73,127,283,12241,131071,745231,1048447,1048573,50320351],[],44601490978885891600471728521477809505660921,146,50320352⟩),u 44 0x2180702bf260c5b5ce90f0f7b18b3f61e34eccfd38c2369275b6⟩
private def x215 : Box := ⟨(64,⟨[73,127,283,12241,49141,131071,745231,1048573,2096893],[],87112302652711665808711038430165197388409,137,2096894⟩),u 67 0x58680db296ca5c3c9c9e8d93d1b27b3f428056459cacd6fceee46f13ef5a1c603e⟩
private def x216 : Box := ⟨(64,⟨[73,127,283,12241,131071,745231,1048447,1048573,1572511],[],1393796620788651340817344423711146047124281,141,1572512⟩),u 59 0x43402ba95ace56cd824817028078158601c0ae220c51efc9a7d19f78cdfbb18f3e342667e⟩
private def x217 : Box := ⟨(64,⟨[73,127,283,12241,49141,745231,1048447,1048573,4194271],[],1393797174829846116737511345030563215756211,141,4194272⟩),u 41 0xf158a7ffcf2653ff06dfff83b73b11c5ff73⟩
private def x218 : Box := ⟨(62,⟨[73,127,283,745231,1048447,1566847,1572511,4194271,16777183],[],91343856931872558741195886550891900691949356317,157,16777184⟩),u 79 0x202c8979bbf32fd91c34397a3be3c91cf15c7b7ea379ee1f746dc3ebbe6a7e12a5727fa50d2da6⟩
private def x219 : Box := ⟨(64,⟨[73,127,283,131071,524287,745231,1048447,1566847,1572511],[],89203011869772106745150436223959581268187613,147,1572512⟩),u 71 0x108600e05091fefa9bf401a0d524930f97de3f8c5b944ff73a1127809d7fe4ffdc256fbbfe63⟩
private def x220 : Box := ⟨(62,⟨[73,12241,524287,745231,1572511,2096893,4194271,4600447],[],5708991078582403124249745304676759948317848347,153,4600448⟩),u 60 0x40e20ef2f273373723a653944ea9f3e60ecba5b49b1b93cefde24a070727ff1d⟩
private def x221 : Box := ⟨(65,⟨[73,127,283,49141,131071,524287,745231,1048447,1566847],[],2787595893632840150284123663670141438183903,142,1566848⟩),u 69 0x8007029081d62746a7f070c5dad7d6f4535ca3fcdcec74c04bf39e0c75fdead9ee737604bdcce26⟩
private def x222 : Box := ⟨(65,⟨[73,127,283,12241,49141,131071,745231,1048447,1048573],[],43556172098112582703144920655937814045011,136,1048574⟩),u 65 0x3329032391b3971f223d87935dc8793293566fa02e0500f028436c6cc20efb3efcff1300702a6⟩
private def x223 : Box := ⟨(66,⟨[73,127,283,8191,12241,49141,131071,745231,1048573],[],340282919075203767974404090137876912083,129,1048574⟩),u 89 0x1133161235f537e08accc43876e1f585f1d248c424edd785ef8ef8ffa6253ae38f442f7ddbfbbfc7cbe5b9b9⟩
private def x224 : Box := ⟨(63,⟨[127,283,991,12241,131071,770047,1048447,1048573,1572511,38273023],[],748288875752777535686588797443999375211509632994977,170,38273024⟩),u 57 0x316387c7574c5c11421ffdffd8e4727dfc7d720132f73e0675b0297fb739⟩
private def x225 : Box := ⟨(62,⟨[73,127,283,12241,131071,770047,1048447,1048573,6290047,64946143],[],374144435990313132943732265743151331029304292088567,169,64946144⟩),u 41 0x30cc562107b8a57d97dad730b4e578b2296d330fff39⟩
private def x226 : Box := ⟨(63,⟨[73,12241,49141,131071,770047,1048447,1048573,2029567,4600447],[],11692013122040401054328216383501485783756283767623,164,4600448⟩),u 69 0x780cf2f9280a56441e34fbc7b18a5afe3106202f99f60ea76cff580fe0aabeebdd2b37379⟩
private def x227 : Box := ⟨(62,⟨[73,991,49141,131071,770047,1048573,2096893,4600447,100278271],[],93536105523286900932855638815365842082412355938331,167,100278272⟩),u 36 0x44007a6cef0c7c4565f3c990c614ebda63026⟩
private def x228 : Box := ⟨(63,⟨[73,127,12241,131071,770047,1048447,1048573,2243623,6290047],[],45671931071658214959463155133774158562799380589,156,6290048⟩),u 68 0xe4d12f82ebe3bc724c481b38c81cd23d3ab273d9fe9fecc7dc3078fddeb5cf72e2bb6⟩
private def x229 : Box := ⟨(64,⟨[73,127,283,991,12241,49141,131071,770047,1048573,2096893],[],89203001773846426383110075169904524872921303,147,2096894⟩),u 68 0x1e1a08f3ff853e7b7e7b89852ba600e05499e26f3d04487791df52e3f7ba6b97ec4e⟩
private def x230 : Box := ⟨(64,⟨[73,127,283,991,12241,131071,770047,1048447,1048573,1572511],[],1427247801407084047296733843402230192019067927,151,1572512⟩),u 65 0x408018d6cd9ca596694f2db03881f1dabe3afaf8ebe14ad94038157ef8bcb89b8b5e⟩
private def x231 : Box := ⟨(64,⟨[73,127,283,12241,49141,131071,770047,1048447,1048573,2029567],[],91343872371370446022660499086159866759465894269,157,2029568⟩),u 59 0x603c0a268d03d714a5b36b9f422419db06afcea72999ac79bb9aef135e058de5680702b5a⟩
private def x232 : Box := ⟨(64,⟨[73,127,283,49141,131071,524287,770047,1048447,1566847,2029567],[],5846009675905113705188614240173374308116439871537,163,2029568⟩),u 75 0x9a02996c058cdaf120c4701afc991e3c186891da340ae566fe6fcda9e3c6f4f399768dfb00379⟩
private def x233 : Box := ⟨(59,⟨[73,127,283,524287,770047,2096893,50320351,64946143,67108351,100278271],[],12554203471810577121707570946544337025157724080044679109081,194,100278272⟩),u 73 0x81085b3dce763297461cd05de7d0cf643697cc897c46cbe597c65b9ce72f8cb48e47772ba9⟩
private def x234 : Box := ⟨(60,⟨[73,127,283,12241,524287,770047,2096893,50320351,64946143,67108351],[],1532495556274930932413287978974520108398714816930049751,181,67108352⟩),u 81 0x8ea00e0520fb4fca0f6b4825061b7b8044d352500ffd7e6c2de5c5cc829d435cfc294ef37f627812dddcdb6⟩
private def x235 : Box := ⟨(62,⟨[127,283,12241,131071,524287,770047,1572511,2029567,2096893,38273023],[],1532495593121119591442067167793216197996544078756345089,181,38273024⟩),u 78 0x10c6253802058394dd797fe2306199a23c03d3fe8f933348a577c3e6c79f00fbf34457353fe49ffd9⟩
private def x236 : Box := ⟨(62,⟨[73,127,283,12241,131071,524287,770047,2029567,2096893,50320351],[],93536108563688667663082859588832242215768540625399,167,50320352⟩),u 54 0x10a3500702858672b7eac656dcba469b38355077b9c772f95c9ad815cb8bbefccf3⟩
private def x237 : Box := ⟨(62,⟨[73,127,283,12241,131071,524287,770047,1572511,2096893,64946143],[],93536108982291013388394608631121421859608503271831,167,64946144⟩),u 50 0x48a98b3026f6364d08098589ff9c6c9cee52ec0029a6fdf9d30⟩
private def x238 : Box := ⟨(62,⟨[73,127,283,12241,131071,770047,1572511,2029567,2096893,16777183],[],93536104847304119407395387721269872312766994643351,167,16777184⟩),u 49 0x8655e29e89d45d19bdb437cdd8da85dd7ee8456bee87dcff279f3⟩
private def x239 : Box := ⟨(61,⟨[73,12241,524287,770047,1048447,1572511,2029567,4600447,33554167],[],47890488119807541178283343720106623527769466636342079,176,33554168⟩),u 71 0x869e1581a72031bf1b77c1b3c7221d21de6122f9fc2bde5681737c714fa971f12f29779⟩
private def x240 : Box := ⟨(63,⟨[73,127,283,12241,524287,770047,1048447,1572511,2029567,4194271],[],46768066364288077039170743027065129284458822290781,166,4194272⟩),u 62 0x12409a3ffe4789c04385d1cde5ff19d8761487df96c0bf1dcb383be6900e057f1f3⟩
private def x241 : Box := ⟨(61,⟨[73,127,12241,131071,770047,2096893,2243623,16777183,50320351],[],11692013423182315565741412684147844405212182000813,164,50320352⟩),u 54 0x1106a660f6c8f835d8c51fdc79a9852f774dcffb67a5c43f7f71f9cf6⟩
private def x242 : Box := ⟨(63,⟨[73,127,283,991,12241,524287,770047,1572511,2096893,4194271],[],45671940531399279848784034168880024851537533047,156,4194272⟩),u 84 0x1214084013c7373039ae103f349b63c8ce6623eff9fcd715cd5cd2b64207b37660eed735de27bf7af9e⟩
private def x243 : Box := ⟨(64,⟨[73,127,283,991,12241,131071,524287,770047,1572511,2096893],[],1427248481891378742351167137876706998025610647,151,2096894⟩),u 61 0x83561e03a96f72b9044a762fe915cb8f37e407814372e2479cf13c6137939b0dffba01c0a⟩
private def x244 : Box := ⟨(65,⟨[73,127,283,991,12241,49141,131071,770047,1048447,1048573],[],44601522157203044791552362939673550052119837,146,1048574⟩),u 92 0x90ae607c0a02e0500f02a4814ba3dbbe6d35cfe5c75fdb0070287fbffa32d988c848f1df38bb80f59d78dc2472c624f10394cfb9d73799⟩
private def x245 : Box := ⟨(65,⟨[73,127,283,991,49141,131071,524287,770047,1048447,1566847],[],2854498318519155899678067643005534648200030801,152,1566848⟩),u 83 0x14c423ff9f38b49618038144fa24defc037da7c5b42b98043f40f86ad6fd636699f8b572f7ea3f3fc5cf35e⟩
private def x246 : Box := ⟨(65,⟨[73,127,283,991,12241,131071,524287,770047,1048447,1572511],[],713624581270274815301426506839128091876389213,150,1572512⟩),u 70 0x809fc0178148322f031b736337714ad991a421b458bee26fe5b63130270280f81405c0abb9f78c03c0aa01c0af25bb09⟩
private def x247 : Box := ⟨(65,⟨[73,127,283,991,8191,49141,131071,770047,1048573,1566847],[],44601536231973622028704420400113255115990387,146,1566848⟩),u 74 0x201e3fcbfdbcb425efb2b65a817bf018160168f8c04040ef19dae54619db772b666473e4f3⟩
private def x248 : Box := ⟨(66,⟨[73,127,283,991,8191,12241,49141,131071,770047,1048573],[],348449724201271156183961044133719728776861,139,1048574⟩),u 76 0x1000e05205270242a7853a10ea44f6d46cc115cf13f9fe627095b737c7660f5a04d7c097d3993f5ff3f251f934e23⟩
private def x249 : Box := ⟨(59,⟨[47,73,127,283,991,1048573,1566847,2096893,4194271,1610251231,2147483647],[],1569275434290170378877956610741321008149899092518451571877,191,2147483648⟩),u 86 0x87f0c4de465d531d3036066ff7875c02b76700c2154867ac7322f96c6c8dffc9bd732754fc2b81cdd99795bafea6⟩
private def x250 : Box := ⟨(60,⟨[47,73,127,283,991,1048573,1566847,2096893,4194271,1610251231],[],730750819212254694704996098506412052855040480091,160,1610251232⟩),u 42 0xa4521a1dcde465d83e373d88de182ee0b7ad209fb13201c0a0735830⟩
private def x251 : Box := ⟨(61,⟨[47,73,127,283,991,1048573,1566847,2096893,4194271,50320351],[],22835963114564574264842307163231245031910296411,155,50320352⟩),u 92 0x27561a269761fcb2872dd94f9af2b7dcc8ddf3c639a34eec6802ff63c8f3433e51d7f403814cfe0859bafefbbeec62fb605f6⟩
private def x252 : Box := ⟨(63,⟨[47,73,127,131071,1048447,1048573,1566847,1572511,2243623],[],89203006738881071757085875604379930796804019,147,2243624⟩),u 59 0x38f84522fdf181dfb763986401cac7685d9f3f8e46d123b8e9d4c9025c6c7a3⟩
private def x253 : Box := ⟨(64,⟨[47,73,127,283,991,131071,1048447,1048573,1566847,1572511],[],11150380812168271236963609782425641354076009,144,1572512⟩),u 78 0x10e93a45212edb393bec4ddc4e758231fce3d24d0c07815abf72b76b094389bc76810f77afdc7a0eeccfcfe73700702bd⟩
private def x254 : Box := ⟨(64,⟨[47,73,127,283,12241,131071,1048447,1048573,1572511,2029567],[],178406118954278008542245099425431173452154599,148,2029568⟩),u 86 0xcd014ff1a11329e08a91b7df1931eb9c42da6117be63c6597b0bfd85d81683dcc08a19916df1b086666c79be5⟩
private def x255 : Box := ⟨(65,⟨[47,73,127,283,991,49141,131071,1048447,1048573,1566847],[],348449621968152220782957161074344434970979,139,1566848⟩),u 61 0x78007029094ccb602e9a106ad3c69f25f6b8e2348ffe7a7064bddee6f72d9c34cc71ee809⟩
private def x256 : Box := ⟨(67,⟨[47,73,127,991,8191,12241,49141,131071,524287,579583],[],21778119237921501196258108564435745849059,135,579584⟩),u 98 0x4ea07e0521a10d3885079bb626692801ce315906e0502f0281381432feef1bfbd39f980f81453413a1f1defe7c5ca05c0a148ee480f02a300e050ff19f1796b3583bb799⟩
private def x257 : Box := ⟨(67,⟨[47,73,127,283,991,12241,49141,131071,524287,1048447],[],1361133502600875012007708589176011983503,131,1048448⟩),u 76 0x208603c0a430953df1b1c384d6c3f39803814cc74ffc9eeee5f18bdc9fe496c57febd7e4421f3efbfa3b9⟩
private def x258 : Box := ⟨(67,⟨[73,127,283,991,8191,12241,49141,131071,524287,770047],[],174225028254887214015829497751454133800159,138,770048⟩),u 75 0x105303e0501702807814cd011f7f30075e8f469e95a8d7ae731b035ff3cfbc08e253f7f7ff1ebf96604bcef180702bf3⟩
private def x259 : Box := ⟨(61,⟨[73,127,12241,770047,1572511,2029567,2096893,4636663,67108351],[],46768052938319574827216720886509620397932973353277,166,67108352⟩),u 47 0x32aa501bffc2947731f6fc880f38c6901d28dcd737f29b6⟩
private def x260 : Box := ⟨(61,⟨[73,127,12241,131071,770047,1572511,2096893,4636663,64946143],[],2923003307194877147072745096228660731466077302493,162,64946144⟩),u 37 0x522bed31b7284dd1f68e9e8015dc66ccfde32f9⟩
private def x261 : Box := ⟨(65,⟨[73,127,991,49141,131071,579583,770047,1048447,1566847],[],11150386085790291860032569345758671559793923,144,1566848⟩),u 91 0x84202c6f25dcd8c7fee6bff6b42072bb939177333b919ff699b85b31b6fceae58ddc7377389097d87cbe6bc7f63⟩
private def x262 : Box := ⟨(67,⟨[73,127,991,8191,12241,49141,131071,579583,770047],[],680566640465750191949641019084441398157,130,770048⟩),u 88 0x1680170284521f8362577c34e5fb0d129c0634dcdf4c0bfe01e05007028423ffbec7dace4ceae7bfc6491cdf5fb6232d2393e3⟩
private def x263 : Box := ⟨(68,⟨[47,73,127,283,991,8191,49141,131071,391711],[],649039231376639317516725623675647,110,391712⟩),u 99 0x7c01f8140dc0a1845093b475897137f340bc0a9495dfd3b2fffff29dbffe482702b4c0f8148605c0a01e0513c291be3f9f8f8bf15fd7ec9933e4f300e050843efbffba⟩
private def x264 : Box := ⟨(68,⟨[47,73,127,283,991,12241,49141,131071,262111],[],649038412113758284542626625985297,110,262112⟩),u 82 0x12142f8951865b5ea41381407c0a65523e193c9c4df405c0a10dbc1441df665f923c577756238bfee7300f028038142709efeb1e59⟩
private def x265 : Box := ⟨(68,⟨[47,73,127,991,8191,12241,49141,131071,579583],[],41538545182164541932678301320528157,116,579584⟩),u 71 0x47d311435383d3a51fbbf2d58285e37fce7fc7a32f626776e58db68ef12f77f3000e0508177ef30⟩
private def x266 : Box := ⟨(66,⟨[47,127,283,991,8191,49141,149503,524287,783421],[],10633834913183721106619009668430832139,124,783422⟩),u 44 0x29cb5df97cdf660e71e739b1a14bcaefc6fbff906773⟩
private def x267 : Box := ⟨(66,⟨[47,127,283,991,49141,149503,391711,524287,1048447],[],680565654035632236312178310698582279033,130,1048448⟩),u 32 0x2729b0afc9ff0c1ead95d2bac7efe4b0⟩
private def x268 : Box := ⟨(67,⟨[47,127,283,991,8191,49141,149503,391711,524287],[],5316924243386517055829290887314368249,123,524288⟩),u 66 0x7c078c801194d3e4d4ccc940865f2c8be269f2f6c320b66e7c03c0a00e055dfe0e5771bf6⟩
private def x269 : Box := ⟨(67,⟨[127,283,8191,49141,149503,391711,745231],[],162259742737767070259019943193081,108,745232⟩),u 36 0x25f0c993f853addae61447229946f6e502636⟩
private def x270 : Box := ⟨(65,⟨[127,991,12241,49141,149503,524287,579583,770047,1048447],[],713624475058314649234044010369094020813560923,150,1048448⟩),u 50 0x21cb634c0360e4333535f183fb708c4e24730397839db039f3bc9⟩
private def x271 : Box := ⟨(66,⟨[47,127,991,12241,49141,149503,524287,579583,1048447],[],43556237902025186143183556961260051630923,136,1048448⟩),u 67 0x813d3b51ae852d467860f6f5021b7dbfece3cf403bb7bae6bb94713fc9ffcf2e5⟩
private def x272 : Box := ⟨(67,⟨[47,127,991,8191,12241,49141,149503,524287,579583],[],340283433168761320027446799952387753419,129,579584⟩),u 91 0x51a99a0bb28be4777358e32f35991eeb9e52603c0a272d34c038c3073b4b5a9850f28a5b4b89af9b3b01eb6e607ecfcbe6e601c0a⟩
private def x273 : Box := ⟨(68,⟨[47,127,283,991,8191,12241,49141,149503,524287],[],166154306780494689402151968547258519,118,524288⟩),u 76 0x2601c0af62323b977fd62a3521874c36610e0c2100efa67669767ae9b7f06a07a99979f33546df71ddf39⟩
private def x274 : Box := ⟨(68,⟨[47,127,283,991,12241,49141,149503,262111],[],10141234728290962329417853783177,104,262112⟩),u 74 0x7c2536272975cc2f66f250e7b2f74e12d3ffe5179a79cfcf50051dabb9bf9188b79afd⟩
private def x275 : Box := ⟨(63,⟨[73,127,283,991,524221,524287,770047,783421,1572511],[],174224582480869375950530213615056288538549,138,1572512⟩),u 40 0x3013b243f750fe90f6fdee567ba7dcf9ef937e9⟩
private def x276 : Box := ⟨(63,⟨[47,73,127,283,991,524221,783421,1048573,1572511],[],21267656564783745956430960803455502671,125,1572512⟩),u 73 0x623812b50425f9e0455b071457cdbfb48c212cd3090022a679b81fd6cad96ee5c180095be46e⟩
private def x277 : Box := ⟨(65,⟨[47,73,127,991,49141,391711,524221,524287,579583],[],340282893189233556788102209113860807929,129,579584⟩),u 89 0x11957c530411b761c2570a2e5b850859ae6f00dd8787ba2d51bce640ae52eb94bae427ff80c690bbfa3afe7dcb9⟩
private def x278 : Box := ⟨(65,⟨[73,127,283,991,49141,391711,524221,524287,770047],[],2722264307255542763677898535175191882029,132,770048⟩),u 63 0x45300e05204061e7a1ff5cffd2e32941f9b3840d89373fc0294bdda7159be85e8c99⟩
private def x279 : Box := ⟨(66,⟨[47,73,127,283,991,49141,391711,524221,524287],[],166154043118160982242462123939492029,118,524288⟩),u 73 0x211405c0a127fff29b4b839777ea75fdde269bb9180f02aa6f000e050acc894fc52ba5d6ce4a7cadfe3d5fd5f3⟩
private def x280 : Box := ⟨(63,⟨[73,127,991,262111,524287,579583,770047,783421,1572511],[],178406004968418220566830653416162617752228859,148,1572512⟩),u 56 0xbc3489745da443f4f39dab43f2b3fe14bb39474bef1734fceefddc99⟩
private def x281 : Box := ⟨(65,⟨[73,127,991,49141,262111,391711,524287,579583,770047],[],2787599158568271840554342019896655333153539,142,770048⟩),u 56 0x5980702818a38ea4f451af7dee5ff1248ff31fc0dde8e71f1fcfeeee5⟩
private def x282 : Box := ⟨(67,⟨[47,73,127,283,991,49141,391711,524221],[],316914291443734027817706950467,99,524222⟩),u 69 0x401c0a44c1efff06a1b477b37161e129754c6eb18c79b6b4e48c4acd896bfcad1e33ecc9fe3⟩
private def x283 : Box := ⟨(69,⟨[47,73,127,283,991,8191,49141,97927],[],1237944054319731908881636249,91,97928⟩),u 84 0x8603c0a29fb2035c686b7f867c44bcdff967bb95b73fbdee5e29766897ecd507ecf8f0c1c04adfee680381405f3⟩
private def x284 : Box := ⟨(69,⟨[47,127,283,991,8191,12241,49141,149503],[],316914794340684948133659557737,99,149504⟩),u 82 0x981f0290c0b8144efd672d7ca01eb35f7f30deff980f0287014f4b8b5f1e5257f96ea56cacf27d7373f77fc94038143a9a⟩
private def x285 : Box := ⟨(69,⟨[47,73,127,283,991,8191,12241,49141,131071],[],20282527759704072353654194953457,105,131072⟩),u 79 0x3e013c0a08e052183f028498370281781424081ddc5bbbeff9a10270284380783dfff76f77f0297f39d9bff1ee63ff9f80f81405c0a01e055e3c80702b73⟩
private def x286 : Box := ⟨(67,⟨[47,73,991,8191,71881,97927,131071,786271],[],5192300906858755086100812688862809,113,786272⟩),u 53 0x1e14c11508a996c3ad3e103fa6d7a9f774154295b36da70957ab73f61725⟩
private def x287 : Box := ⟨(66,⟨[47,991,8191,12241,71881,131071,149503,524287,786271],[],696899956637320882920212074129858606993879,140,786272⟩),u 46 0x1a9f10554983a69e95d5db0c1becb881b38add47fcc626⟩
private def x288 : Box := ⟨(67,⟨[47,991,8191,12241,24571,71881,131071,149503,524287],[],21778151342902906776712521348803091850579,135,524288⟩),u 80 0x98818dcf31381baf81ba97ffa327fa8426ca2460c67ea0366ff0626f02ba8e0cf3e7fc1973cc03815eefd⟩
private def x289 : Box := ⟨(66,⟨[47,73,991,24571,71881,131071,391711,524221],[],41538540502043137716996548732480047,116,524222⟩),u 81 0x61bc37ece533ce37127a8c960fbeb01b1e21c48f4df11ffffe07f7cd3981b23305ddd79c429d76fe⟩
private def x290 : Box := ⟨(68,⟨[47,991,8191,12241,24571,71881,131071,149503],[],41538606417673729802021643391507117,116,149504⟩),u 79 0x868499ccaa16a0fddcc9ff23cbd2306d9e8f9ff95de84ce5637dce1e3d0fbf3e78cbfa480702bcde73⟩
private def x291 : Box := ⟨(69,⟨[47,73,991,8191,24571,71881,97927],[],1237952023751130836604090979,91,97928⟩),u 84 0x30d0c452c4b6effd09017fa5e5fabffcbe3bf36f30e7500e055fb011409679500ce95995bb3d1b42ea475fd⟩
private def x292 : Box := ⟨(69,⟨[47,73,991,8191,12241,24571,71881,131071],[],20282658331205275315863761714347,105,131072⟩),u 76 0x400f0299880381480c843b0853aede9ef7ec9a11e7f88bcfb727cffe7feeeeee5e2fe4d7f73c75ff9⟩
private def x293 : Box := ⟨(68,⟨[47,283,991,8191,24571,74167,97927,131071],[],649038717122106298109745114036073,110,131072⟩),u 86 0x650aa781544f886dbb3edf02ebb0d3cfc8115ee524bc6b6b99e9ff3f57244bce61477ffd37bfc410c2cc0c68175ada⟩
private def x294 : Box := ⟨(65,⟨[47,991,24571,74167,131071,262111,391711,524287,579583],[],89203220851610127555554115752032129692066403,147,579584⟩),u 46 0x260e5be944159db8777a04adf6e509de8b6318c7bb9afc9⟩
private def x295 : Box := ⟨(66,⟨[47,283,991,24571,74167,131071,262111,391711,524287],[],43556335332481570539891292114891383465103,136,524288⟩),u 64 0x980702aeff03ce0e6708b3f2c4fe6853437587df34c3f1fffb4108ba6e646e67efa⟩
private def x296 : Box := ⟨(67,⟨[47,283,991,24571,74167,131071,262111,391711],[],83077275104058598706226345713113969,117,391712⟩),u 70 0x42043b9761e57d9ae5c01abf284a7b3d15b77cf23fc5a8070285e7fff987bd96bfe0535a⟩
private def x297 : Box := ⟨(65,⟨[8191,24571,74167,131071,391711,524287,579583,745231],[],44601720739343216245270405377206663157247229,146,745232⟩),u 72 0x2eff118295b2c03db3d30636ff74bfbaf127fff93479bf1df8d1470e168e06eab396b535f3⟩
private def x298 : Box := ⟨(69,⟨[47,283,991,8191,12241,24571,74167,131071],[],81130668112897394948904693709759,107,131072⟩),u 79 0x9003c0ab42071293e73f7221695de07014b6f3383db03cb3ff3e33ffe7c0400702846c598a6b4291effce73e7f9⟩
private def x299 : Box := ⟨(64,⟨[127,283,24571,97927,131071,149503,524221,524287,745231],[],89203007778597450158064821019835246278467549,147,745232⟩),u 45 0x84226c306020f49da978467dc88eff7faf8cff4fe5⟩
private def x300 : Box := ⟨(65,⟨[47,127,283,991,24571,97927,131071,149503,524221,524287],[],5575195467316487687726604460416791928827683,143,524288⟩),u 60 0x4c0381407b91112636311d89d8c5efa33c0933c93a6b9e67f0952f7f794ff5bd5e⟩
private def x301 : Box := ⟨(65,⟨[47,127,991,24571,97927,131071,149503,262111,524287,579583],[],5709001198789985914217471374334915372774209453,153,579584⟩),u 82 0x13114bdef72318de7e58d1b3c3d7bce0c6870d9e98def78cce3e86c9ff9cee032b44cf4c1db40a07fec763bffa⟩
private def x302 : Box := ⟨(67,⟨[47,127,283,991,24571,97927,131071,149503,262111],[],5316941009902054882679996155685549119,123,262112⟩),u 90 0x20980f02902321b0576efb9e366f23161ebdf57a166366bfe7a9f7e0b5a0d401c0afb021430c75a95b3609c29c00cf5cdf8a70cf3⟩
private def x303 : Box := ⟨(70,⟨[47,73,127,283,991,8191,12241,49141],[],154744586977318189024682767,88,49142⟩),u 72 0x4304e0501f0280b814cc403c0a410c0e0bff8875ec9f240381424612b615b93803fde793ff63fefdefc5ae063ebf14b0⟩
private def x304 : Box := ⟨(71,⟨[47,73,127,283,991,8191,12241,24571],[],77373867984365096813770177,87,24572⟩),u 93 0x4305e051304e0501f028445c20d43359eb8333fe7f6ffb2584a1005c0a10939351fbf0a7de80897da18f7df980f02a311100e055b3bfff3c7f8bbaf37fdb0⟩
private def x305 : Box := ⟨(71,⟨[47,73,127,283,991,6143,12241,16381],[],38686146840440871026302631,86,16382⟩),u 92 0x4c1b815534305e050270280f81405c0a4618fbdf088b5e5067b1c9ee6d7bceff00f02840381568c213b209cc16619e1b3d59cffb5cc2bd3b07b969e6063fba⟩
private def x306 : Box := ⟨(71,⟨[47,283,991,6143,8191,12241,18541],[],38686421954154978895634111,86,18542⟩),u 79 0x100c0b814203c0ac207e9fca0fd797c9908b83551f32924e727bc64986264bd2e397de657f1a39aeffbf401c0a9⟩
private def x307 : Box := ⟨(71,⟨[47,73,127,283,991,6143,8191,24481],[],38686928204068279139377181,86,24482⟩),u 67 0x4088b0958fe5e32fe5f2cfe600e055c9f3f8fe2fc76c023a08f9fa24cfbae6b999⟩
private def x308 : Box := ⟨(72,⟨[47,127,283,991,6121,6143,8191,9343],[],1238000904060987410290848611,91,9344⟩),u 88 0x164c0b81453f861c8df47ebbd53dfd19f3584a93b186ee8078144c6e3f8b53f758d77a6e46800381437ff924bb9798b1f8ccf8ffd609⟩
private def x309 : Box := ⟨(72,⟨[47,73,127,283,991,6121,6143,16381],[],19344653607576061723061711,85,16382⟩),u 66 0xf0455b345c5026c79c3afe7867ff45dcbdff3dcdfeb00b1c577e327df7fcd3da6⟩
private def x310 : Box := ⟨(72,⟨[47,73,127,283,991,6143,8191,12241],[],19344254243944275354156941,85,12242⟩),u 64 0x10c9a3ab0d0d4d6a780473ef3cbefefe5911cbed9940ad44b6fa2896df7d03e050170280781401c0a⟩
private def x311 : Box := ⟨(65,⟨[47,991,9343,49141,71881,131071,524287,783421],[],21267674060468420881593484397496760039,125,783422⟩),u 86 0x260e4210a535352899d9ae5dfddfce9cb73b44cb886c7e1b36fefc309fe84326ca0dbdbdcf63f886df3a⟩
private def x312 : Box := ⟨(71,⟨[47,127,283,991,9343,12241,24571],[],1208984884141001900734777,81,24572⟩),u 85 0x6311fc0248c982448a56cb72db180f64841838e978195b72a25bee23abc5bb97e803814204dfcbb32664e⟩
private def x313 : Box := ⟨(73,⟨[47,73,127,283,6121,6143,7927],[],9446169862888174221107,74,7928⟩),u 70 0x5301e055a0868d77d145ffc6ffb3a4e1d39b790337efa039a117540a32b0f3d00e057c4a7f2749⟩
private def x314 : Box := ⟨(72,⟨[47,73,127,991,6791,8191,12241],[],75564666709976176699199,77,12242⟩),u 91 0x61a312de8d4c5ac4a7114a5b28b04d2e800b848adffc7281937d1f5fbe31cd7ffdff8a7f3e088cccb4f96d4e3e⟩
private def x315 : Box := ⟨(69,⟨[127,283,7927,8191,9343,391711,770047],[1],5070603691891137947063268074937,103,770048⟩),u 72 0x432654a97cfea050a27516db49d91b6db6dd7d7e436036591cce9136db6977b7f51a75b5⟩
private def x316 : Box := ⟨(69,⟨[47,127,283,7927,8191,9343,783421],[1],618970190954824896521832507,90,783422⟩),u 60 0x13a9195f13ca87347c9bcdb249f5abe504dacfb0eabc8729337d75d6db75⟩
private def x317 : Box := ⟨(68,⟨[127,283,7927,8191,9343,524287,770047,1566847],[1],10633826751545486330666665958168586663,124,1566848⟩),u 66 0x1f04083e08636e9d2539272cb76eda8eb6a16db28bd7347b2023efbfe25dafb705⟩
private def x318 : Box := ⟨(68,⟨[47,127,283,7927,9343,12241,1048447,1048573],[1],1298074592766336835115770556552427,111,1048574⟩),u 76 0x12940c667f46f26b9081bd38463e4f9f796d9cd89b1907c36dedb6dc307af1336f9e5316ed75⟩
private def x319 : Box := ⟨(68,⟨[47,127,283,7927,9343,524287,1048447,1566847],[1],83076800143816182142149323885798871,117,1566848⟩),u 68 0x1255f018d1052b3506defbcb6eb90ecffc751ada8cab40d37c2db6db2d47586d1b6d⟩
private def x320 : Box := ⟨(69,⟨[47,127,283,7927,9343,12241,524287,1048447],[1],649037915355139260950207565694713,110,1048448⟩),u 94 0x17280781485db0f437a04349b873c967adee8ffa01c0a2750ef51762a2ff366596a194eceadb6d28521e967b5bb670b76d4368f5bb5⟩
private def x321 : Box := ⟨(69,⟨[47,7927,8191,9343,12241,524287,862583],[],40564861372932630695947286921969,106,862584⟩),u 70 0x1121ffdfe6f24ffc6109d93a3ae8ebb2544b5fe273e95b63eb099f8b7c1cb5a976d⟩
private def x322 : Box := ⟨(69,⟨[47,127,283,7927,8191,9343,12241,1048573],[1],10141217428586342482198219489131,104,1048574⟩),u 70 0x12948b68a6327513a91b812e983db6aed5d89d9c6dca6aeb1cadf6d43fa5acbaa8b68e9b76⟩
private def x323 : Box := ⟨(69,⟨[127,283,7927,8191,9343,12241,524287,770047],[1],83076824518072471768903190926709289,117,770048⟩),u 31 0x2950ccbc0cb80381485d89c91cfbebb4b1d⟩
private def x324 : Box := ⟨(68,⟨[47,127,7927,9343,579583,1048447,1566847],[1],324518809615607214555875494444533,109,1566848⟩),u 48 0x19944d0d84c894b46da8986dba6d27656da53a8184db6dc36d⟩
private def x325 : Box := ⟨(69,⟨[47,127,7927,9343,12241,579583,1048447],[1],2535304818214316977585221739899,102,1048448⟩),u 60 0x54a42d02c1ab6be00e05218cb49ca36db72fb49a1da8b6db6ca862deddedbb6e⟩
private def x326 : Box := ⟨(70,⟨[47,127,283,7927,8191,9343,12241,524287],[1],5070613550016305723077227719289,103,524288⟩),u 86 0x6f52429167ffcb7aec877e3d86db6d03e050ff264e98ddee88e4df122b80b81483dd7cf00f02803815777ff1d1ab4e5d76b3d3ecd⟩
private def x327 : Box := ⟨(70,⟨[127,283,7927,8191,9343,12241,770047],[1],158456769895252927821790719447,98,770048⟩),u 66 0x23abfa022d9af74505b8f29b7bf232a5f7df040adb5e1a596d99a376a0e16ebb6de⟩
private def x328 : Box := ⟨(70,⟨[47,127,7927,8191,9343,12241,579583],[1],19807087784116383912015153147,95,579584⟩),u 63 0x35291d48b6e0c4ec1197cbe48a6d14e1dad15c8b86cf2b45737403815ffb18be999⟩
private def x329 : Box := ⟨(70,⟨[47,127,283,7927,8191,9343,391711],[1],309485490520557165357404937,89,391712⟩),u 55 0x4b500f02a7927096798038152d6bf142be16cdf6a2eaf0b46dbaf7db6eff6ee⟩
private def x330 : Box := ⟨(70,⟨[47,127,283,7927,9343,12241,262111],[1],309485099866244845923690087,89,262112⟩),u 43 0x90a1ba40e8e5cb3f06656d7db6dbaa806fb6d924b6d⟩
private def x331 : Box := ⟨(63,⟨[6121,16381,71881,131071,524287,306151423,2147483647,16624123903,100931600383],[1],421249166675426673648043316077355977259450739934029721262415952263,219,100931600384⟩),u 77 0x252916d9ef1b4a95fdfeff713ab6143289db6e42db6d15da2c3b8b6ed1df61474fd75febf9da7ae⟩
private def x332 : Box := ⟨(65,⟨[7927,16381,71881,131071,524287,770047,306151423,3209166847],[1],374144419241626562193529449659008815858400434429543,169,3209166848⟩),u 67 0x53285272a19485b5c3546aed1b6de16a3bcc7e3f85c85b6db6dacedb75b6fac7516d02d⟩
private def x333 : Box := ⟨(66,⟨[6121,7927,16381,71881,131071,524287,770047,306151423],[1],713623846737313682334259064269459892581667649,150,306151424⟩),u 94 0x23a8bd468a01e055f3a724abdd5db6db6768a76db75d6a76db6dc7a76c806db75785b6db6d00e050fde7fe49d5651edbe6fb6d9⟩
private def x334 : Box := ⟨(63,⟨[47,7927,9343,71881,1048573,4194271,12535807,33548287,2147483647],[1],766247770650687049426763966295733837963398279054735753,180,2147483648⟩),u 59 0x4c54ca3289dd75aeb4a1487b9e1b6b32a6a6fcfbf6eb6db7ec6a4edb70edb6d⟩
private def x335 : Box := ⟨(63,⟨[47,7927,9343,16381,71881,1048573,12535807,33554167,2147483647],[1],2993155354119880994312992561251488349584392386896403,172,2147483648⟩),u 76 0x2d55c8ea277ad3b3683dedb758d295cd17ad27c5c2ed77c2dd72596db759673ad90fdb6dbd22db6d⟩
private def x336 : Box := ⟨(63,⟨[47,7927,9343,16381,71881,12535807,33554167,2147477503],[1],2854495386237980848901360805075388472394172239,152,2147477504⟩),u 41 0x2a55c806e6ca5b6a42a83d6cada355d36ddb235b3ed⟩
private def x337 : Box := ⟨(63,⟨[47,7927,9343,16381,1048573,4194271,12535807,441636851],[],356811923576711809547644566442967882617564109,149,441636852⟩),u 49 0x30c98318fcdfd8d0205193245f7bfdf700bdce40a39bdd0fba⟩
private def x338 : Box := ⟨(64,⟨[47,7927,9343,71881,1048573,4194271,12535807,33548287],[1],356811923444037778708525814583645971746670199,149,33548288⟩),u 68 0x162a388569410badacaa41a74a4f5feb6dbce8dbe80702af13aadf86d6db6db1ec8d3b6d45b6d⟩
private def x339 : Box := ⟨(64,⟨[47,7927,9343,16381,71881,1048573,12535807,33554167],[1],1393796575960553051099900907069160256839149,141,33554168⟩),u 63 0x25280781401c0abc4ea95b7195cefb6dd756554c843d19eeb77ca01bedf2eb5d850d7567ad⟩
private def x340 : Box := ⟨(66,⟨[47,6121,7927,9343,16381,71881,1048573,4194271],[1],85070601115996620935161950003065902611,127,4194272⟩),u 90 0x90aacca02e0500f028a952d7c9529e17cbf79740eab86fd2dfadbb5b201c0af33378915d66febabba4d0d0f5d6db68db6e1a2db6cd⟩
private def x341 : Box := ⟨(67,⟨[47,7927,9343,16381,71881,131071,524287,783487],[1],170141187898017374961018787341647948823,128,783488⟩),u 49 0x54af7e8b5e9e951d483fbc80853aedf5d4ce18adb7db36fb6d⟩
private def x342 : Box := ⟨(67,⟨[47,6121,7927,9343,16381,71881,131071,1048573],[1],2658456918705251306506568590549311411,122,1048574⟩),u 43 0x142b0f0210ed4d5cd13b103da6e540f9da63bafe00e054e7376⟩
private def x343 : Box := ⟨(67,⟨[47,6121,7927,9343,16381,71881,131071,524287,786431],[],348449154480024609306420332252681772787493,139,786432⟩),u 32 0xd3c31793298c68cd5d9851fe70b1de599⟩
private def x344 : Box := ⟨(67,⟨[47,6121,9343,16381,71881,131071,524287,1521983],[],85070646633856587426163601937151990787,127,1521984⟩),u 26 0x688370ebe48a1adefe7f673⟩
private def x345 : Box := ⟨(68,⟨[47,6121,7927,9343,16381,71881,131071,524287],[1],1329229727007294763201426440155646609,121,524288⟩),u 78 0x1395f004e0569c8cbad01e7ea40f81405c0abbb44e93dfc67e73cc03c0a97b1932ffbfff18070281c428adbb27e71c8b6d7d⟩
private def x346 : Box := ⟨(70,⟨[47,6121,7927,9343,16381,71881],[1],19343022775594115283241617,85,71882⟩),u 70 0x28564abc9f00702919553932ed4dacca19e62bedfbbedb5b643af92fb532810676dacedb47dbed⟩
private def x347 : Box := ⟨(71,⟨[47,127,283,7927,8191,9343,12241],[1],9671446268963956235949447,84,12242⟩),u 82 0x37281381553400c11525f2b3cbc565d4d9095ba731cd8bc6c7d51ff503e050170280781401c0afffbc446d9bd267f1b2ab599e34ea6d⟩
private def x348 : Box := ⟨(70,⟨[7927,8191,12241,13723,71881],[1],604477630412538744167601,80,71882⟩),u 88 0x55022be17e1781d803aed6da53931c96636df76b90245b68adb750581fe94208c3c36db1a2ddb5c06dbb6375b7fa⟩
private def x349 : Box := ⟨(70,⟨[283,7927,8191,12241,13723,48767],[],38686313260615472670666127,86,48768⟩),u 80 0x20465b9d0908951022addd616f20f33276ee2e0ac9f283fee277fa98c4e7c45befd84d7c63db319a04e7a⟩
private def x350 : Box := ⟨(63,⟨[127,283,7927,24481,33548287,33554167,224853721],[1],1361129469503862858097551744217683413913,131,224853722⟩),u 74 0x13557498dd2b6dbb08aace5be5ccca275476f5cad9d60d576d6d413a36eb6cb2cfa29e1b7db6cd⟩
private def x351 : Box := ⟨(63,⟨[127,283,7927,33548287,33554167,112426861,200548351],[1],5575186304082836321087023527567811405920243,143,200548352⟩),u 50 0x24aa6b752144c66b6d47b2d1c5bef970ea6500ebf6a36816d⟩
private def x352 : Box := ⟨(63,⟨[7927,24481,33548287,33554167,112426861,294428671],[1],5575186312946938434164625589607216441156823,143,294428672⟩),u 48 0x434053b5095a08a9879f3b6ef7200972eda4a24b9a46beb67d⟩
private def x353 : Box := ⟨(64,⟨[127,7927,24481,770047,33548287,33554167,169238527],[1],2787593174264613084910077608319896883440979,142,169238528⟩),u 85 0xcca29a0469d6d045227da36dacf578bbe8a68780cbec7f7bed44a32b6e9df2248cb2f8d0d033f5b61d367cd⟩
private def x354 : Box := ⟨(64,⟨[127,283,24481,770047,33548287,33554167,74069887],[1],43556143017208822108816760348686660168071,136,74069888⟩),u 69 0x6850ec4ea4209fbadb6e199c1a88125bedbed1d6418eafae8eacbeb652d97d96a3dd5⟩
private def x355 : Box := ⟨(64,⟨[73,283,7927,24481,33548287,33554167,195591937],[1],680564740352517857249458052694194226039,130,195591938⟩),u 58 0x861a1f9e50f12690f5a06bad8f1aebd6879e6d004f2c8f397fbf501bb6⟩
private def x356 : Box := ⟨(64,⟨[127,283,7927,24481,33548287,33554167,112426861],[1],680564737778631328544463688850713068333,130,112426862⟩),u 59 0x4c501702b83a9d1b7dc03c0a00e0532a9e1ac3966bbb7d0344b76ec2db4e1ab51abeda77d21abb5⟩
private def x357 : Box := ⟨(64,⟨[73,127,283,7927,24481,33548287,33554167,73924511],[],10889035754013102931783288742580219737053,134,73924512⟩),u 43 0x784a361db3e16d876752ab095a8c77843b7f23195b870636⟩
private def x358 : Box := ⟨(64,⟨[73,283,24481,770047,33548287,33554167,128861311],[1],43556143267242075517381765381433113435137,136,128861312⟩),u 34 0xcca1b6436ec5c3f3428c574c10f35fbfe269⟩
private def x359 : Box := ⟨(65,⟨[73,127,283,7927,24481,770047,33548287,33554167],[1],340282371916015563767919661167227895543,129,33554168⟩),u 67 0xce502f02813814815a2a379e25449ff5895c07c0a02e050aa780e3357442365f7c80f02bfc500e0542290333763bb5ae⟩
private def x360 : Box := ⟨(65,⟨[127,283,7927,16381,24481,770047,33554167,38273023],[1],87112287531048548637784545154054016264259,137,38273024⟩),u 81 0x4a5699552d512ca6dbcbe6bc80392b2e0b85725f3c777abb1596a6365b1b2a35cbbca34ee60368c5b6⟩
private def x361 : Box := ⟨(65,⟨[73,283,7927,24481,770047,33554167,66572383],[1],5316912139806460912845305797100669481,123,66572384⟩),u 46 0x63a8503ad4a38e6ffca8b8b64a7966a822a4649bdbec3ed⟩
private def x362 : Box := ⟨(66,⟨[73,127,283,7927,16381,24481,770047,33554167],[1],166153506864784212382655840805831909,118,33554168⟩),u 75 0x14942d3b838480f02aee48c5bc922d724c1abd81afee8cbde00cb2cf3201c0abd87b79fb73405b5b981b4df9⟩
private def x363 : Box := ⟨(66,⟨[73,127,283,7927,24481,770047,4194271,33548287],[1],42535297757162575803489210897815764959,126,33548288⟩),u 59 0x231401c0a1593ca4ead012f2db5fba3b7d7f4ddc61830ffe81297ff2ebd31eb9⟩
private def x364 : Box := ⟨(63,⟨[127,24481,33548287,35893447,67108351,112426861],[1],21778071665094747987864427035650240542383,135,112426862⟩),u 72 0x9d5e6a114828ad923f6b6c8ca27551676e91be83276dbed965e1288bdb1ff664679ec8dedbed⟩
private def x365 : Box := ⟨(65,⟨[73,127,24481,131071,770047,33548287,35893447],[1],21267648616527912157514965952697625053,125,35893448⟩),u 66 0x6755655210d32da854596ddbef2cca1c0228d9f803815ff1b963922d3a9e26d3826f599eff6⟩
private def x366 : Box := ⟨(66,⟨[73,127,24481,131071,770047,4486681,33548287],[1],2658456151131209812386963139974138819,122,33548288⟩),u 83 0x9d401c0a14be5eefb990737858df50fe93c3992e2a0451aeb37b7d204c9bfac3bebe32d867fe70b3e99df7ae⟩
private def x367 : Box := ⟨(66,⟨[73,127,16381,131071,770047,4486681,12534271],[1],664614004569726081842009485526787927,120,12534272⟩),u 78 0x2328a143b23aa597d045716dd176970877baf6b701f7d66550fbe496676431d4aeea51e9db0e4663da5⟩
private def x368 : Box := ⟨(66,⟨[73,127,16381,24481,131071,770047,35893447],[1],10384594360580727387131648697030039,114,35893448⟩),u 60 0x4ea1be4929f93e52748a96c6cb7e6f4d9c3fef73c78ef8fc621a0f7bd2d6775⟩
private def x369 : Box := ⟨(66,⟨[73,16381,24481,770047,4486681,33292033],[1],2596148584493424314274110540785353,112,33292034⟩),u 48 0x9c2285801cf65bee5fa74d9cf2f2d38992f8d9d8632cc81af5⟩
private def x370 : Box := ⟨(66,⟨[73,7927,16381,131071,770047,4600447,12534271],[1],42535296526905124913031161505768554649,126,12534272⟩),u 35 0xa1422376bc65e7f39f79a87975479b6ed⟩
private def x371 : Box := ⟨(67,⟨[73,127,283,7927,16381,24481,770047,4194271],[1],20769188977072962152641557040367517,115,4194272⟩),u 88 0xe0a695022b8392cb07dff9ecdcc78afdf543976d31edaf7d846e5f44e128adc80f028038158a156d91b75bb6d51adbb5⟩
private def x372 : Box := ⟨(67,⟨[73,127,283,7927,16381,131071,770047,4700351],[],41538379020451887470193421045361569,116,4700352⟩),u 71 0x21e492862d3e098a706ab3fef4661494b818d925804ba7bffa359cdfc8c59b0978b7069⟩
private def x373 : Box := ⟨(67,⟨[73,7927,16381,24481,131071,770047,4600447],[1],83076757657079886257119848838653639,117,4600448⟩),u 59 0x8ea00e05522ae98a5ea5268b330db7df527fe3f8213c8aff9aeed41ab4dba8b7bbd⟩
private def x374 : Box := ⟨(67,⟨[73,127,16381,24481,131071,770047,4486681],[1],1298074331237250591564059386874697,111,4486682⟩),u 56 0x58a1977407c0a8550b6404e76dada2d39d2f2dc08eb40b81403c0a00e054d22b611d36eedeeb0⟩
private def x375 : Box := ⟨(67,⟨[47,73,16381,24481,131071,780287,4486681],[],162259294169925231308078504816819,108,4486682⟩),u 72 0x1084269ea24ff98d9297dc8149bcf6e47ffbf2257cc2076db8118e4cd7fc6f17e25⟩
private def x376 : Box := ⟨(66,⟨[47,73,127,16381,131071,786431,4486681,12534271],[],10633824360809747048620576839456516179,124,12534272⟩),u 78 0x7c011432c273dc5a4a2417cffb16856ca8ddac57e647bbc9463f9f2ff3f58fa3fc9f52d8affe3⟩
private def x377 : Box := ⟨(67,⟨[47,73,127,283,7927,16381,24481,786431,4194271],[],332307032623609526361036170608730609,119,4194272⟩),u 77 0x14c6fb3bad14e53715f6e50bf49d90be3a6e7d6c250fb287a0d58689baeec1cc18ddf7f970da3ac7ff3⟩
private def x378 : Box := ⟨(67,⟨[73,127,283,7927,24481,131071,786431,3079627],[],41538375493431414831193774298807449,116,3079628⟩),u 40 0xa55225345e598c11531dcc83bbaf8cbbaee6e3c74ba⟩
private def x379 : Box := ⟨(67,⟨[73,127,283,7927,16381,24481,1155071,4194271],[],10384598983757547035706407501608927,114,4194272⟩),u 56 0x44403123022adb274f57f53cfe40dddcbff3fb7d2a7b037df9fff92fd⟩
private def x380 : Box := ⟨(68,⟨[73,127,283,7927,16381,24481,131071,770047],[1],649037310277263968472442892421117,110,770048⟩),u 96 0x1ad407c0a02e0500f029e1817b99ee832a4115e4dcc9d7329db0eb0212cd4f300e05201f9d3b01b07f53fd1baf774849508caf2e1ededb66631d391675a⟩
private def x381 : Box := ⟨(68,⟨[47,73,283,7927,16381,24481,131071,780287],[],81129665167292757904539266570159,107,780288⟩),u 58 0x4c706962c9343d1ab0f4e13722545b659cd5c7cc77973c93d8f88bb85f72e00e056⟩
private def x382 : Box := ⟨(68,⟨[47,73,127,283,7927,16381,24481,131071,786431],[],10384597245387607102561415778297809,114,786432⟩),u 59 0x7c00b81403c0ac300e0520bbfa1fe592115be6c2d3fcd7fe4518ffcdeaffe07beff8f6⟩
private def x383 : Box := ⟨(68,⟨[73,127,283,7927,16381,24481,131071,1155071],[],324518795614323787737386195990527,109,1155072⟩),u 48 0x24207f97f978d97e42071752c1779e373233fff2ff201c0a⟩
private def x384 : Box := ⟨(68,⟨[47,127,283,16381,24481,131071,1157341],[1],79228221720063295562719365207,97,1157342⟩),u 28 0x21a042d76ff6a1a35ef6eb32b6d⟩
private def x385 : Box := ⟨(67,⟨[127,283,7927,24481,149503,524287,3079627],[1],1298074629865824422253265340536179,111,3079628⟩),u 89 0x3e082e06c607bbf3c10e62689a1cedb5b46db69948ea96a761a3df65d89d9b6d6cceacec8db449dc36d276d9f7fba⟩
private def x386 : Box := ⟨(68,⟨[47,127,283,7927,16381,24481,149503,524287],[1],324518762842418021229111434123739,109,524288⟩),u 67 0x92ac340a64f08efae99e7fcd205b243dc566bed9419db680702878fdfcd31399b2cf6b6d⟩
private def x387 : Box := ⟨(68,⟨[47,127,7927,16381,24481,149503,579583],[1],1267651648032209019699262930497,101,579584⟩),u 65 0x8ca006fc868eac596a89a56cbfcd2389df4b34329eb74779d6eaeda403d4badc36d⟩
private def x388 : Box := ⟨(69,⟨[47,73,127,283,7927,16381,24481,131071],[1],39614145088587328459437951117,96,131072⟩),u 88 0x3057904e0501f0280b8152130e63c70606ff86edfe4f300f028038148fc6cbf28881dcff77feebd8f293d7e46db99a1a3bb0eefb74d⟩
private def x389 : Box := ⟨(69,⟨[73,127,283,7927,16381,24481,144383],[],309485726204345868576076801,89,144384⟩),u 58 0x22a784ad3417e481b1aeddde0e31deff46c572bb77cfff714596ee8b9de3⟩
private def x390 : Box := ⟨(69,⟨[47,127,283,7927,16381,24481,149503],[1],618971599224123469071541797,90,149504⟩),u 34 0x2a5522b18582ca5e6261cf00f02803815f095b3efbaba3bae⟩
private def x391 : Box := ⟨(64,⟨[47,127,16381,131071,524287,783421,1793983,4486681],[],10889038652619165556221100151902726289743,134,4486682⟩),u 58 0xb6687a7f9e908ca5b8fdfcfcdcdc7cf97db44ff92fb5f987fa328da39a⟩
private def x392 : Box := ⟨(65,⟨[47,127,283,7927,16381,131071,524287,783421,1793983],[],5444520539794411833169908677677243801723,133,1793984⟩),u 77 0x806c1fc2dd84fba80445a497696c85ec4915f941f5724a2bfbccfee1803815c6ff14bed37e3ef73⟩
private def x393 : Box := ⟨(66,⟨[47,127,7927,16381,28031,131071,391711,524287,579583],[],87112338087865058530374569226038766831701,137,579584⟩),u 78 0x4d0def17e66c78856f96883e37ee0c8f5e51122cb2e31efdbbf2ca3e25b3c71903aff3bfbe⟩
private def x394 : Box := ⟨(66,⟨[47,127,283,7927,16381,28031,131071,524287,783421],[],85070680854265150837876228561792849211,127,783422⟩),u 71 0x80a68d8018ee69cc6f396001c0a198f772f116c6c5db1e4e4c2822b079bb1a375bc7e4fe73cbcb963⟩
private def x395 : Box := ⟨(67,⟨[47,127,283,7927,16381,28031,131071,391711,524287],[],42535394721490815921267537334547374601,126,524288⟩),u 68 0x7800f029086292bf274c86c5cade7e7c3fcadfcf099ff675201c0a11714fbb949b6366052b659⟩
private def x396 : Box := ⟨(64,⟨[127,7927,12241,16381,131071,579583,770047,1048573,1793983],[],5708992722758365519750971235320250166900153057,153,1793984⟩),u 64 0xe4d8ac4ce56cd7cc4851ab4ae9a672b66be77773716c2198bff6eb000db78c039fbe⟩
private def x397 : Box := ⟨(68,⟨[47,127,283,7927,12241,16381,28031,131071,524287],[],1329234478443978028935199482557789831,121,524288⟩),u 78 0xb0944c71900f97bbf979e5d418dcd58b47b78232dae5f7280702bef1e07fe32cb3ff39e2f03bdd⟩
private def x398 : Box := ⟨(69,⟨[47,127,283,7927,16381,28031,97927],[],154743155161191920493708641,88,97928⟩),u 56 0xa11785bdf2f30656f60cd0794583d333a45c333b1fffe4778dff9e3⟩
private def x399 : Box := ⟨(70,⟨[47,73,127,283,7927,16381,24481],[1],302234247763329252538227,79,24482⟩),u 95 0x1b5580b81403c0a00e050a2481bf5f53c7dcfe75e7fbe5efefc9c5220738e7fb190093fc6256d46514ea1a6f6c36d45d6da85bb6e2d⟩
private def x400 : Box := ⟨(70,⟨[47,127,283,7927,12241,16381,28031],[],19343091918757342701844103,85,28032⟩),u 54 0x30f0170285003c0a1bc12247b44fb22920cad8e7f96f8464f7772c9f1fff401c0a⟩
private def x401 : Box := ⟨(70,⟨[47,73,7927,12241,16381,71881],[1],302242388668776174440127,79,71882⟩),u 32 0x10d04fdf96c86da605bb61b70f5877dae⟩
private def x402 : Box := ⟨(64,⟨[73,127,18047,24481,262111,1048573,4194271,4486681],[],5444518464002306456235473607553459229437,133,4486682⟩),u 92 0x80a10d18538b7f15e190f738643fbd13ed14ed5d610ff2ed7aee5190ae4076068da5f8da5ee5d0656dcc3a4b6⟩
private def x403 : Box := ⟨(67,⟨[73,127,283,7927,18047,24481,131071,262111,524287],[],42535360686613099015485200654456991883,126,524288⟩),u 92 0x2a708a446386cf4a4f06a9a1b5f7aa686b5be26fdd1f2f9b4115cb82ee2601c0a408cb0972b67dc667f9f4ecb1f98f7cf9ff9⟩
private def x404 : Box := ⟨(67,⟨[73,127,283,7927,8191,24481,131071,288751,524287],[],21267687829207842627172930995352384859,125,524288⟩),u 64 0x4d9b31d775c57ac6435a19d9806597fd4a0cc510966b96eef7ff407c7b23bde2e⟩
private def x405 : Box := ⟨(69,⟨[73,127,283,7927,8191,18047,24481,131071],[],2535319572495945448541595145429,102,131072⟩),u 90 0x98a437291d8f08ff1c87b3def9752997f48c7d00f02be0601c0ac0814239b8db0451dcacb01b8e47e39be00f95cff25b7bffd⟩
private def x406 : Box := ⟨(66,⟨[47,7927,18541,24481,131071,196583,524287,579583],[],340282367978777271946212718643944802429,129,579584⟩),u 78 0x1f0c5561bd2f8ef9ff250c63f3a73fce9fbc4fffe86c6ffb5908f7ffacfcfb723637eb51e2fe86ff3da⟩
private def x407 : Box := ⟨(65,⟨[47,283,7927,24481,131071,524221,524287,2373247],[1],170141297669163861091268441844360516123,128,2373248⟩),u 73 0x10d129ecf3cb3cfcfe40222814f5b6dbbecf8c6ffcd029636c08b6f9a580bfe04783df9d79⟩
private def x408 : Box := ⟨(65,⟨[47,283,18541,24481,131071,524221,524287,1521983],[],85070628785661825912864427691076586067,127,1521984⟩),u 54 0x10f724fc1a90bbce00273031358735bc1aa695d2f70a433e648c7f5ef58c005⟩
private def x409 : Box := ⟨(66,⟨[47,7927,18541,24481,131071,524221,579583],[1],5192303476615836489691176547693587,113,579584⟩),u 76 0xcaa2608ad727dc8d39ff0e279d61bff5b48fbcbe6a9f911c6f3d886ebf7ca82075deda96dafd⟩
private def x410 : Box := ⟨(66,⟨[47,283,7927,18541,24481,131071,524221,524287],[1],1329229448129068381206510818400397569,121,524288⟩),u 64 0xcea8457c38fd79a29eb570b6db761aa640da45f8eed08f8dfb0f246673c6f80781401c0afa169db7d⟩
private def x411 : Box := ⟨(61,⟨[47,7927,262111,1048573,4194271,12534271,607551487,1186985983],[1],2993155354656473835173820454660075613161585161739617,172,1186985984⟩),u 51 0x152be150e6a166dbb5d13aafc31714eceac2dbb51b6d10a6ddada05⟩
private def x412 : Box := ⟨(62,⟨[47,7927,18541,262111,1048573,4194271,12534271,1186985983],[1],91343852526338531334971129862204521184274462131,157,1186985984⟩),u 55 0x27508474df9ffcc993272d36defd651f5b3691524c76b7df6e47b6cd⟩
private def x413 : Box := ⟨(63,⟨[47,7927,18541,262111,579583,1048573,4194271,12534271],[1],44601490528951650650382256754017695086417331,146,12534272⟩),u 93 0x68513c6037fbe903f227f9bfb2d3314a8078143721a32b0d44f6deeb2ced8b2b6dbf0a8b6db6d1b6da01c0ac7d0885abbe67866d⟩
private def x414 : Box := ⟨(59,⟨[47,7927,262111,1048573,4636663,12534271,67108351,303775741,2147483647],[1],200867255625283636168963877658187892159475197543354216268837,198,2147483648⟩),u 56 0x14aa7f78a542d28f377a4effcd691dedd7c538d0794e786db75db6dba⟩
private def x415 : Box := ⟨(60,⟨[47,7927,262111,1048573,4636663,12534271,151887871,536866807],[1],374144420038736986591369923118556435021260241453457,169,536866808⟩),u 45 0x8778a1483e676da8ea9e6f21db6db6da3e75b68dda36d⟩
private def x416 : Box := ⟨(61,⟨[47,7927,262111,1048573,4636663,12534271,67108351,151887871],[1],46768052591955075540470033885859327963100212201801,166,151887872⟩),u 71 0x9d52b46698a15f06650b4ed75fb0e340db6cdb407815250fe149af6db7db403815fd272f2ef7b16e⟩
private def x417 : Box := ⟨(63,⟨[47,7927,18541,131071,262111,1048573,4636663,12534271],[1],11150372885887717726786204600768056783539691,144,12534272⟩),u 76 0x28525289f303dc1f5fb46f256dc94e00e050dcadbf73207135cbf5f7f7772eb0e9df7fa927ae9bad⟩
private def x418 : Box := ⟨(64,⟨[47,7927,18541,24481,262111,579583,1048573,4194271],[1],87112293139287108087259963311396984588141,137,4194272⟩),u 51 0x2601c0a1142001d3538677ac38acbffe8211b51b2f947fd3f0b6⟩
private def x419 : Box := ⟨(65,⟨[47,7927,18541,24481,131071,262111,579583,1048573],[1],2722259809644989688101996902724720020941,132,1048574⟩),u 58 0x50a01e05204b5152b6f1e27b49ed2db7dbaddaa16db6c80702b58de3e9fa311d6e9⟩
private def x420 : Box := ⟨(65,⟨[47,7927,18541,24481,131071,262111,524287,579583,786431],[],356811924342836885834898614132519265867265883,149,786432⟩),u 52 0x138357c8fe409de4a108e83225f730133e7dc9bd7f5ac1fea705f99⟩
private def x421 : Box := ⟨(65,⟨[47,7927,24481,131071,262111,524287,579583,2373247],[1],174224720559344711538351100653974125661493,138,2373248⟩),u 52 0x10c65effdf8a625ae7c99234112cc1c1aa94f6b6dda5b4eaee8ceb6⟩
private def x422 : Box := ⟨(64,⟨[283,7927,18541,24481,262111,770047,1048573,4194271],[1],696898642519730138374963248520406208517041,140,4194272⟩),u 66 0xf87c3fe20ecb46a71f8efe1b93e31c060e22959f8be6c6018a56cbbd004716e99db6⟩
private def x423 : Box := ⟨(65,⟨[283,7927,18541,24481,131071,262111,770047,1048573],[1],21778087771081923167803131449259755069841,135,1048574⟩),u 68 0x13aae71f7232a0d436a16da8268a35226d94cfdb4ef71ecc7b4e91506e5e68dadb7007029e1b6b6d⟩
private def x424 : Box := ⟨(66,⟨[47,7927,18541,24481,131071,262111,524287,579583],[1],1361131202900840197683834745066709981679,131,579584⟩),u 78 0x2850170280781481fe5fd03270e9fceb12bac4b69033fc1be899e30f9cffb1228eb38bbb7897ff80381586ed9⟩
private def x425 : Box := ⟨(67,⟨[47,283,7927,18541,24481,131071,262111,524287],[1],664615991878536423505391346630040779,120,524288⟩),u 92 0x3328078144ea4488db188ff6f4601c0af7814db041a403db5a36dd7ecd8a063d48fed61f1195cff282ba0ae9ef9305d9221bb676⟩
private def x426 : Box := ⟨(64,⟨[7927,18541,24481,131071,579583,770047,1048447,1048573],[1],178406297690522279310056861262447315250275357,148,1048574⟩),u 79 0xcaa114317efbe2575777fd84514d0fcf508d13edb86cdc8dedbec1aa8db6dd7813ccefb7da366b3bed⟩
private def x427 : Box := ⟨(68,⟨[283,7927,8191,18541,24481,131071,288767],[],81130065136486413973436020630999,107,288768⟩),u 71 0x11668c60a8db7bc4c0de238c51ec114c26d933fc8213345b6e510fbbefaf2e32bdec9733a⟩
private def x428 : Box := ⟨(68,⟨[47,283,7927,8191,18541,24481,131071,524287],[1],20769328984579402790926975671553899,115,524288⟩),u 71 0x8452193034d173bdcfc62c57e6e34300e057e7a68b8b68afb475eafffca084e8f5bb74fc88773b86ed⟩
private def x429 : Box := ⟨(68,⟨[47,283,7927,18541,24481,131071,262111],[1],1267656821318355067940634321717,101,262112⟩),u 66 0x10ea93be005c0a01e053c113fdffeffe250cc5adbb6fd9d8038144d00ef73eeeffa215f6fbb6035⟩
private def x430 : Box := ⟨(68,⟨[47,283,7927,18541,24481,131071,196583],[],316913802301602748862089873967,99,196584⟩),u 62 0x12601c0a27a17b97c623af311fbe8d04f4a7bc4da9e4fc38949e7e7e7a8ed18757de⟩
private def x431 : Box := ⟨(69,⟨[47,283,7927,8191,18541,24481,131071],[1],39614426801693352669295587477,96,131072⟩),u 68 0x14a90dff99988ec5ce236cf4a3f32d6640fcfd188cd723fe685380f81405c0a01e054ec003814896977bf5⟩
private def x432 : Box := ⟨(71,⟨[73,127,283,7927,8191,12241,18047],[],9671945492295938042804539,84,18048⟩),u 93 0x2044068d36169e97078f822a6f1d650733fdecc872d764601c0a42239583986eff2e9eff77008bddc0b3783fbbf65f5ae6⟩
private def x433 : Box := ⟨(71,⟨[47,283,7927,8191,12241,18541],[1],151124371416944187926907,78,18542⟩),u 82 0x201d401c0a1204893c58bb9b8ddef0de92281de6a5ef39af3535ffff12f6271e1433bd7dbac7dbb7de7d⟩
private def x434 : Box := ⟨(71,⟨[47,73,127,283,7927,12241,16381],[1],151123296714632301798147,78,16382⟩),u 67 0x56a02e0500f0287fb117fea2efbff3ffce4038144c994e75dadaf0d75b49e4645b6df721b7b6e⟩
private def x435 : Box := ⟨(72,⟨[47,127,283,6121,7927,8191,9343],[1],4836118177626695214463407,83,9344⟩),u 73 0x2001e05142868d489faff7f3a6326b7d2de4038144eaff5b6d46a678b705b3adb44440e4f7cf67e3f9ecce⟩
private def x436 : Box := ⟨(67,⟨[127,283,991,9343,12241,16381,131071,288751,524287],[],340282637624750245127202559705112081327,129,524288⟩),u 72 0x104c902c134f095d33b32b3f08d4f534f0bd2ba959fa3c0f95dcc443e3e368cb895dfea53c7799⟩
private def x437 : Box := ⟨(66,⟨[127,283,991,9343,16381,18047,131071,391711,1048573],[],1361130491439028556352356926308130016371,131,1048574⟩),u 85 0x8460d4244f389d62629cad43b18137a74c56f914ad9ae6def04ad1fc41d96dcbf8d4f4adb000960b4f8fee5⟩
private def x438 : Box := ⟨(68,⟨[127,283,991,9343,16381,18047,131071,391711],[],1298078904796355195444052942721327,111,391712⟩),u 86 0x889c048735fdea7ff3bf1a49d4f01dabd33e317be9e1562fe7c9eb72e157f6cd16c7a64eefbec6280702b8f17f72f9896b79⟩
private def x439 : Box := ⟨(70,⟨[47,127,283,991,9343,16381,24481],[1],4835840409595625389221981,83,24482⟩),u 92 0x33a87e267e092af8b3cf44e0e5b5cce3f9fe71b95b521408adb6943999bbb3b61ba8db46db7ced90d649d5b6d779d6d⟩
private def x440 : Box := ⟨(73,⟨[47,127,283,991,6121,8191,9343],[1],604591032424379331087831,80,9344⟩),u 86 0xcd0f8202bee78d08c05c0a67786c268f8bf5fc8d7b7eca7e267f280f02bfc7fbf900e05617f717fb7781eef13c91dbe⟩
private def x441 : Box := ⟨(74,⟨[47,73,127,283,991,6121,6143],[],1180920188485200031931,71,6144⟩),u 96 0x4009c0a2981f0280b81432e37f7b846a68f7237875ed480119bfba369bc4ff37c03c0a93c6c59dcee33fb000e050a5ee5e529fe695b0bfe5dae6⟩
private def x442 : Box := ⟨(74,⟨[47,73,127,283,6121,7927],[1],4613138464702022247,63,7928⟩),u 73 0x2046502f029215f004e0501f029008ad6111c16cdfbf6a86dad02e0500f02803815f0bfe77d4e9d771d91e6db5b1f7f5a27adb5⟩
private def x443 : Box := ⟨(63,⟨[47,3061,7927,8191,9343,71881,1048573,1572511,33554167],[],89202983212189020893649023256856783610118889,147,33554168⟩),u 88 0x401884463b93be9ba1a5a65d21a68d3f3ff3b8f583c786ad383522c99ffd2b648ae5990372f75cd81624cd1b0d7fff9⟩
private def x444 : Box := ⟨(66,⟨[47,3061,7927,8191,9343,49141,71881,131071,1048573],[],10889045881952920358761456730066422806667,134,1048574⟩),u 61 0x188601c0a26207a6a2b97e195cd62e177e980812b7b84a7b67f13396b535cd3ecb6⟩
private def x445 : Box := ⟨(71,⟨[47,127,283,3061,6143,7927,9343,16381],[],9903771232817395952925039677,94,16382⟩),u 62 0x63f461444ac76b97f74b4c761c3801742403bb7affb4bfba7b9496cbbf7e⟩
private def x446 : Box := ⟨(75,⟨[47,73,127,283,991,3061,6143],[],590556558887959042271,70,6144⟩),u 76 0x7e1880f02801166879762c4aff37f212a72c572e3a4f6df9c472f1c72e366b00702a4772752f293a707ff5a⟩
private def x447 : Box := ⟨(76,⟨[47,73,127,283,991,3061],[1],288404635628174691,59,3062⟩),u 86 0x10fe009c0ac3435998cfffc4c05dcdf367f087ae9175b9e40f814c00b814f001e0521888ed713fe69bebb69fbfa3680702afc7687f74789⟩
private def x448 : Box := ⟨(78,⟨[47,73,127,283,383,991],[1],36085911612411273,56,992⟩),u 81 0x107401f0284802e05084244d8aeddf7036363fd801fdf15e3afbfafe7cc3fcfffc943454e56614cd701e055e803815b6b5⟩
private abbrev G (x : Box) (rs : List Box) :=
  ElevenFastBounds.quickTest ElevenResidual283Memo.table ElevenSortedCatalogue.choices true (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
private def ticket (x : Box) (rs : List (Ticket true)) (ok : G x (rs.map Subtype.val)) : Ticket true :=
  give x rs (useExact ElevenSortedCatalogue.choices_eq_reference
    ((ElevenMemo.test_eq ElevenResidual283Memo.certified _ _ _ _ _ _).symm.trans ((ElevenFastBounds.quickTest_eq _ _ _ _ _ _ _).symm.trans ok)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g0 : ((G x0 [] ∧ (G x1 [x0] ∧ G x2 [])) ∧ (G x3 [] ∧ (G x4 [] ∧ G x5 [x4]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c0 := ticket x0 [] g0.1.1
private def c1 := ticket x1 [c0] g0.1.2.1
private def c2 := ticket x2 [] g0.1.2.2
private def c3 := ticket x3 [] g0.2.1
private def c4 := ticket x4 [] g0.2.2.1
private def c5 := ticket x5 [c4] g0.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g6 : ((G x6 [] ∧ (G x7 [] ∧ G x8 [])) ∧ (G x9 [] ∧ (G x10 [x8,x7] ∧ G x11 [x9]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c6 := ticket x6 [] g6.1.1
private def c7 := ticket x7 [] g6.1.2.1
private def c8 := ticket x8 [] g6.1.2.2
private def c9 := ticket x9 [] g6.2.1
private def c10 := ticket x10 [c8,c7] g6.2.2.1
private def c11 := ticket x11 [c9] g6.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g12 : ((G x12 [] ∧ (G x13 [] ∧ G x14 [])) ∧ (G x15 [x6] ∧ (G x16 [x5] ∧ G x17 [x12,x14,x13,x11,x10,x15]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c12 := ticket x12 [] g12.1.1
private def c13 := ticket x13 [] g12.1.2.1
private def c14 := ticket x14 [] g12.1.2.2
private def c15 := ticket x15 [c6] g12.2.1
private def c16 := ticket x16 [c5] g12.2.2.1
private def c17 := ticket x17 [c12,c14,c13,c11,c10,c15] g12.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g18 : ((G x18 [] ∧ (G x19 [] ∧ G x20 [])) ∧ (G x21 [] ∧ (G x22 [x21] ∧ G x23 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c18 := ticket x18 [] g18.1.1
private def c19 := ticket x19 [] g18.1.2.1
private def c20 := ticket x20 [] g18.1.2.2
private def c21 := ticket x21 [] g18.2.1
private def c22 := ticket x22 [c21] g18.2.2.1
private def c23 := ticket x23 [] g18.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g24 : ((G x24 [] ∧ (G x25 [] ∧ G x26 [])) ∧ (G x27 [] ∧ (G x28 [x24] ∧ G x29 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c24 := ticket x24 [] g24.1.1
private def c25 := ticket x25 [] g24.1.2.1
private def c26 := ticket x26 [] g24.1.2.2
private def c27 := ticket x27 [] g24.2.1
private def c28 := ticket x28 [c24] g24.2.2.1
private def c29 := ticket x29 [] g24.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g30 : ((G x30 [] ∧ (G x31 [] ∧ G x32 [])) ∧ (G x33 [x30,x31,x29] ∧ (G x34 [] ∧ G x35 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c30 := ticket x30 [] g30.1.1
private def c31 := ticket x31 [] g30.1.2.1
private def c32 := ticket x32 [] g30.1.2.2
private def c33 := ticket x33 [c30,c31,c29] g30.2.1
private def c34 := ticket x34 [] g30.2.2.1
private def c35 := ticket x35 [] g30.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g36 : ((G x36 [x32,x35,x34,x33] ∧ (G x37 [] ∧ G x38 [])) ∧ (G x39 [] ∧ (G x40 [x38,x39] ∧ G x41 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c36 := ticket x36 [c32,c35,c34,c33] g36.1.1
private def c37 := ticket x37 [] g36.1.2.1
private def c38 := ticket x38 [] g36.1.2.2
private def c39 := ticket x39 [] g36.2.1
private def c40 := ticket x40 [c38,c39] g36.2.2.1
private def c41 := ticket x41 [] g36.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g42 : ((G x42 [x41] ∧ (G x43 [] ∧ G x44 [x37,x36])) ∧ (G x45 [x25,x27,x26,x28] ∧ (G x46 [x42] ∧ G x47 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c42 := ticket x42 [c41] g42.1.1
private def c43 := ticket x43 [] g42.1.2.1
private def c44 := ticket x44 [c37,c36] g42.1.2.2
private def c45 := ticket x45 [c25,c27,c26,c28] g42.2.1
private def c46 := ticket x46 [c42] g42.2.2.1
private def c47 := ticket x47 [] g42.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g48 : ((G x48 [x47] ∧ (G x49 [] ∧ G x50 [])) ∧ (G x51 [] ∧ (G x52 [x51] ∧ G x53 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c48 := ticket x48 [c47] g48.1.1
private def c49 := ticket x49 [] g48.1.2.1
private def c50 := ticket x50 [] g48.1.2.2
private def c51 := ticket x51 [] g48.2.1
private def c52 := ticket x52 [c51] g48.2.2.1
private def c53 := ticket x53 [] g48.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g54 : ((G x54 [x48,x49,x50] ∧ (G x55 [x53,x52] ∧ G x56 [])) ∧ (G x57 [] ∧ (G x58 [x57] ∧ G x59 [x58]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c54 := ticket x54 [c48,c49,c50] g54.1.1
private def c55 := ticket x55 [c53,c52] g54.1.2.1
private def c56 := ticket x56 [] g54.1.2.2
private def c57 := ticket x57 [] g54.2.1
private def c58 := ticket x58 [c57] g54.2.2.1
private def c59 := ticket x59 [c58] g54.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g60 : ((G x60 [] ∧ (G x61 [] ∧ G x62 [])) ∧ (G x63 [] ∧ (G x64 [x62,x63,x59,x60,x61] ∧ G x65 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c60 := ticket x60 [] g60.1.1
private def c61 := ticket x61 [] g60.1.2.1
private def c62 := ticket x62 [] g60.1.2.2
private def c63 := ticket x63 [] g60.2.1
private def c64 := ticket x64 [c62,c63,c59,c60,c61] g60.2.2.1
private def c65 := ticket x65 [] g60.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g66 : ((G x66 [] ∧ (G x67 [x66,x65,x64] ∧ G x68 [x46,x40,x44,x45,x43])) ∧ (G x69 [x56] ∧ (G x70 [x55,x54] ∧ G x71 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c66 := ticket x66 [] g66.1.1
private def c67 := ticket x67 [c66,c65,c64] g66.1.2.1
private def c68 := ticket x68 [c46,c40,c44,c45,c43] g66.1.2.2
private def c69 := ticket x69 [c56] g66.2.1
private def c70 := ticket x70 [c55,c54] g66.2.2.1
private def c71 := ticket x71 [] g66.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g72 : ((G x72 [] ∧ (G x73 [] ∧ G x74 [x72,x73])) ∧ (G x75 [] ∧ (G x76 [x75] ∧ G x77 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c72 := ticket x72 [] g72.1.1
private def c73 := ticket x73 [] g72.1.2.1
private def c74 := ticket x74 [c72,c73] g72.1.2.2
private def c75 := ticket x75 [] g72.2.1
private def c76 := ticket x76 [c75] g72.2.2.1
private def c77 := ticket x77 [] g72.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g78 : ((G x78 [x77] ∧ (G x79 [] ∧ G x80 [])) ∧ (G x81 [x79,x78,x80] ∧ (G x82 [x74] ∧ G x83 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c78 := ticket x78 [c77] g78.1.1
private def c79 := ticket x79 [] g78.1.2.1
private def c80 := ticket x80 [] g78.1.2.2
private def c81 := ticket x81 [c79,c78,c80] g78.2.1
private def c82 := ticket x82 [c74] g78.2.2.1
private def c83 := ticket x83 [] g78.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g84 : ((G x84 [] ∧ (G x85 [x83] ∧ G x86 [x84,x85])) ∧ (G x87 [x81,x76,x82] ∧ (G x88 [x71] ∧ G x89 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c84 := ticket x84 [] g84.1.1
private def c85 := ticket x85 [c83] g84.1.2.1
private def c86 := ticket x86 [c84,c85] g84.1.2.2
private def c87 := ticket x87 [c81,c76,c82] g84.2.1
private def c88 := ticket x88 [c71] g84.2.2.1
private def c89 := ticket x89 [] g84.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g90 : ((G x90 [x86,x87,x88] ∧ (G x91 [x89] ∧ G x92 [x91,x90])) ∧ (G x93 [] ∧ (G x94 [] ∧ G x95 [x93,x94]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c90 := ticket x90 [c86,c87,c88] g90.1.1
private def c91 := ticket x91 [c89] g90.1.2.1
private def c92 := ticket x92 [c91,c90] g90.1.2.2
private def c93 := ticket x93 [] g90.2.1
private def c94 := ticket x94 [] g90.2.2.1
private def c95 := ticket x95 [c93,c94] g90.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g96 : ((G x96 [x23,x22] ∧ (G x97 [] ∧ G x98 [x97])) ∧ (G x99 [] ∧ (G x100 [] ∧ G x101 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c96 := ticket x96 [c23,c22] g96.1.1
private def c97 := ticket x97 [] g96.1.2.1
private def c98 := ticket x98 [c97] g96.1.2.2
private def c99 := ticket x99 [] g96.2.1
private def c100 := ticket x100 [] g96.2.2.1
private def c101 := ticket x101 [] g96.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g102 : ((G x102 [x101,x100] ∧ (G x103 [x99,x98] ∧ G x104 [])) ∧ (G x105 [] ∧ (G x106 [x104,x102,x103] ∧ G x107 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c102 := ticket x102 [c101,c100] g102.1.1
private def c103 := ticket x103 [c99,c98] g102.1.2.1
private def c104 := ticket x104 [] g102.1.2.2
private def c105 := ticket x105 [] g102.2.1
private def c106 := ticket x106 [c104,c102,c103] g102.2.2.1
private def c107 := ticket x107 [] g102.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g108 : ((G x108 [] ∧ (G x109 [] ∧ G x110 [x107])) ∧ (G x111 [] ∧ (G x112 [] ∧ G x113 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c108 := ticket x108 [] g108.1.1
private def c109 := ticket x109 [] g108.1.2.1
private def c110 := ticket x110 [c107] g108.1.2.2
private def c111 := ticket x111 [] g108.2.1
private def c112 := ticket x112 [] g108.2.2.1
private def c113 := ticket x113 [] g108.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g114 : ((G x114 [] ∧ (G x115 [x108,x109,x110,x112,x111] ∧ G x116 [])) ∧ (G x117 [] ∧ (G x118 [x117] ∧ G x119 [x118]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c114 := ticket x114 [] g114.1.1
private def c115 := ticket x115 [c108,c109,c110,c112,c111] g114.1.2.1
private def c116 := ticket x116 [] g114.1.2.2
private def c117 := ticket x117 [] g114.2.1
private def c118 := ticket x118 [c117] g114.2.2.1
private def c119 := ticket x119 [c118] g114.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g120 : ((G x120 [x116] ∧ (G x121 [] ∧ G x122 [x119,x120])) ∧ (G x123 [x114,x113,x115] ∧ (G x124 [] ∧ G x125 [x124]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c120 := ticket x120 [c116] g120.1.1
private def c121 := ticket x121 [] g120.1.2.1
private def c122 := ticket x122 [c119,c120] g120.1.2.2
private def c123 := ticket x123 [c114,c113,c115] g120.2.1
private def c124 := ticket x124 [] g120.2.2.1
private def c125 := ticket x125 [c124] g120.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g126 : ((G x126 [x125] ∧ (G x127 [] ∧ G x128 [x127,x126,x121,x122,x123])) ∧ (G x129 [] ∧ (G x130 [] ∧ G x131 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c126 := ticket x126 [c125] g126.1.1
private def c127 := ticket x127 [] g126.1.2.1
private def c128 := ticket x128 [c127,c126,c121,c122,c123] g126.1.2.2
private def c129 := ticket x129 [] g126.2.1
private def c130 := ticket x130 [] g126.2.2.1
private def c131 := ticket x131 [] g126.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g132 : ((G x132 [x130,x131] ∧ (G x133 [] ∧ G x134 [])) ∧ (G x135 [x134] ∧ (G x136 [] ∧ G x137 [x136]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c132 := ticket x132 [c130,c131] g132.1.1
private def c133 := ticket x133 [] g132.1.2.1
private def c134 := ticket x134 [] g132.1.2.2
private def c135 := ticket x135 [c134] g132.2.1
private def c136 := ticket x136 [] g132.2.2.1
private def c137 := ticket x137 [c136] g132.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g138 : ((G x138 [] ∧ (G x139 [] ∧ G x140 [])) ∧ (G x141 [] ∧ (G x142 [x139,x138] ∧ G x143 [x135]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c138 := ticket x138 [] g138.1.1
private def c139 := ticket x139 [] g138.1.2.1
private def c140 := ticket x140 [] g138.1.2.2
private def c141 := ticket x141 [] g138.2.1
private def c142 := ticket x142 [c139,c138] g138.2.2.1
private def c143 := ticket x143 [c135] g138.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g144 : ((G x144 [] ∧ (G x145 [x144] ∧ G x146 [])) ∧ (G x147 [] ∧ (G x148 [] ∧ G x149 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c144 := ticket x144 [] g144.1.1
private def c145 := ticket x145 [c144] g144.1.2.1
private def c146 := ticket x146 [] g144.1.2.2
private def c147 := ticket x147 [] g144.2.1
private def c148 := ticket x148 [] g144.2.2.1
private def c149 := ticket x149 [] g144.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g150 : ((G x150 [] ∧ (G x151 [x148,x149] ∧ G x152 [])) ∧ (G x153 [x152] ∧ (G x154 [] ∧ G x155 [x147,x146]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c150 := ticket x150 [] g150.1.1
private def c151 := ticket x151 [c148,c149] g150.1.2.1
private def c152 := ticket x152 [] g150.1.2.2
private def c153 := ticket x153 [c152] g150.2.1
private def c154 := ticket x154 [] g150.2.2.1
private def c155 := ticket x155 [c147,c146] g150.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g156 : ((G x156 [x145] ∧ (G x157 [x150,x151] ∧ G x158 [])) ∧ (G x159 [] ∧ (G x160 [x159] ∧ G x161 [x160]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c156 := ticket x156 [c145] g156.1.1
private def c157 := ticket x157 [c150,c151] g156.1.2.1
private def c158 := ticket x158 [] g156.1.2.2
private def c159 := ticket x159 [] g156.2.1
private def c160 := ticket x160 [c159] g156.2.2.1
private def c161 := ticket x161 [c160] g156.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g162 : ((G x162 [x158] ∧ (G x163 [] ∧ G x164 [])) ∧ (G x165 [] ∧ (G x166 [x165] ∧ G x167 [x166]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c162 := ticket x162 [c158] g162.1.1
private def c163 := ticket x163 [] g162.1.2.1
private def c164 := ticket x164 [] g162.1.2.2
private def c165 := ticket x165 [] g162.2.1
private def c166 := ticket x166 [c165] g162.2.2.1
private def c167 := ticket x167 [c166] g162.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g168 : ((G x168 [] ∧ (G x169 [] ∧ G x170 [])) ∧ (G x171 [x170] ∧ (G x172 [] ∧ G x173 [x168,x169]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c168 := ticket x168 [] g168.1.1
private def c169 := ticket x169 [] g168.1.2.1
private def c170 := ticket x170 [] g168.1.2.2
private def c171 := ticket x171 [c170] g168.2.1
private def c172 := ticket x172 [] g168.2.2.1
private def c173 := ticket x173 [c168,c169] g168.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g174 : ((G x174 [] ∧ (G x175 [] ∧ G x176 [])) ∧ (G x177 [] ∧ (G x178 [x177] ∧ G x179 [x176]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c174 := ticket x174 [] g174.1.1
private def c175 := ticket x175 [] g174.1.2.1
private def c176 := ticket x176 [] g174.1.2.2
private def c177 := ticket x177 [] g174.2.1
private def c178 := ticket x178 [c177] g174.2.2.1
private def c179 := ticket x179 [c176] g174.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g180 : ((G x180 [x178,x179,x174,x175] ∧ (G x181 [x153,x157,x155,x156,x154] ∧ G x182 [x163,x161,x162])) ∧ (G x183 [] ∧ (G x184 [] ∧ G x185 [x184]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c180 := ticket x180 [c178,c179,c174,c175] g180.1.1
private def c181 := ticket x181 [c153,c157,c155,c156,c154] g180.1.2.1
private def c182 := ticket x182 [c163,c161,c162] g180.1.2.2
private def c183 := ticket x183 [] g180.2.1
private def c184 := ticket x184 [] g180.2.2.1
private def c185 := ticket x185 [c184] g180.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g186 : ((G x186 [] ∧ (G x187 [x186] ∧ G x188 [x185])) ∧ (G x189 [] ∧ (G x190 [x189] ∧ G x191 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c186 := ticket x186 [] g186.1.1
private def c187 := ticket x187 [c186] g186.1.2.1
private def c188 := ticket x188 [c185] g186.1.2.2
private def c189 := ticket x189 [] g186.2.1
private def c190 := ticket x190 [c189] g186.2.2.1
private def c191 := ticket x191 [] g186.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g192 : ((G x192 [] ∧ (G x193 [] ∧ G x194 [x191])) ∧ (G x195 [] ∧ (G x196 [] ∧ G x197 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c192 := ticket x192 [] g192.1.1
private def c193 := ticket x193 [] g192.1.2.1
private def c194 := ticket x194 [c191] g192.1.2.2
private def c195 := ticket x195 [] g192.2.1
private def c196 := ticket x196 [] g192.2.2.1
private def c197 := ticket x197 [] g192.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g198 : ((G x198 [x197] ∧ (G x199 [x198,x196] ∧ G x200 [x199])) ∧ (G x201 [x193,x195,x192,x194] ∧ (G x202 [] ∧ G x203 [x190]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c198 := ticket x198 [c197] g198.1.1
private def c199 := ticket x199 [c198,c196] g198.1.2.1
private def c200 := ticket x200 [c199] g198.1.2.2
private def c201 := ticket x201 [c193,c195,c192,c194] g198.2.1
private def c202 := ticket x202 [] g198.2.2.1
private def c203 := ticket x203 [c190] g198.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g204 : ((G x204 [] ∧ (G x205 [] ∧ G x206 [x204])) ∧ (G x207 [x205] ∧ (G x208 [] ∧ G x209 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c204 := ticket x204 [] g204.1.1
private def c205 := ticket x205 [] g204.1.2.1
private def c206 := ticket x206 [c204] g204.1.2.2
private def c207 := ticket x207 [c205] g204.2.1
private def c208 := ticket x208 [] g204.2.2.1
private def c209 := ticket x209 [] g204.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g210 : ((G x210 [x202,x200,x201,x203] ∧ (G x211 [] ∧ G x212 [])) ∧ (G x213 [] ∧ (G x214 [x211] ∧ G x215 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c210 := ticket x210 [c202,c200,c201,c203] g210.1.1
private def c211 := ticket x211 [] g210.1.2.1
private def c212 := ticket x212 [] g210.1.2.2
private def c213 := ticket x213 [] g210.2.1
private def c214 := ticket x214 [c211] g210.2.2.1
private def c215 := ticket x215 [] g210.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g216 : ((G x216 [x212,x214,x213] ∧ (G x217 [] ∧ G x218 [])) ∧ (G x219 [x218] ∧ (G x220 [] ∧ G x221 [x219]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c216 := ticket x216 [c212,c214,c213] g216.1.1
private def c217 := ticket x217 [] g216.1.2.1
private def c218 := ticket x218 [] g216.1.2.2
private def c219 := ticket x219 [c218] g216.2.1
private def c220 := ticket x220 [] g216.2.2.1
private def c221 := ticket x221 [c219] g216.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g222 : ((G x222 [x217,x215,x216] ∧ (G x223 [] ∧ G x224 [])) ∧ (G x225 [] ∧ (G x226 [] ∧ G x227 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c222 := ticket x222 [c217,c215,c216] g222.1.1
private def c223 := ticket x223 [] g222.1.2.1
private def c224 := ticket x224 [] g222.1.2.2
private def c225 := ticket x225 [] g222.2.1
private def c226 := ticket x226 [] g222.2.2.1
private def c227 := ticket x227 [] g222.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g228 : ((G x228 [] ∧ (G x229 [x227] ∧ G x230 [x224])) ∧ (G x231 [x225,x226] ∧ (G x232 [] ∧ G x233 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c228 := ticket x228 [] g228.1.1
private def c229 := ticket x229 [c227] g228.1.2.1
private def c230 := ticket x230 [c224] g228.1.2.2
private def c231 := ticket x231 [c225,c226] g228.2.1
private def c232 := ticket x232 [] g228.2.2.1
private def c233 := ticket x233 [] g228.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g234 : ((G x234 [x233] ∧ (G x235 [] ∧ G x236 [x234])) ∧ (G x237 [] ∧ (G x238 [] ∧ G x239 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c234 := ticket x234 [c233] g234.1.1
private def c235 := ticket x235 [] g234.1.2.1
private def c236 := ticket x236 [c234] g234.1.2.2
private def c237 := ticket x237 [] g234.2.1
private def c238 := ticket x238 [] g234.2.2.1
private def c239 := ticket x239 [] g234.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g240 : ((G x240 [x239] ∧ (G x241 [] ∧ G x242 [])) ∧ (G x243 [x242,x241] ∧ (G x244 [x228,x229,x231,x230] ∧ G x245 [x232]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c240 := ticket x240 [c239] g240.1.1
private def c241 := ticket x241 [] g240.1.2.1
private def c242 := ticket x242 [] g240.1.2.2
private def c243 := ticket x243 [c242,c241] g240.2.1
private def c244 := ticket x244 [c228,c229,c231,c230] g240.2.2.1
private def c245 := ticket x245 [c232] g240.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g246 : ((G x246 [x243,x240,x237,x236,x235,x238] ∧ (G x247 [] ∧ G x248 [x247])) ∧ (G x249 [] ∧ (G x250 [x249] ∧ G x251 [x250]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c246 := ticket x246 [c243,c240,c237,c236,c235,c238] g246.1.1
private def c247 := ticket x247 [] g246.1.2.1
private def c248 := ticket x248 [c247] g246.1.2.2
private def c249 := ticket x249 [] g246.2.1
private def c250 := ticket x250 [c249] g246.2.2.1
private def c251 := ticket x251 [c250] g246.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g252 : ((G x252 [] ∧ (G x253 [x252,x251] ∧ G x254 [])) ∧ (G x255 [x253] ∧ (G x256 [x208,x207,x206,x210,x187,x188,x183,x209] ∧ G x257 [x254,x255]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c252 := ticket x252 [] g252.1.1
private def c253 := ticket x253 [c252,c251] g252.1.2.1
private def c254 := ticket x254 [] g252.1.2.2
private def c255 := ticket x255 [c253] g252.2.1
private def c256 := ticket x256 [c208,c207,c206,c210,c187,c188,c183,c209] g252.2.2.1
private def c257 := ticket x257 [c254,c255] g252.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g258 : ((G x258 [x248,x246,x245,x244] ∧ (G x259 [] ∧ G x260 [])) ∧ (G x261 [] ∧ (G x262 [x259,x260,x261] ∧ G x263 [x180,x171,x172,x173,x167,x164,x182,x181]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c258 := ticket x258 [c248,c246,c245,c244] g258.1.1
private def c259 := ticket x259 [] g258.1.2.1
private def c260 := ticket x260 [] g258.1.2.2
private def c261 := ticket x261 [] g258.2.1
private def c262 := ticket x262 [c259,c260,c261] g258.2.2.1
private def c263 := ticket x263 [c180,c171,c172,c173,c167,c164,c182,c181] g258.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g264 : ((G x264 [x141,x142,x137,x140,x143] ∧ (G x265 [x262] ∧ G x266 [])) ∧ (G x267 [] ∧ (G x268 [x267,x266] ∧ G x269 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c264 := ticket x264 [c141,c142,c137,c140,c143] g264.1.1
private def c265 := ticket x265 [c262] g264.1.2.1
private def c266 := ticket x266 [] g264.1.2.2
private def c267 := ticket x267 [] g264.2.1
private def c268 := ticket x268 [c267,c266] g264.2.2.1
private def c269 := ticket x269 [] g264.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g270 : ((G x270 [] ∧ (G x271 [] ∧ G x272 [x271,x270])) ∧ (G x273 [x272] ∧ (G x274 [] ∧ G x275 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c270 := ticket x270 [] g270.1.1
private def c271 := ticket x271 [] g270.1.2.1
private def c272 := ticket x272 [c271,c270] g270.1.2.2
private def c273 := ticket x273 [c272] g270.2.1
private def c274 := ticket x274 [] g270.2.2.1
private def c275 := ticket x275 [] g270.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g276 : ((G x276 [] ∧ (G x277 [] ∧ G x278 [x275])) ∧ (G x279 [x276,x278,x277] ∧ (G x280 [] ∧ G x281 [x280]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c276 := ticket x276 [] g276.1.1
private def c277 := ticket x277 [] g276.1.2.1
private def c278 := ticket x278 [c275] g276.1.2.2
private def c279 := ticket x279 [c276,c278,c277] g276.2.1
private def c280 := ticket x280 [] g276.2.2.1
private def c281 := ticket x281 [c280] g276.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g282 : ((G x282 [x279] ∧ (G x283 [x133,x132] ∧ G x284 [x273,x269,x268,x274])) ∧ (G x285 [x265,x257,x258,x223,x220,x221,x222,x256,x263,x264] ∧ (G x286 [] ∧ G x287 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c282 := ticket x282 [c279] g282.1.1
private def c283 := ticket x283 [c133,c132] g282.1.2.1
private def c284 := ticket x284 [c273,c269,c268,c274] g282.1.2.2
private def c285 := ticket x285 [c265,c257,c258,c223,c220,c221,c222,c256,c263,c264] g282.2.1
private def c286 := ticket x286 [] g282.2.2.1
private def c287 := ticket x287 [] g282.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g288 : ((G x288 [x287] ∧ (G x289 [] ∧ G x290 [x288])) ∧ (G x291 [x286] ∧ (G x292 [x289,x290] ∧ G x293 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c288 := ticket x288 [c287] g288.1.1
private def c289 := ticket x289 [] g288.1.2.1
private def c290 := ticket x290 [c288] g288.1.2.2
private def c291 := ticket x291 [c286] g288.2.1
private def c292 := ticket x292 [c289,c290] g288.2.2.1
private def c293 := ticket x293 [] g288.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g294 : ((G x294 [] ∧ (G x295 [x294] ∧ G x296 [x295])) ∧ (G x297 [] ∧ (G x298 [x297,x296] ∧ G x299 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c294 := ticket x294 [] g294.1.1
private def c295 := ticket x295 [c294] g294.1.2.1
private def c296 := ticket x296 [c295] g294.1.2.2
private def c297 := ticket x297 [] g294.2.1
private def c298 := ticket x298 [c297,c296] g294.2.2.1
private def c299 := ticket x299 [] g294.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g300 : ((G x300 [x299] ∧ (G x301 [] ∧ G x302 [x301,x300])) ∧ (G x303 [x281,x282,x284,x285,x283] ∧ (G x304 [x302,x298,x293,x292,x291,x303] ∧ G x305 [x95,x92,x67,x69,x70,x68,x96]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c300 := ticket x300 [c299] g300.1.1
private def c301 := ticket x301 [] g300.1.2.1
private def c302 := ticket x302 [c301,c300] g300.1.2.2
private def c303 := ticket x303 [c281,c282,c284,c285,c283] g300.2.1
private def c304 := ticket x304 [c302,c298,c293,c292,c291,c303] g300.2.2.1
private def c305 := ticket x305 [c95,c92,c67,c69,c70,c68,c96] g300.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g306 : ((G x306 [x128,x105,x106] ∧ (G x307 [x129] ∧ G x308 [x19,x18,x20])) ∧ (G x309 [] ∧ (G x310 [x304,x307,x306,x305] ∧ G x311 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c306 := ticket x306 [c128,c105,c106] g306.1.1
private def c307 := ticket x307 [c129] g306.1.2.1
private def c308 := ticket x308 [c19,c18,c20] g306.1.2.2
private def c309 := ticket x309 [] g306.2.1
private def c310 := ticket x310 [c304,c307,c306,c305] g306.2.2.1
private def c311 := ticket x311 [] g306.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g312 : ((G x312 [x311] ∧ (G x313 [x17,x16] ∧ G x314 [])) ∧ (G x315 [] ∧ (G x316 [] ∧ G x317 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c312 := ticket x312 [c311] g312.1.1
private def c313 := ticket x313 [c17,c16] g312.1.2.1
private def c314 := ticket x314 [] g312.1.2.2
private def c315 := ticket x315 [] g312.2.1
private def c316 := ticket x316 [] g312.2.2.1
private def c317 := ticket x317 [] g312.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g318 : ((G x318 [] ∧ (G x319 [] ∧ G x320 [x319,x318])) ∧ (G x321 [] ∧ (G x322 [] ∧ G x323 [x317]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c318 := ticket x318 [] g318.1.1
private def c319 := ticket x319 [] g318.1.2.1
private def c320 := ticket x320 [c319,c318] g318.1.2.2
private def c321 := ticket x321 [] g318.2.1
private def c322 := ticket x322 [] g318.2.2.1
private def c323 := ticket x323 [c317] g318.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g324 : ((G x324 [] ∧ (G x325 [x324] ∧ G x326 [x322,x320,x321,x323])) ∧ (G x327 [] ∧ (G x328 [x325] ∧ G x329 [x316,x315]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c324 := ticket x324 [] g324.1.1
private def c325 := ticket x325 [c324] g324.1.2.1
private def c326 := ticket x326 [c322,c320,c321,c323] g324.1.2.2
private def c327 := ticket x327 [] g324.2.1
private def c328 := ticket x328 [c325] g324.2.2.1
private def c329 := ticket x329 [c316,c315] g324.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g330 : ((G x330 [] ∧ (G x331 [] ∧ G x332 [])) ∧ (G x333 [x332,x331] ∧ (G x334 [] ∧ G x335 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c330 := ticket x330 [] g330.1.1
private def c331 := ticket x331 [] g330.1.2.1
private def c332 := ticket x332 [] g330.1.2.2
private def c333 := ticket x333 [c332,c331] g330.2.1
private def c334 := ticket x334 [] g330.2.2.1
private def c335 := ticket x335 [] g330.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g336 : ((G x336 [] ∧ (G x337 [] ∧ G x338 [x334])) ∧ (G x339 [x335,x336] ∧ (G x340 [x337,x339,x338] ∧ G x341 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c336 := ticket x336 [] g336.1.1
private def c337 := ticket x337 [] g336.1.2.1
private def c338 := ticket x338 [c334] g336.1.2.2
private def c339 := ticket x339 [c335,c336] g336.2.1
private def c340 := ticket x340 [c337,c339,c338] g336.2.2.1
private def c341 := ticket x341 [] g336.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g342 : ((G x342 [x340] ∧ (G x343 [] ∧ G x344 [])) ∧ (G x345 [x344,x342,x343,x341,x333] ∧ (G x346 [x345] ∧ G x347 [x327,x328,x326,x329,x330]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c342 := ticket x342 [c340] g342.1.1
private def c343 := ticket x343 [] g342.1.2.1
private def c344 := ticket x344 [] g342.1.2.2
private def c345 := ticket x345 [c344,c342,c343,c341,c333] g342.2.1
private def c346 := ticket x346 [c345] g342.2.2.1
private def c347 := ticket x347 [c327,c328,c326,c329,c330] g342.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g348 : ((G x348 [] ∧ (G x349 [] ∧ G x350 [])) ∧ (G x351 [] ∧ (G x352 [] ∧ G x353 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c348 := ticket x348 [] g348.1.1
private def c349 := ticket x349 [] g348.1.2.1
private def c350 := ticket x350 [] g348.1.2.2
private def c351 := ticket x351 [] g348.2.1
private def c352 := ticket x352 [] g348.2.2.1
private def c353 := ticket x353 [] g348.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g354 : ((G x354 [] ∧ (G x355 [] ∧ G x356 [x352,x350,x351])) ∧ (G x357 [] ∧ (G x358 [] ∧ G x359 [x355,x353,x358,x356,x354,x357]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c354 := ticket x354 [] g354.1.1
private def c355 := ticket x355 [] g354.1.2.1
private def c356 := ticket x356 [c352,c350,c351] g354.1.2.2
private def c357 := ticket x357 [] g354.2.1
private def c358 := ticket x358 [] g354.2.2.1
private def c359 := ticket x359 [c355,c353,c358,c356,c354,c357] g354.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g360 : ((G x360 [] ∧ (G x361 [] ∧ G x362 [x361,x360])) ∧ (G x363 [x359] ∧ (G x364 [] ∧ G x365 [x364]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c360 := ticket x360 [] g360.1.1
private def c361 := ticket x361 [] g360.1.2.1
private def c362 := ticket x362 [c361,c360] g360.1.2.2
private def c363 := ticket x363 [c359] g360.2.1
private def c364 := ticket x364 [] g360.2.2.1
private def c365 := ticket x365 [c364] g360.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g366 : ((G x366 [x365] ∧ (G x367 [] ∧ G x368 [])) ∧ (G x369 [] ∧ (G x370 [] ∧ G x371 [x362,x363]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c366 := ticket x366 [c365] g366.1.1
private def c367 := ticket x367 [] g366.1.2.1
private def c368 := ticket x368 [] g366.1.2.2
private def c369 := ticket x369 [] g366.2.1
private def c370 := ticket x370 [] g366.2.2.1
private def c371 := ticket x371 [c362,c363] g366.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g372 : ((G x372 [] ∧ (G x373 [x370] ∧ G x374 [x368,x366,x369,x367])) ∧ (G x375 [] ∧ (G x376 [] ∧ G x377 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c372 := ticket x372 [] g372.1.1
private def c373 := ticket x373 [c370] g372.1.2.1
private def c374 := ticket x374 [c368,c366,c369,c367] g372.1.2.2
private def c375 := ticket x375 [] g372.2.1
private def c376 := ticket x376 [] g372.2.2.1
private def c377 := ticket x377 [] g372.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g378 : ((G x378 [] ∧ (G x379 [] ∧ G x380 [x372,x373,x374,x371])) ∧ (G x381 [x375] ∧ (G x382 [x376,x377,x378] ∧ G x383 [x379]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c378 := ticket x378 [] g378.1.1
private def c379 := ticket x379 [] g378.1.2.1
private def c380 := ticket x380 [c372,c373,c374,c371] g378.1.2.2
private def c381 := ticket x381 [c375] g378.2.1
private def c382 := ticket x382 [c376,c377,c378] g378.2.2.1
private def c383 := ticket x383 [c379] g378.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g384 : ((G x384 [] ∧ (G x385 [] ∧ G x386 [x385])) ∧ (G x387 [] ∧ (G x388 [x384,x383,x382,x381,x380] ∧ G x389 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c384 := ticket x384 [] g384.1.1
private def c385 := ticket x385 [] g384.1.2.1
private def c386 := ticket x386 [c385] g384.1.2.2
private def c387 := ticket x387 [] g384.2.1
private def c388 := ticket x388 [c384,c383,c382,c381,c380] g384.2.2.1
private def c389 := ticket x389 [] g384.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g390 : ((G x390 [x387,x386] ∧ (G x391 [] ∧ G x392 [x391])) ∧ (G x393 [] ∧ (G x394 [x392] ∧ G x395 [x394,x393]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c390 := ticket x390 [c387,c386] g390.1.1
private def c391 := ticket x391 [] g390.1.2.1
private def c392 := ticket x392 [c391] g390.1.2.2
private def c393 := ticket x393 [] g390.2.1
private def c394 := ticket x394 [c392] g390.2.2.1
private def c395 := ticket x395 [c394,c393] g390.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g396 : ((G x396 [] ∧ (G x397 [x396] ∧ G x398 [])) ∧ (G x399 [x390,x389,x388] ∧ (G x400 [x397,x395,x398] ∧ G x401 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c396 := ticket x396 [] g396.1.1
private def c397 := ticket x397 [c396] g396.1.2.1
private def c398 := ticket x398 [] g396.1.2.2
private def c399 := ticket x399 [c390,c389,c388] g396.2.1
private def c400 := ticket x400 [c397,c395,c398] g396.2.2.1
private def c401 := ticket x401 [] g396.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g402 : ((G x402 [] ∧ (G x403 [x402] ∧ G x404 [])) ∧ (G x405 [x404,x403] ∧ (G x406 [] ∧ G x407 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c402 := ticket x402 [] g402.1.1
private def c403 := ticket x403 [c402] g402.1.2.1
private def c404 := ticket x404 [] g402.1.2.2
private def c405 := ticket x405 [c404,c403] g402.2.1
private def c406 := ticket x406 [] g402.2.2.1
private def c407 := ticket x407 [] g402.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g408 : ((G x408 [] ∧ (G x409 [] ∧ G x410 [x407,x408])) ∧ (G x411 [] ∧ (G x412 [] ∧ G x413 [x412,x411]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c408 := ticket x408 [] g408.1.1
private def c409 := ticket x409 [] g408.1.2.1
private def c410 := ticket x410 [c407,c408] g408.1.2.2
private def c411 := ticket x411 [] g408.2.1
private def c412 := ticket x412 [] g408.2.2.1
private def c413 := ticket x413 [c412,c411] g408.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g414 : ((G x414 [] ∧ (G x415 [] ∧ G x416 [x415,x414])) ∧ (G x417 [x416] ∧ (G x418 [x413] ∧ G x419 [x417,x418]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c414 := ticket x414 [] g414.1.1
private def c415 := ticket x415 [] g414.1.2.1
private def c416 := ticket x416 [c415,c414] g414.1.2.2
private def c417 := ticket x417 [c416] g414.2.1
private def c418 := ticket x418 [c413] g414.2.2.1
private def c419 := ticket x419 [c417,c418] g414.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g420 : ((G x420 [] ∧ (G x421 [] ∧ G x422 [])) ∧ (G x423 [x422] ∧ (G x424 [x421,x419,x420] ∧ G x425 [x423,x424]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c420 := ticket x420 [] g420.1.1
private def c421 := ticket x421 [] g420.1.2.1
private def c422 := ticket x422 [] g420.1.2.2
private def c423 := ticket x423 [c422] g420.2.1
private def c424 := ticket x424 [c421,c419,c420] g420.2.2.1
private def c425 := ticket x425 [c423,c424] g420.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g426 : ((G x426 [] ∧ (G x427 [] ∧ G x428 [x426])) ∧ (G x429 [x425,x409,x410] ∧ (G x430 [x406] ∧ G x431 [x428,x427,x429,x430]))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c426 := ticket x426 [] g426.1.1
private def c427 := ticket x427 [] g426.1.2.1
private def c428 := ticket x428 [c426] g426.1.2.2
private def c429 := ticket x429 [c425,c409,c410] g426.2.1
private def c430 := ticket x430 [c406] g426.2.2.1
private def c431 := ticket x431 [c428,c427,c429,c430] g426.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g432 : ((G x432 [x405] ∧ (G x433 [x431] ∧ G x434 [x401,x400,x399])) ∧ (G x435 [x346,x347] ∧ (G x436 [] ∧ G x437 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c432 := ticket x432 [c405] g432.1.1
private def c433 := ticket x433 [c431] g432.1.2.1
private def c434 := ticket x434 [c401,c400,c399] g432.1.2.2
private def c435 := ticket x435 [c346,c347] g432.2.1
private def c436 := ticket x436 [] g432.2.2.1
private def c437 := ticket x437 [] g432.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g438 : ((G x438 [x437] ∧ (G x439 [] ∧ G x440 [x439,x438,x436])) ∧ (G x441 [x312,x309,x310,x308,x313] ∧ (G x442 [x433,x432,x434,x348,x349,x435] ∧ G x443 []))) := ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c438 := ticket x438 [c437] g438.1.1
private def c439 := ticket x439 [] g438.1.2.1
private def c440 := ticket x440 [c439,c438,c436] g438.1.2.2
private def c441 := ticket x441 [c312,c309,c310,c308,c313] g438.2.1
private def c442 := ticket x442 [c433,c432,c434,c348,c349,c435] g438.2.2.1
private def c443 := ticket x443 [] g438.2.2.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem g444 : ((G x444 [x443] ∧ G x445 []) ∧ (G x446 [x444,x445] ∧ (G x447 [x446,x440,x442,x314,x441] ∧ G x448 [x447,x3,x1,x2]))) := ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def c444 := ticket x444 [c443] g444.1.1
private def c445 := ticket x445 [] g444.1.2
private def c446 := ticket x446 [c444,c445] g444.2.1
private def c447 := ticket x447 [c446,c440,c442,c314,c441] g444.2.2.1
private def c448 := ticket x448 [c447,c3,c1,c2] g444.2.2.2
theorem doublet : Closed true (78,⟨[47,73,127,283,383,991],[1],36085911612411273,56,992⟩) := c448.property
end OMA.ElevenResidual283Trees

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R2.H3 :=
  OMA.ElevenTail991.registered OMA.ElevenResidual283Trees.doublet
