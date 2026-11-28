import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-! Kernel-checked refinements of the exponent-eleven unitary-perfect-number balance.

The 37-absent branch cannot concentrate all four remaining factors of three in one
successor. If they split into two recipients of valuation two, the support includes
61, 127 and a supplier of 127 at least 15493. The bounds use the finite prime-path
method of @studer and MatriX-'s certificate arithmetic (PR #42675), the nine-prime
normalization in PR #41536, and the retained six-prime reduction of @studer.
Theorems `ElevenFour.no_concentrated_four` and `ElevenTwoNo127.supplier_15493`
state the two conclusions with their exact normalized-root hypotheses. -/


/- Generic finite certificate checker adapted from MatriX- (PR #42675). -/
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
private theorem list_prod_pos (l : List Nat) (hp : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    exact Nat.mul_pos (hp c (by simp)).pos (ih (fun d hd => hp d (by simp [hd])))
private theorem list_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc := hp c (by simp)
    have hcs : ∀ d ∈ cs, d.Prime := fun d hd => hp d (by simp [hd])
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (list_prod_pos cs hcs).ne',
      Finsupp.add_apply, ih hnd hcs, hc.factorization, Finsupp.single_apply]
    by_cases he : q=c
    · subst q
      simp [hnot]
    · simp [he,Ne.symm he]
private theorem form_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k*3^j*l.prod).factorization q =
      (if q=2 then k else 0)+(if q=3 then j else 0)+(if q∈l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (3:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (list_prod_pos l hp).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    list_factorization l hn hp]
  simp only [Finsupp.single_apply]
  by_cases hq2 : q=2 <;> by_cases hq3 : q=3 <;> simp_all [eq_comm]
theorem divisor_form {n K b : Nat} {slots : List Nat}
    (hn : n ≠ 0) (heven : 2 ∣ n) (hnd : slots.Nodup)
    (hp : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (hdvd : n ∣ 2^K*3^b*slots.prod) :
    ∃ k j : Nat, 1 ≤ k ∧ k ≤ K ∧ j ≤ b ∧
      n = 2^k*3^j*(slots.filter (fun c => decide (c ∣ n))).prod := by
  classical
  let k := n.factorization 2
  let j := n.factorization 3
  let C := slots.filter (fun c => decide (c ∣ n))
  have hpr : ∀ c ∈ slots, c.Prime := fun c hc => (hp c hc).1
  have hCpr : ∀ c ∈ C, c.Prime := fun c hc => hpr c (List.mem_filter.mp hc).1
  have hCnd : C.Nodup := List.Nodup.filter _ hnd
  have hM : 2^K*3^b*slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos slots hpr).ne'
  have hD := (Nat.factorization_prime_le_iff_dvd hn hM).mpr hdvd
  have hbound (q : Nat) (hq : q.Prime) :
      n.factorization q ≤ (if q=2 then K else 0)+(if q=3 then b else 0)+
        (if q∈slots then 1 else 0) := by
    have h := hD q hq
    rwa [form_factorization slots hnd hpr] at h
  have h2 : 2 ∉ slots := fun hc => by have := (hp 2 hc).2; omega
  have h3 : 3 ∉ slots := fun hc => by have := (hp 3 hc).2; omega
  have hC2 : 2 ∉ C := fun hc => h2 (List.mem_filter.mp hc).1
  have hC3 : 3 ∉ C := fun hc => h3 (List.mem_filter.mp hc).1
  have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven
  have hkK : k ≤ K := by simpa [k,h2] using hbound 2 Nat.prime_two
  have hjb : j ≤ b := by simpa [j,h3] using hbound 3 Nat.prime_three
  refine ⟨k,j,hk,hkK,hjb,?_⟩
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (by positivity) (list_prod_pos C hCpr).ne')
  intro q
  rw [form_factorization C hCnd hCpr]
  by_cases hq2 : q=2
  · subst q
    simp [k,hC2]
  · by_cases hq3 : q=3
    · subst q
      simp [j,hC3]
    · simp only [if_neg hq2,if_neg hq3,zero_add]
      by_cases hq : q.Prime
      · have hb := hbound q hq
        simp only [if_neg hq2,if_neg hq3,zero_add] at hb
        by_cases hqn : q ∣ n
        · have hl := (hq.dvd_iff_one_le_factorization hn).mp hqn
          have hmem : q ∈ slots := by
            by_contra hnot
            rw [if_neg hnot] at hb
            omega
          have hmC : q ∈ C := List.mem_filter.mpr ⟨hmem,decide_eq_true_eq.mpr hqn⟩
          rw [if_pos hmC]
          rw [if_pos hmem] at hb
          omega
        · have hnot : q ∉ C := fun hm => hqn (decide_eq_true_eq.mp (List.mem_filter.mp hm).2)
          rw [if_neg hnot,Nat.factorization_eq_zero_of_not_dvd hqn]
      · have hnot : q ∉ C := fun hc => hq (hCpr q hc)
        rw [if_neg hnot,Nat.factorization_eq_zero_of_not_prime _ hq]
theorem candidate_of_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (heven : 2 ∣ p+1) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*3^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  obtain ⟨k,j,hk,hkK,hj,hf⟩ := divisor_form (by omega : p+1 ≠ 0) heven hnd hs hdvd
  exact candidate_of_form (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hk hkK hj hlo hhi hf
theorem candidate_of_prime_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*3^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact candidate_of_dvd hnd hs (Nat.dvd_of_mod_eq_zero (by omega)) hlo hhi hdvd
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
def autoReject (fuel p : Nat) : Bool :=
  trialReject p || fermatBases.any (fermatReject fuel p)
theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha
theorem autoReject_sound {fuel p : Nat} (h : autoReject fuel p = true) : ¬ p.Prime := by
  unfold autoReject at h
  rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp h with h | h
  · exact trialReject_sound h
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
    exact fermatReject_sound ha
structure Witness where
  p : Nat
  fermat : Bool
  a : Nat
  deriving DecidableEq, Repr
def witnessOK (fuel p : Nat) (w : Witness) : Bool :=
  (p == w.p) && (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a)
theorem witnessOK_sound {fuel p : Nat} {w : Witness} (h : witnessOK fuel p w = true) :
    ¬ p.Prime := by
  unfold witnessOK at h
  have hr := ((Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h).2
  change (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a) = true at hr
  split at hr
  · exact fermatReject_sound hr
  · exact divisorReject_sound hr
def lookupReject (fuel : Nat) (lookup : Nat → Option Witness) (p : Nat) : Bool :=
  match lookup p with
  | none => false
  | some w => witnessOK fuel p w
theorem lookupReject_sound {fuel p : Nat} {lookup : Nat → Option Witness}
    (h : lookupReject fuel lookup p = true) : ¬ p.Prime := by
  unfold lookupReject at h
  cases he : lookup p with
  | none => simp [he] at h
  | some w =>
    rw [he] at h
    exact witnessOK_sound h
def cover (ps : List Nat) (skip reject : Nat → Bool) (edges : List Nat) : Bool :=
  ps.all fun p => edges.contains p || skip p || reject p
theorem cover_sound {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps)
    (hskip : skip p = false) (hreject : reject p = false) : p ∈ edges := by
  unfold cover at hcheck
  have h := (List.all_eq_true.mp hcheck) p hp
  simpa [hskip,hreject] using h
theorem cover_prime {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps) (hpr : p.Prime)
    (hskip : skip p = false) (hr : ∀ q, reject q = true → ¬ q.Prime) :
    p ∈ edges := by
  cases hb : reject p with
  | false => exact cover_sound hcheck hp hskip hb
  | true => exact False.elim (hr p hb hpr)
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
structure Cfg where
  lower : Frac
  upper : Frac
  K : Nat
  fixed : List Nat
  lowerDen : 0 < lower.d
  upperDen : 0 < upper.d
def ltL (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.lower.d < cfg.lower.n*a.d)
def ltU (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.upper.d < cfg.upper.n*a.d)
structure St where
  last : Nat
  slots : List Nat
  b : Nat
  w : Frac
  deriving DecidableEq, Repr
structure Edge where
  p : Nat
  k : Nat
  j : Nat
  consumed : List Nat
  deriving DecidableEq, Repr
def init (cfg : Cfg) : St :=
  ⟨3,[],3,cfg.fixed.foldl (fun acc p => acc.mul (aWeight p)) ⟨1,1⟩⟩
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
def cap (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c => acc.mul (bWeight (max (x+1) (2*c-1))))
    ((s.w.mul (mt x)).mul ((bWeight (x+1)).pow s.b))
def next (s : St) (e : Edge) : St :=
  let slots := s.slots.filter (fun c => !(e.consumed.contains c))
  ⟨e.p, slots ++ [e.p], s.b-e.j, s.w.mul (aWeight e.p)⟩
def cand (cfg : Cfg) (s : St) (lo hi : Nat) : List Nat :=
  Core243Event.candidates cfg.K s.b lo hi s.slots
def skip (cfg : Cfg) (s : St) (p : Nat) : Bool :=
  cfg.fixed.contains p || !(ltU cfg (s.w.mul (aWeight p)))
def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p+1 = 2^e.k * 3^e.j * e.consumed.prod)
def checkPrune (cfg : Cfg) (s : St) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n) &&
  ltL cfg s.w && ltL cfg (cap s s.last)
def checkBranch (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi) &&
  Core243Event.cover (cand cfg s lo hi) (skip cfg s)
    (Core243Event.autoReject cfg.K) (es.map Edge.p) && es.all (shape s)
structure Rules (cfg : Cfg) (V : St → Prop) : Prop where
  prune : ∀ s, checkPrune cfg s = true → ¬ V s
  branch : ∀ s lo hi es, checkBranch cfg s lo hi es = true →
    (∀ e ∈ es, ¬ V (next s e)) → ¬ V s
structure Valid (cfg : Cfg) (s : St) (T : Finset Nat) : Prop where
  last_ge : 3 ≤ s.last
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 5 ≤ q ∧ q ≤ s.last
  future_prime : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ s.last < p
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 →
    c ∈ s.slots.toFinset ∪ T
  unique_supply : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
    c ∣ p+1 → c ∣ p'+1 → p = p'
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
    ¬ c*c ∣ p+1
  excluded : ∀ p ∈ T, p ∉ cfg.fixed
  budget : ¬ 3^(s.b+1) ∣ ∏ p ∈ T, (p+1)
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : cfg.lower.val ≤ s.w.val * ∏ p ∈ T, (1+1/(p:ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1+1/(p:ℚ)) < cfg.upper.val
def Viable (cfg : Cfg) (s : St) : Prop := ∃ T : Finset Nat, Valid cfg s T
variable {cfg : Cfg}
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
theorem budget_kernel3 {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 3 ^ (e + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False := by
  have h1 : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    have := mul_dvd_mul_left (2 ^ m + 1) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
    exact this.trans ⟨1 + 3 ^ e, by ring⟩
  have h2 := h.trans h1
  rw [E, pow_succ] at h2
  have e1 : 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p = 3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h2
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)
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
private theorem aw_anti {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    AW q ≤ AW p := by
  unfold AW
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' : (0 : ℚ) < q := by linarith
  exact add_le_add_right (one_div_le_one_div_of_le hp' hpq') _
private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]
private theorem val_pow (a : Frac) (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp [Frac.pow, Frac.val, div_pow]
private theorem val_a {p : Nat} (hp : 0 < p) : (aWeight p).val = AW p := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight, Frac.val, AW, Nat.cast_add, Nat.cast_one]
  field_simp
private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]
private theorem val_pos {a : Frac} (hn : 0 < a.n) (hd : 0 < a.d) :
    0 < a.val := by
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
private theorem ltL_iff {a : Frac} (hd : 0 < a.d) :
    ltL cfg a = true ↔ a.val < cfg.lower.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hL : (0:ℚ) < cfg.lower.d := by exact_mod_cast cfg.lowerDen
  rw [ltL,decide_eq_true_eq]
  change (a.n*cfg.lower.d < cfg.lower.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.lower.n:ℚ)/cfg.lower.d
  rw [div_lt_div_iff₀ hd' hL]
  constructor <;> intro h <;> exact_mod_cast h
private theorem ltU_iff {a : Frac} (hd : 0 < a.d) :
    ltU cfg a = true ↔ a.val < cfg.upper.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hU : (0:ℚ) < cfg.upper.d := by exact_mod_cast cfg.upperDen
  rw [ltU,decide_eq_true_eq]
  change (a.n*cfg.upper.d < cfg.upper.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.upper.n:ℚ)/cfg.upper.d
  rw [div_lt_div_iff₀ hd' hU]
  constructor <;> intro h <;> exact_mod_cast h
private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]
private theorem fold_den (l : List Nat) (f : Nat → Frac) (a : Frac)
    (ha : 0 < a.d) (hf : ∀ p ∈ l, 0 < (f p).d) :
    0 < (l.foldl (fun acc p => acc.mul (f p)) a).d := by
  induction l generalizing a with
  | nil => exact ha
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.mul_pos ha (hf p (by simp))
    · intro q hq
      exact hf q (by simp [hq])
private theorem mt_den (x : Nat) : 0 < (mt x).d := by
  unfold mt
  apply fold_den
  · decide
  · intro p hp
    have hp2 := mValues_ge p hp
    split
    · change 0 < p-1
      omega
    · decide
private theorem cap_den {s : St} {x : Nat} (hx : 3 ≤ x) (hd : 0 < s.w.d) :
    0 < (cap s x).d := by
  unfold cap
  apply fold_den
  · change 0 < (s.w.d * (mt x).d) * (x+1-1)^s.b
    exact Nat.mul_pos (Nat.mul_pos hd (mt_den x)) (pow_pos (by omega) _)
  · intro p hp
    change 0 < max (x+1) (2*p-1)-1
    have := le_max_left (x+1) (2*p-1)
    omega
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
  norm_num <;> ring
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
private theorem cap_val {s : St} {x : Nat} (hx : 3 ≤ x) (hn : s.slots.Nodup) :
    (cap s x).val = s.w.val * (mt x).val * BW (x+1)^s.b *
      ∏ c ∈ s.slots.toFinset, BW (max (x+1) (2*c-1)) := by
  unfold cap
  rw [fold_val, val_mul, val_mul, val_pow, val_b (by omega)]
  rw [List.prod_toFinset _ hn]
  have hmap : s.slots.map (fun p => (bWeight (max (x+1) (2*p-1))).val) =
      s.slots.map (fun p => BW (max (x+1) (2*p-1))) := by
    apply List.map_congr_left
    intro p hp
    exact val_b (by have := le_max_left (x+1) (2*p-1); omega)
  rw [hmap]
private theorem weight_prod_ge (T : Finset Nat) : 1 ≤ ∏ p ∈ T, AW p := by
  exact Finset.one_le_prod (fun p hp => aw_ge p)
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 3 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_three.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
private theorem budget_card {s : St} {T R : Finset Nat} (h : Valid cfg s T)
    (hR : R ⊆ T) (h3 : ∀ p ∈ R, 3 ∣ p+1) : R.card ≤ s.b := by
  calc
    R.card = ∑ p ∈ R, (1 : Nat) := by simp
    _ ≤ ∑ p ∈ R, (p+1).factorization 3 :=
      Finset.sum_le_sum (fun p hp => one_le_fact3 (by omega) (h3 p hp))
    _ ≤ ∑ p ∈ T, (p+1).factorization 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Nat.zero_le _)
    _ ≤ s.b := budget_sum h
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega
theorem sharp_sound {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {x : Nat} (hx : s.last ≤ x) (hTx : ∀ p ∈ T, x < p) :
    s.w.val * (∏ p ∈ T, AW p) ≤ (cap s x).val := by
  classical
  have hx3 : 3 ≤ x := h.last_ge.trans hx
  let O := s.slots.toFinset
  have hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p ∧ p ≤ x := by
    intro p hp
    have h' := h.slots_prime p (List.mem_toFinset.mp hp)
    exact ⟨h'.1,h'.2.1,h'.2.2.trans hx⟩
  have hdis : Disjoint O T := Finset.disjoint_left.mpr (fun p hp hpt =>
    (not_lt_of_ge (hO p hp).2.2) (hTx p hpt))
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2.1
    · exact (h.future_prime p hp).2.1
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact h.children p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
      rw [if_pos ho]
      have hb := bw_ge (p := max (x+1) (2*p-1)) (by have := le_max_left (x+1) (2*p-1); omega)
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
      exact child_lt (h.future_prime p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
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
      exact h.unique_supply p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (h.future_prime p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (max (x+1) (2*g p-1)) from if_pos hco]
        have hmax : max (x+1) (2*g p-1) ≤ p := max_le (by have := hTx p ht; omega) (by omega)
        exact mul_le_mul_of_nonneg_left (B_anti (by have := le_max_left (x+1) (2*g p-1); omega) hmax) (aw_pos _).le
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
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (max (x+1) (2*p-1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (max (x+1) (2*p-1))) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR
  have hb3 : (∏ p ∈ R3, BW p) ≤ BW (x+1)^s.b := by
    apply prod_le_pow_of_card (bw_ge (by omega))
    · intro p hp
      have hpx := hTx p (hR3 hp)
      exact ⟨(bw_pos (by omega)).le, B_anti (by omega) (by omega)⟩
    · exact budget_card h hR3 (fun p hp => (Finset.mem_filter.mp hp).2)
  have hbM : (∏ p ∈ RM, BW p) ≤ (mt x).val := by
    have hmer : ∀ p ∈ RM, ∃ k, p+1 = 2^k := by
      intro p hp
      have hr := (Finset.mem_filter.mp hp).1
      have hg1 := (Finset.mem_filter.mp hr).2
      have h3 := (Finset.mem_filter.mp hp).2
      have hno : ∀ c : Nat, c.Prime → c ≠ 2 → ¬ c ∣ p+1 := by
        intro c hc hc2 hd
        have h' := (hg p).2.1 hg1 c hc hc2 hd
        have : c = 3 := by simpa using h'
        exact h3 (this ▸ hd)
      exact two_pow_of_no_odd_prime hno
    exact mersenne_large x RM (fun p hp => (h.future_prime p (hRM hp)).1)
      hmer (fun p hp => hTx p (hRM hp))
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := hTx p (hRM hp); omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ BW (x+1)^s.b * (mt x).val := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg (pow_nonneg (bw_pos (by omega)).le _)
  have hslotnonneg : 0 ≤ ∏ p ∈ O, BW (max (x+1) (2*p-1)) :=
    Finset.prod_nonneg (fun p _ => (bw_pos (by have := le_max_left (x+1) (2*p-1); omega)).le)
  have hfinal := mul_le_mul_of_nonneg_left (hTbound.trans
    (mul_le_mul_of_nonneg_left hRcap hslotnonneg)) (val_pos h.weight_pos.1 h.weight_pos.2).le
  rw [cap_val hx3 h.slots_nodup]
  calc
    _ ≤ s.w.val * ((∏ p ∈ O, BW (max (x + 1) (2 * p - 1))) * (BW (x + 1) ^ s.b * (mt x).val)) := hfinal
    _ = _ := by ring
private theorem prime_list_pos (l : List Nat) (hl : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    exact Nat.mul_pos (hl c (by simp)).pos (ih (fun q hq => hl q (by simp [hq])))
private theorem prime_list_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    have htl : ∀ a ∈ l, a.Prime := fun a ha => hl a (by simp [ha])
    have hnd := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (prime_list_pos l htl).ne',
      Finsupp.add_apply, ih hnd.2 htl, hc.factorization, Finsupp.single_apply]
    by_cases hqc : q = c
    · subst q
      simp [hnd.1]
    · simp [hqc, Ne.symm hqc]
private theorem form_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k * 3^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 3 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (3:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 3 <;> simp_all [eq_comm]
private theorem least_children {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hd : c ∣ p+1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)
private theorem least_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 3^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 3^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 3 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 3
    · subst q
      have hbound : (p+1).factorization 3 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (3:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := least_children h hp hmin hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
private theorem edge_shape {s : St} {e : Edge} (hs : shape s e = true) :
    1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup ∧
    (∀ c ∈ e.consumed, c ∈ s.slots) ∧
    e.p+1 = 2^e.k * 3^e.j * e.consumed.prod := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at hs
  rcases hs with ⟨hk,hj,hn,hsub,he⟩
  exact ⟨hk,hj,hn,fun c hc => by simpa using hsub c hc,he⟩
private theorem next_slots_mem {s : St} {e : Edge} {c : Nat} :
    c ∈ (next s e).slots ↔
      (c ∈ s.slots ∧ c ∉ e.consumed) ∨ c = e.p := by
  simp [next,List.mem_filter]
private theorem advance {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {e : Edge} (hp : e.p ∈ T) (hmin : ∀ r ∈ T, e.p ≤ r)
    (hs : shape s e = true) : Valid cfg (next s e) (T.erase e.p) := by
  classical
  obtain ⟨hk,hj,hn,hsub,he⟩ := edge_shape hs
  have hpp := h.future_prime e.p hp
  have hcons : ∀ c ∈ e.consumed, c.Prime ∧ 5 ≤ c ∧ c ≤ s.last :=
    fun c hc => h.slots_prime c (hsub c hc)
  have hjexact : (e.p+1).factorization 3 = e.j := by
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    have h3 : 3 ∉ e.consumed := fun hc => by have := (hcons 3 hc).2.1; omega
    simp [h3]
  have hdcons : ∀ c ∈ e.consumed, c ∣ e.p+1 := by
    intro c hc
    have hc' := hcons c hc
    have hc2 : c ≠ 2 := by omega
    have hc3 : c ≠ 3 := by omega
    apply (hc'.1.dvd_iff_one_le_factorization (by omega)).mpr
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    simp [hc2,hc3,hc]
  have hnewnodup : (next s e).slots.Nodup := by
    let l := s.slots.filter (fun c => !(e.consumed.contains c))
    have hl : l.Nodup := List.Nodup.filter _ h.slots_nodup
    have hnp : e.p ∉ l := by
      intro hm
      have ho : e.p ∈ s.slots := (List.mem_filter.mp hm).1
      have hle := (h.slots_prime e.p ho).2.2
      omega
    change (l ++ [e.p]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl,by simp,?_⟩
    intro a ha b hb hab
    have hb' : b = e.p := by simpa using hb
    exact hnp ((hab.trans hb') ▸ ha)
  have hnextprime : ∀ r ∈ T.erase e.p, r.Prime ∧ 5 ≤ r ∧ e.p < r := by
    intro r hr
    obtain ⟨hne,hrT⟩ := Finset.mem_erase.mp hr
    have hr' := h.future_prime r hrT
    exact ⟨hr'.1,hr'.2.1,lt_of_le_of_ne (hmin r hrT) (Ne.symm hne)⟩
  have hweight : (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) =
      s.w.val * ∏ r ∈ T, AW r := by
    change (s.w.mul (aWeight e.p)).val * _ = _
    rw [val_mul, val_a (by omega), mul_assoc, ← Finset.mul_prod_erase T AW hp]
  refine ⟨?_,hnewnodup,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3 ≤ e.p
    omega
  · intro c hc
    rcases next_slots_mem.mp hc with ⟨ho,_⟩ | rfl
    · obtain ⟨hpr,h5,hle⟩ := h.slots_prime c ho
      exact ⟨hpr,h5,by change c ≤ e.p; omega⟩
    · exact ⟨hpp.1,hpp.2.1,le_rfl⟩
  · exact hnextprime
  · intro r hr c hc hc2 hc3 hd
    have hrT := Finset.mem_of_mem_erase hr
    have hrne := Finset.ne_of_mem_erase hr
    rcases Finset.mem_union.mp (h.children r hrT c hc hc2 hc3 hd) with ho | ht
    · apply Finset.mem_union.mpr
      left
      apply List.mem_toFinset.mpr
      apply next_slots_mem.mpr
      left
      refine ⟨List.mem_toFinset.mp ho,?_⟩
      intro hccons
      exact hrne (h.unique_supply r hrT e.p hp c hc hc2 hc3 hd (hdcons c hccons))
    · by_cases hcp : c = e.p
      · subst c
        apply Finset.mem_union.mpr
        left
        apply List.mem_toFinset.mpr
        apply next_slots_mem.mpr
        right
        exact rfl
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hcp,ht⟩))
  · intro r hr r' hr' c hc hc2 hc3 hd hd'
    exact h.unique_supply r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') c hc hc2 hc3 hd hd'
  · intro r hr c hc hc2 hc3
    exact h.square_free_supply r (Finset.mem_of_mem_erase hr) c hc hc2 hc3
  · intro r hr
    exact h.excluded r (Finset.mem_of_mem_erase hr)
  · intro hbad
    have h0 : (∏ r ∈ T.erase e.p, (r+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
    change 3^(s.b-e.j+1) ∣ ∏ r ∈ T.erase e.p, (r+1) at hbad
    have hf := (Nat.prime_three.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r+1).factorization 3) hp, hjexact] at hall
    omega
  · change 0 < s.w.n*(e.p+1) ∧ 0 < s.w.d*e.p
    exact ⟨Nat.mul_pos h.weight_pos.1 (by omega),Nat.mul_pos h.weight_pos.2 (by omega)⟩
  · change cfg.lower.val ≤ (next s e).w.val * ∏ r ∈ T.erase e.p, AW r
    rw [hweight]
    exact h.weight_lo
  · change (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) < cfg.upper.val
    rw [hweight]
    exact h.weight_hi
theorem rulesViable (cfg : Cfg) : Rules cfg (Viable cfg) := by
  classical
  constructor
  · intro s hck hv
    obtain ⟨T,h⟩ := hv
    simp only [checkPrune, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    have hlt := (ltL_iff (cfg := cfg) (cap_den h.last_ge h.weight_pos.2)).mp hck.2.2.2.2
    have hcap := sharp_sound h (le_refl _) (fun p hp => (h.future_prime p hp).2.2)
    exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt
  · intro s lo hi es hck hclosed hv
    obtain ⟨T,h⟩ := hv
    simp only [checkBranch, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    rcases hck with ⟨hx,hd,hn,hlo,hhi,hhiK,hw,hloCheck,hhiCheck,hcand,hshape⟩
    have hwlt := (ltL_iff (cfg := cfg) h.weight_pos.2).mp hw
    have hT : T.Nonempty := by
      by_contra hne
      have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hWL := h.weight_lo
      rw [hzero, Finset.prod_empty, mul_one] at hWL
      exact (not_lt_of_ge hWL) hwlt
    let p := T.min' hT
    have hp : p ∈ T := Finset.min'_mem T hT
    have hmin : ∀ r ∈ T, p ≤ r := fun r hr => Finset.min'_le T r hr
    obtain ⟨hppPrime,hpp5,hppLast⟩ := h.future_prime p hp
    have hwpos := val_pos h.weight_pos.1 h.weight_pos.2
    have hweight : s.w.val * AW p ≤ s.w.val * ∏ r ∈ T, AW r := by
      rw [← Finset.mul_prod_erase T AW hp]
      apply mul_le_mul_of_nonneg_left _ hwpos.le
      have hh := weight_prod_ge (T.erase p)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hh)]
    have hltU : s.w.val * AW p < cfg.upper.val := hweight.trans_lt h.weight_hi
    have hplo : lo < p := by
      rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
      · have he' : lo = s.last := by simpa using he
        omega
      · have hnlt : ltU cfg (s.w.mul (aWeight lo)) ≠ true := by
          intro hh
          simp [hh] at he
        have hlo0 : 0 < lo := by omega
        have hloDen : 0 < (s.w.mul (aWeight lo)).d :=
          Nat.mul_pos h.weight_pos.2 hlo0
        have hge : cfg.upper.val ≤ s.w.val * AW lo := by
          by_contra! hlt
          apply hnlt
          apply (ltU_iff (cfg := cfg) hloDen).mpr
          rw [val_mul,val_a hlo0]
          exact hlt
        by_contra! hple
        have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
        exact (not_lt_of_ge (hge.trans hl)) hltU
    have hphi : p ≤ hi := by
      by_contra! hlt
      have hcap := sharp_sound h hhi (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
      have hlt' := (ltL_iff (cfg := cfg) (cap_den (by omega : 3 ≤ hi) h.weight_pos.2)).mp hhiCheck
      exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt'
    have hdiv := least_dvd h hp hmin (by omega : p+1 ≤ 2^cfg.K)
    have hraw : p ∈ cand cfg s lo hi :=
      Core243Event.candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩)
        hppPrime hpp5 hplo hphi hdiv
    have hdpos : 0 < (s.w.mul (aWeight p)).d :=
      Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
    have hpass : ltU cfg (s.w.mul (aWeight p)) = true := by
      apply (ltU_iff (cfg := cfg) hdpos).mpr
      rw [val_mul,val_a (by omega)]
      exact hltU
    have hskip : skip cfg s p = false := by
      simp [skip,h.excluded p hp,hpass]
    have hpcand : p ∈ es.map Edge.p :=
      Core243Event.cover_prime hcand hraw hppPrime hskip
        (fun q hq => Core243Event.autoReject_sound hq)
    obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
    have hp' : e.p ∈ T := by rw [hep]; exact hp
    have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
    exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
end Core243Large
namespace Core243Preorder
open Core243Large
def Closed (V : St → Prop) (ss : List St) : Prop :=
  ∀ s ∈ ss, ¬ V s
theorem closed_nil (V : St → Prop) : Closed V [] := by
  intro s hs
  simp at hs
theorem closed_cons {V : St → Prop} {s : St} {ss : List St}
    (h : ¬ V s) (hs : Closed V ss) : Closed V (s::ss) := by
  intro q hq
  rcases List.mem_cons.mp hq with he | he
  · subst q
    exact h
  · exact hs q he
inductive Step where
  | ref
  | node (lo hi : Nat) (es : List Edge)
def check (cfg : Cfg) : List Step → List St → List St → Bool
  | [], refs, goals => decide (refs=[] ∧ goals=[])
  | _::_, _, [] => false
  | .ref::_, [], _::_ => false
  | .ref::rest, r::rs, s::ss =>
    if s=r then check cfg rest rs ss else false
  | .node lo hi es::rest, refs, s::ss =>
    checkBranch cfg s lo hi es &&
      check cfg rest refs (es.map (next s) ++ ss)
theorem check_sound {cfg : Cfg} {V : St → Prop} (r : Rules cfg V)
    (steps : List Step) (refs goals : List St)
    (h : check cfg steps refs goals = true)
    (hr : Closed V refs) : Closed V goals := by
  induction steps generalizing refs goals with
  | nil =>
    have he : refs=[] ∧ goals=[] := decide_eq_true_eq.mp h
    rw [he.2]
    exact closed_nil _
  | cons step rest ih =>
    cases goals with
    | nil => simp [check] at h
    | cons s ss =>
      cases step with
      | ref =>
        cases refs with
        | nil => simp [check] at h
        | cons t ts =>
          by_cases he : s=t
          · have hrest : check cfg rest ts ss = true := by
              simpa [check,he] using h
            have ht : ¬ V t := hr t (by simp)
            have hts : Closed V ts := fun q hq => hr q (List.mem_cons_of_mem _ hq)
            exact closed_cons (he.symm ▸ ht) (ih ts ss hrest hts)
          · simp [check,he] at h
      | node lo hi es =>
        have hboth : (checkBranch cfg s lo hi es &&
            check cfg rest refs (es.map (next s) ++ ss)) = true := h
        obtain ⟨hb,hrest⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp hboth
        have hall := ih refs (es.map (next s) ++ ss) hrest hr
        have hchildren : ∀ e ∈ es, ¬ V (next s e) := by
          intro e he
          exact hall (next s e) (List.mem_append.mpr
            (Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩)))
        have htail : Closed V ss := fun q hq =>
          hall q (List.mem_append.mpr (Or.inr hq))
        exact closed_cons (r.branch s lo hi es hb hchildren) htail
theorem close_chunk (cfg : Cfg) (root : St) (steps : List Step) (refs : List St)
    (h : check cfg steps refs [root] = true)
    (hr : Closed (Viable cfg) refs) : ¬ Viable cfg root :=
  check_sound (rulesViable cfg) steps refs [root] h hr root (by simp)
end Core243Preorder


/- The exponent-eleven balance supplies the numerical search's initial state.
The nine-prime normalization is due to the authors of PRs 35627 and 41536. -/
namespace OMA.ElevenInitial
open Core243Large Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

abbrev fixedPrimes : Finset ℕ := {7,17,67,83,331,661,257,43,11}
abbrev NineBalance (a : ℕ) (R : Finset ℕ) : Prop :=
  (2^a+1)*2^18*(∏ p ∈ R,(p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R,p)
def root : St := ⟨3,[],6,⟨24626369560117248,17600441976049009⟩⟩

theorem balance_weight {a : ℕ} {R : Finset ℕ} (hR : ∀ p∈R,p.Prime)
    (E : NineBalance a R) :
    root.w.val * (∏ p ∈ R,(1+1/(p:ℚ))) =
      (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) := by
  have pr : 0 < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (hR p hp).pos)
  have eq : (∏ p ∈ R,(1+1/(p:ℚ))) = (∏ p ∈ R,((p:ℚ)+1))/(∏ p ∈ R,(p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hR p hp).ne_zero
    field_simp
  rw [eq]
  have hc := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hc
  rw [pow_succ] at hc
  change (24626369560117248/17600441976049009:ℚ)*_ = _
  field_simp [pr.ne', (show (2:ℚ)^a+1 ≠ 0 by positivity)]
  norm_num at hc ⊢
  nlinarith only [hc]

theorem valid (cfg : Cfg) {a : ℕ} {R : Finset ℕ}
    (hR : ∀ p∈R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 fixedPrimes)
    (used : ∀ p∈R, ¬257 ∣ p+1) (E : NineBalance a R)
    (budget : ∑ p ∈ R,(p+1).factorization 3 ≤ 6)
    (excluded : ∀ p∈R, p ∉ cfg.fixed)
    (low : cfg.lower.val ≤ (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1))
    (high : (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) < cfg.upper.val) :
    Valid cfg root R := by
  have all (p : ℕ) (hp : p∈R) := And.intro (hR p hp).1 (hR p hp).2.1
  have denom (c : ℕ) (hc : c.Prime) (hd : c ∣ 3^6*257) : c ∈ ({3,257}:Finset ℕ) := by
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h]
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts all denom E
  have weight := balance_weight (fun p hp => (hR p hp).1) E
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, excluded, ?_, by decide, ?_, ?_⟩
  · simp [root]
  · intro p hp
    obtain ⟨prime,h2,hf⟩ := hR p hp
    have h3 : p ≠ 3 := fun e => hf (mem_insert.mpr (Or.inl e))
    have ge : 5 ≤ p := by
      have := prime.two_le
      by_contra! small
      have h4 : p=4 := by omega
      rw [h4] at prime
      norm_num at prime
    exact ⟨prime,ge,show 3<p by omega⟩
  · intro p hp c hc h2 h3 div
    have ne : c ≠ 257 := by rintro rfl; exact used p hp div
    have here := child c hc h2 (by simp [h3,ne]) p hp div
    exact mem_union.mpr (Or.inr here)
  · intro p hp p' hp' c hc h2 h3 div div'
    have ne : c ≠ 257 := by rintro rfl; exact used p hp div
    exact unique c hc h2 (by simp [h3,ne]) p hp p' hp' div div'
  · intro p hp c hc h2 h3 div
    have d := (dvd_mul_right c c).trans div
    have ne : c ≠ 257 := by rintro rfl; exact used p hp d
    exact square c hc h2 (by simp [h3,ne]) p hp div
  · intro dv
    have nz (p : ℕ) (_ : p∈R) : p+1 ≠ 0 := by omega
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (n:=∏ p ∈ R,(p+1))
      (Finset.prod_ne_zero_iff.mpr nz)).mp dv
    rw [Nat.factorization_prod_apply nz] at v
    change 6+1 ≤ _ at v
    omega
  · exact weight.symm ▸ low
  · exact weight.symm ▸ high

end OMA.ElevenInitial

namespace OMA.ElevenInitial
open Finset
theorem reinsert_five_nineteen {a : ℕ} {T : Finset ℕ} 
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (bal : (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p))
    (used : ∀ p ∈ T, ¬257 ∣ p+1)
    (budget : ∑ p ∈ T,(p+1).factorization 3 = 5) :
    let R := insert 5 (insert 19 T)
    (∀ p∈R, p.Prime ∧ p≠2 ∧ p ∉ insert 3 fixedPrimes) ∧
    (∀ p∈R, ¬257 ∣ p+1) ∧ NineBalance a R ∧
    (∑ p ∈ R,(p+1).factorization 3 ≤ 6) := by
  let R := insert 5 (insert 19 T)
  have h19 : 19 ∉ T := fun h => (hT 19 h).2.2 (by decide)
  have h5 : 5 ∉ insert 19 T := by
    intro h
    have ht : 5 ∈ T := (mem_insert.mp h).resolve_left (by decide)
    exact (hT 5 ht).2.2 (by decide)
  have prime (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p≠2 ∧ p ∉ insert 3 fixedPrimes := by
    change p ∈ insert 5 (insert 19 T) at hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|ht
    · decide
    · decide
    · obtain ⟨pr,two,exc⟩ := hT p ht
      refine ⟨pr,two,?_⟩
      simp only [fixedPrimes,mem_insert,mem_singleton,not_or] at exc ⊢
      tauto
  have u (p : ℕ) (hp : p ∈ R) : ¬257 ∣ p+1 := by
    change p ∈ insert 5 (insert 19 T) at hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|ht
    · decide
    · decide
    · exact used p ht
  have e : NineBalance a R := by
    unfold NineBalance
    simp only [R,prod_insert h5,prod_insert h19]
    nlinarith only [bal]
  have cost : ∑ p ∈ R,(p+1).factorization 3 ≤ 6 := by
    rw [show R = insert 5 (insert 19 T) from rfl,sum_insert h5,sum_insert h19,budget]
    decide +kernel
  exact ⟨prime,u,e,cost⟩


end OMA.ElevenInitial


/- Identify the exact odd-part ratios and remaining three-adic multiplicities used by the two integer searches. -/
namespace OMA.ElevenCensus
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

end OMA.ElevenCensus

/- Factor support immediately after either exponent-eleven root cancellation. -/
namespace Core243Large.SupplierForms
open Finset

/-- The disjointness of the open and future primes suffices at a preloaded root. -/
structure Support (s : St) (T : Finset ℕ) : Prop where
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 5 ≤ q
  future_prime : ∀ p ∈ T, p.Prime ∧ 5 ≤ p
  disjoint : Disjoint s.slots.toFinset T
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ s.slots.toFinset ∪ T
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c*c ∣ p+1
  cost_bound : ∀ p ∈ T, (p+1).factorization 3 ≤ s.b

variable {cfg : Cfg}
private theorem prime_list_pos (l : List Nat) (hl : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    exact Nat.mul_pos (hl c (by simp)).pos (ih (fun q hq => hl q (by simp [hq])))
private theorem prime_list_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    have htl : ∀ a ∈ l, a.Prime := fun a ha => hl a (by simp [ha])
    have hnd := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (prime_list_pos l htl).ne',
      Finsupp.add_apply, ih hnd.2 htl, hc.factorization, Finsupp.single_apply]
    by_cases hqc : q = c
    · subst q
      simp [hnd.1]
    · simp [hqc, Ne.symm hqc]
private theorem form_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k * 3^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 3 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (3:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 3 <;> simp_all [eq_comm]
theorem old_children_dvd {s : St} {T : Finset Nat} (h : Support s T)
    {p : Nat} (hp : p ∈ T) (hold : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ s.slots) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 3^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 3^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 3 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 3
    · subst q
      have hbound := h.cost_bound p hp
      simp only [show (3:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := hold q hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
theorem slot_supplier_fork {s : St} {T : Finset Nat} (h : Support s T)
    {r p m lo hi : Nat} (hr : r ∈ s.slots) (hp : p ∈ T) (hrp : r ∣ p+1)
    (lower : ∀ q ∈ T, m ≤ q) (hlo : lo < p) (hiK : hi+1 ≤ 2^cfg.K) :
    p ∈ cand cfg s lo hi ∨ hi < p ∨ 2*r*m ≤ p+1 := by
  classical
  by_cases hh : hi < p
  · exact Or.inr (Or.inl hh)
  by_cases old : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ s.slots
  · left
    obtain ⟨hpp,hp5⟩ := h.future_prime p hp
    exact Core243Event.candidate_of_prime_dvd h.slots_nodup
      (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2⟩)
      hpp hp5 hlo (by omega) (old_children_dvd h hp old (by omega))
  · push_neg at old
    obtain ⟨c,hc,hc2,hc3,hd,hn⟩ := old
    have hcT := (Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd)).resolve_left
      (fun hmem => hn (List.mem_toFinset.mp hmem))
    obtain ⟨hrpr,hr5⟩ := h.slots_prime r hr
    have hne : r ≠ c := by
      intro he
      exact Finset.disjoint_left.mp h.disjoint (List.mem_toFinset.mpr hr) (he ▸ hcT)
    obtain ⟨hppr,hp5⟩ := h.future_prime p hp
    have hr2 : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hrpr).mpr (by omega)
    have hc2' : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (by omega)
    have hrc : Nat.Coprime r c := (Nat.coprime_primes hrpr hc).mpr (by omega)
    have hodd := Nat.odd_iff.mp (hppr.odd_of_ne_two (by omega))
    have h2p : 2 ∣ p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨hc2',hrc⟩).mul_dvd_of_dvd_of_dvd
      (hr2.mul_dvd_of_dvd_of_dvd h2p hrp) hd
    exact Or.inr (Or.inr ((Nat.mul_le_mul_left (2*r) (lower c hcT)).trans (Nat.le_of_dvd (by omega) both)))

theorem smooth_supplier_fork {s : St} {T : Finset Nat} (h : Support s T)
    {p lo hi : Nat} (hp : p ∈ T) (hlo : lo < p) (hiK : hi+1 ≤ 2^cfg.K)
    (smooth : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c ∣ p+1) :
    p ∈ cand cfg s lo hi ∨ hi < p := by
  by_cases hh : hi < p
  · exact Or.inr hh
  obtain ⟨hpp,hp5⟩ := h.future_prime p hp
  left
  exact Core243Event.candidate_of_prime_dvd h.slots_nodup
    (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2⟩)
    hpp hp5 hlo (by omega) (old_children_dvd h hp
      (fun c hc h2 h3 hd => ((smooth c hc h2 h3) hd).elim) (by omega))

end Core243Large.SupplierForms

namespace OMA.ElevenRootSupport
open Finset Core243Large OMA.ElevenInitial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

abbrev initialFixed : Finset ℕ := {3,5,7,11,17,19,43,67,83,257,331,661}
abbrev PrimeSupport (T : Finset ℕ) := ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉initialFixed
abbrev Consumed (T : Finset ℕ) := ∀ p∈T, ¬ 5 ∣ p+1 ∧ ¬257 ∣ p+1
abbrev Cost (T : Finset ℕ) := ∑ p∈T,(p+1).factorization 3
abbrev Unique (T : Finset ℕ) := ∀ p∈T, ∀ q∈T, ∀ r, r.Prime → r≠2 → r≠3 →
  r∣p+1 → r∣q+1 → p=q
abbrev Square (T : Finset ℕ) := ∀ p∈T, ∀ r, r.Prime → r≠2 → r≠3 → ¬ r*r ∣ p+1
abbrev Closed (O T : Finset ℕ) := ∀ p∈T, ∀ r, r.Prime → r≠2 → r≠3 → r∣p+1 → r∈O∪T

private theorem five {T : Finset ℕ} (h : PrimeSupport T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5≤p := by
  obtain ⟨pr,h2,exc⟩ := h p hp
  have h3 : p≠3 := fun eq => exc (eq ▸ by decide)
  have h4 : p≠4 := fun eq => (by have pp : (4:ℕ).Prime := eq ▸ pr; norm_num at pp)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem normalized_graph {a : ℕ} {T : Finset ℕ} (h : PrimeSupport T)
    (bal : ElevenCensus.balance a T) (consumed : Consumed T) (cost : Cost T=5) :
    Closed {19} T ∧ Unique T ∧ Square T := by
  let R := insert 5 (insert 19 T)
  obtain ⟨prime,used,E,_⟩ := reinsert_five_nineteen h bal (fun p hp => (consumed p hp).2) cost
  have denom (c : ℕ) (hc : c.Prime) (hd : c ∣ 3^6*257) : c ∈ ({3,257}:Finset ℕ) := by
    rcases hc.dvd_mul.mp hd with d|d
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow d)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp d]
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts (fun p hp => ⟨(prime p hp).1,(prime p hp).2.1⟩) denom E
  have inc {p : ℕ} (hp : p∈T) : p∈R := mem_insert_of_mem (mem_insert_of_mem hp)
  refine ⟨?_,?_,?_⟩
  · intro p hp r rr r2 r3 dv
    have r257 : r≠257 := fun e => (consumed p hp).2 (e ▸ dv)
    have r5 : r≠5 := fun e => (consumed p hp).1 (e ▸ dv)
    have mem := child r rr r2 (by simp [r3,r257]) p (inc hp) dv
    simp only [mem_insert] at mem
    simpa [r5] using mem
  · intro p hp q hq r rr r2 r3 dv dv'
    have r257 : r≠257 := fun e => (consumed p hp).2 (e ▸ dv)
    exact unique r rr r2 (by simp [r3,r257]) p (inc hp) q (inc hq) dv dv'
  · intro p hp r rr r2 r3 dv
    have d := (dvd_mul_right r r).trans dv
    have r257 : r≠257 := fun e => (consumed p hp).2 (e ▸ d)
    exact square r rr r2 (by simp [r3,r257]) p (inc hp) dv

structure Root (s : St) (F : Finset ℕ) : Prop where
  support : SupplierForms.Support s F
  unique : Unique F
  costs : Cost F = s.b

def present : St := ⟨3,[37],5,⟨2^22,2310687⟩⟩
def absent : St := ⟨3,[19,23,31],4,⟨2^29,282007899⟩⟩

theorem present_support {a : ℕ} {T : Finset ℕ} (h : PrimeSupport T)
    (bal : ElevenCensus.balance a T) (used : Consumed T) (cost : Cost T=5) (h37 : 37∈T) :
    Root present (T.erase 37) := by
  classical
  obtain ⟨cl,un,sq⟩ := normalized_graph h bal used cost
  have newcost := (ElevenCensus.present_root bal cost h37).2
  have primeF : ∀ p∈T.erase 37, p.Prime ∧ 5≤p := fun _ hp => five h (mem_of_mem_erase hp)
  refine ⟨⟨by decide,?_,primeF,?_,?_,?_,?_⟩,?_,newcost⟩
  · intro p hp
    simp [present] at hp
    subst p; decide
  · simp [present]
  · intro p hp r rr r2 r3 dv
    have hpT := mem_of_mem_erase hp
    have mem := cl p hpT r rr r2 r3 dv
    simp only [mem_union,mem_singleton] at mem
    rcases mem with eq|mem
    · subst r
      exact False.elim ((mem_erase.mp hp).1 (un p hpT 37 h37 19 (by decide) (by decide) (by decide) dv (by decide)))
    · by_cases he : r=37
      · simp [present,he]
      · exact mem_union.mpr (Or.inr (mem_erase.mpr ⟨he,mem⟩))
  · intro p hp
    exact sq p (mem_of_mem_erase hp)
  · intro p hp
    exact (Finset.single_le_sum (f := fun q => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) hp).trans newcost.le
  · intro p hp q hq
    exact un p (mem_of_mem_erase hp) q (mem_of_mem_erase hq)

theorem absent_support {a : ℕ} {T : Finset ℕ} (h : PrimeSupport T)
    (bal : ElevenCensus.balance a T) (used : Consumed T) (cost : Cost T=5)
    (h23 : 23∈T) (h31 : 31∈T) : Root absent ((T.erase 23).erase 31) := by
  classical
  obtain ⟨cl,un,sq⟩ := normalized_graph h bal used cost
  have newcost := (ElevenCensus.absent_root bal cost h23 h31).2
  let F := (T.erase 23).erase 31
  have inc : F⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨by decide,?_,(fun p hp => five h (inc hp)),?_,?_,?_,?_⟩,?_,newcost⟩
  · intro p hp
    simp only [absent,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p hp hf
    simp only [absent,List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · intro p hp r rr r2 r3 dv
    have mem := cl p (inc hp) r rr r2 r3 dv
    simp only [mem_union,mem_singleton] at mem
    by_cases slot : r=19 ∨ r=23 ∨ r=31
    · exact mem_union.mpr (Or.inl (by simpa [absent] using slot))
    · obtain ⟨h19,h23',h31'⟩ : r≠19 ∧ r≠23 ∧ r≠31 := by tauto
      exact mem_union.mpr (Or.inr (mem_erase.mpr ⟨h31',mem_erase.mpr ⟨h23',mem.resolve_left h19⟩⟩))
  · intro p hp
    exact sq p (inc hp)
  · intro p hp
    exact (Finset.single_le_sum (f := fun q => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) hp).trans newcost.le
  · intro p hp q hq
    exact un p (inc hp) q (inc hq)

end OMA.ElevenRootSupport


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


/- Exact numerators, denominators, and overshoot pruning for the exponent-eleven search. -/
namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
def initial (fixed : List ℕ) : ℚ := (1+1/(3:ℚ)^11)*(fixed.map W).prod
def den (b sockets : ℕ) := 257*3^b*sockets
def deficit (z D : ℕ) : ℤ := (D:ℤ)-2^(z-1)

theorem roots :
    initial [5,7,11,17,19,23,31,43,67,83,257,331,661] = 2^29/(282007899:ℚ) ∧
    initial [5,7,11,17,19,37,43,67,83,257,331,661] = 2^22/(2310687:ℚ) ∧
    den 4 (19*23*31) = 282007899 ∧ den 5 37 = 2310687 := by
  norm_num [initial,W,den]

theorem den_step (b j old used remain p : ℕ) (hj : j≤b) (split : old=used*remain)
    (pos : 0<used) :
    den b old /(3^j*used)*p = den (b-j) (remain*p) := by
  have hp : 0<3^j*used := by positivity
  have exp : 3^b = 3^(b-j)*3^j := by rw [←pow_add, Nat.sub_add_cancel hj]
  have id : den b old = den (b-j) remain*(3^j*used) := by unfold den; rw [exp, split]; ring
  rw [id,Nat.mul_div_cancel _ hp]
  dsimp [den]
  ring

theorem step_weight (z k p D d : ℕ) (hp : 0<p) (hd : 0<D) (dd : d ∣ D)
    (shape : p+1=2^k*d) :
    (2:ℚ)^(z+k) / (((D/d)*p:ℕ):ℚ) = ((2:ℚ)^z / (D:ℚ))*W p := by
  have dn : d≠0 := by intro he; simp [he] at dd; omega
  have hq : 0<D/d := (Nat.div_pos (Nat.le_of_dvd hd dd) (by omega))
  have cast : ((D/d:ℕ):ℚ)*d = (D:ℚ) := by exact_mod_cast Nat.div_mul_cancel dd
  have ps : (p:ℚ)+1=(2:ℚ)^k*d := by exact_mod_cast shape
  rw [Nat.cast_mul,pow_add]
  unfold W
  field_simp [ne_of_gt (show 0<(p:ℚ) by exact_mod_cast hp),
    ne_of_gt (show 0<(D:ℚ) by exact_mod_cast hd),ne_of_gt (show 0<((D/d:ℕ):ℚ) by exact_mod_cast hq)]
  rw [ps,←cast]
  ring

theorem step_deficit (z k p D d : ℕ) (hz : 1≤z) (dd : d∣D) (shape : p+1=2^k*d) :
    deficit (z+k) ((D/d)*p) = (2:ℤ)^k*deficit z D - (D/d:ℕ) := by
  have ds : ((D/d:ℕ):ℤ)*d = (D:ℤ) := by exact_mod_cast Nat.div_mul_cancel dd
  have ps : (p:ℤ)+1=(2:ℤ)^k*d := by exact_mod_cast shape
  have peq : (p:ℤ)=(2:ℤ)^k*d-1 := by omega
  unfold deficit
  rw [show z+k-1=(z-1)+k by omega,pow_add,Nat.cast_mul,peq,←ds]
  ring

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

theorem terminal (a z D : ℕ) (ha : 0<a) (oddD : ¬2∣D)
    (exactWeight : (2^a+1)*2^z = 2^(a+1)*D) : z=a+1 ∧ D=2^a+1 ∧ deficit z D=1 := by
  have hD : D≠0 := by intro he; exact oddD (by simp [he])
  have hp : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have fact := congrArg (fun n : ℕ => n.factorization 2) exactWeight
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hD,
    Nat.factorization_eq_zero_of_not_dvd hp,Nat.factorization_eq_zero_of_not_dvd oddD,
    Nat.factorization_pow,Nat.prime_two.factorization] at fact
  have eq : z=a+1 := fact
  rw [eq,mul_comm (2^a+1)] at exactWeight
  have dEq : D=2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) exactWeight).symm
  refine ⟨eq,dEq,?_⟩
  simp [deficit,eq,dEq]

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


/- Small exact inequalities for the concentrated residual four in the 37-absent root. -/
namespace ElevenFour
open Finset OMA.ElevenRootSupport ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

abbrev O : Finset ℕ := {19,23,31}
abbrev pool : Finset ℕ := {61,127,151}
def blocked (p : ℕ) : Bool := p∈({5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ)
def L (p : ℕ) : ℕ := if p=19 then 607 else if p=23 then 367 else if p=31 then 991 else
  if p=61 then 487 else 1000
def opens (S : Finset ℕ) := (O∪S).filter (fun r => ∀ p∈S, ¬ r∣p+1)
def rootW : ℚ := (2:ℚ)^29/282007899

private def childTest (p : ℕ) : Bool :=
  (p+1).primeFactorsList.all (fun q => decide (q=2 ∨ q=3 ∨ q∈O∪pool))
private def localSmall (p : ℕ) : Bool := decide (
    (p.Prime ∧ 5 ≤ p ∧ blocked p = false ∧ ((¬3∣p+1) ∨ 81∣p+1) ∧
     childTest p = true) → p∈pool)
private def tags : Array ℕ := #[0,0,0,0,0,0,2,0,0,3,2,0,2,7,0,3,2,0,2,0,0,3,2,0,2,5,0,3,2,0,2,0,0,3,2,0,2,0,0,3,2,0,2,0,0,3,2,0,2,7,0,3,2,0,2,5,0,3,2,0,2,0,0,3,2,0,2,0,0,3,2,0,2,37,0,3,2,0,2,5,2,3,2,0,2,5,0,3,2,0,2,7,0,3,2,0,2,7,0,3,2,0,2,13,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,0,2,11,0,3,2,0,2,0,0,3,2,0,2,7,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,0,2,0,0,3,2,0,2,79,0,3,2,7,2,41,0,3,2,0,2,13,0,3,2,0,2,5,0,3,2,0,2,7,0,3,2,0,2,11,0,3,2,0,2,97,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,0,2,53,0,3,2,0,2,7,0,3,2,0,2,7,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,0,2,11,2,3,2,0,2,13,0,3,2,0,2,11,0,3,2,0,2,7,0,3,2,0,2,5,0,3,2,0,2,17,0,3,2,0,2,139,0,3,2,0,2,71,0,3,2,0,2,17,0,3,2,0,2,5,0,3,2,0,2,7,0,3,2,0,2,7,0,3,2,0,2,157,0,3,2,0,2,11,0,3,2,17,2,5,0,3,2,0,2,0,0,3,2,0,2,13,0,3,2,0,2,7,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,0,2,19,0,3,2,0,2]
private def primes : List ℕ := [5,7,11,13,17,37,41,53,71,79,97,139,157]
private theorem primes_ok : primes.all (fun p => decide p.Prime) = true := by decide +kernel
private def witnessOK (p : ℕ) : Bool :=
  let d := tags[p]?.getD 0
  decide (p<5 ∨ p∈pool ∨ blocked p=true ∨ (3∣p+1 ∧ ¬81∣p+1) ∨ (1<d ∧ d<p ∧ d∣p) ∨
    (d∈primes ∧ d∣p+1 ∧ d≠2 ∧ d≠3 ∧ d∉O∪pool))
private theorem witness_all : (List.range 367).all witnessOK = true := by decide +kernel
private theorem localSmall_all : (List.range 367).all localSmall = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have yes := List.all_eq_true.mp witness_all p hp
  let d := tags[p]?.getD 0
  unfold witnessOK at yes
  unfold localSmall
  apply decide_eq_true
  rintro ⟨prime,ge,block,cost,child⟩
  rcases of_decide_eq_true yes with sm|mem|bad|cost'|comp|outside
  · omega
  · exact mem
  · rw [block] at bad; cases bad
  · rcases cost with neg|pos
    · exact (neg cost'.1).elim
    · exact (cost'.2 pos).elim
  · obtain ⟨gt,lt,dv⟩ := comp
    have alt := (Nat.dvd_prime prime).mp dv
    omega
  · obtain ⟨dp,dv,two,three,out⟩ := outside
    have pd : d.Prime := of_decide_eq_true (List.all_eq_true.mp primes_ok d dp)
    have hd := (Nat.mem_primeFactorsList (by omega : p+1≠0)).mpr ⟨pd,dv⟩
    have c := of_decide_eq_true (List.all_eq_true.mp child d hd)
    rcases c with eq|eq|here
    · exact (two eq).elim
    · exact (three eq).elim
    · exact (out here).elim

theorem small_support {T : Finset ℕ} (state : Root absent T)
    (blockedT : ∀p∈T, blocked p = false) (four : ∀p∈T, 3∣p+1 → 81∣p+1) :
    ∀ p∈T, p≤366 → p∈pool := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp sm
    obtain ⟨pr,p5⟩ := state.support.future_prime _ hp
    have hsmall := (List.all_eq_true.mp localSmall_all) p (List.mem_range.mpr (by omega))
    unfold localSmall at hsmall
    apply (of_decide_eq_true hsmall) ⟨pr,p5,blockedT p hp,by have := four p hp; tauto,?_⟩
    unfold childTest
    apply List.all_eq_true.mpr
    intro c hcl
    apply decide_eq_true
    have hc := Nat.mem_primeFactorsList'.mp hcl
    by_cases c2 : c=2
    · exact Or.inl c2
    by_cases c3 : c=3
    · exact Or.inr (Or.inl c3)
    right; right
    have cp := hc.1
    have dv := hc.2.1
    have member := state.support.children p hp c cp c2 c3 dv
    rcases mem_union.mp member with open_ | ft
    · exact mem_union.mpr (Or.inl (by simpa [absent,O] using open_))
    · have grow := two_mul_le cp c2 pr (by omega) dv
      have cpos := cp.two_le
      exact mem_union.mpr (Or.inr (ih c (by omega) ft (by omega)))

private def supplierOK (p : ℕ) : Bool := decide (367≤p → p.Prime → ¬5∣p+1 → ¬7∣p+1 →
    (¬3∣p+1 ∨ 81∣p+1) → ∀ r∈O∪pool, r∣p+1 → L r≤p)
private def rowParent (r k : ℕ) : Bool :=
  let p := r*k-1
  decide (p<367 ∨ L r≤p ∨ Core243Event.trialReject p = true ∨ 5∣p+1 ∨ 7∣p+1 ∨ (3∣p+1 ∧ ¬81∣p+1))
private def rs : List ℕ := [19,23,31,61,127,151]
private theorem row_all : rs.all (fun r => (List.range 53).all (rowParent r)) = true := by decide +kernel
private theorem supplier_all : (List.range 1000).all supplierOK = true := by
  apply List.all_eq_true.mpr
  intro p hp
  unfold supplierOK
  apply decide_eq_true
  intro small pr no5 no7 cost r ro div
  obtain ⟨k,hk⟩ := div
  have prime : r∈rs := by
    rcases mem_union.mp ro with ho|hs
    · simp [O] at ho
      rcases ho with rfl|rfl|rfl <;> decide
    · simp [pool] at hs
      rcases hs with rfl|rfl|rfl <;> decide
  have rg : 19≤r := by simp [rs] at prime; rcases prime with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have pb := List.mem_range.mp hp
  have bound := Nat.mul_le_mul_right k rg
  have kb : k<53 := by omega
  have step := List.all_eq_true.mp (List.all_eq_true.mp row_all r prime) k (List.mem_range.mpr kb)
  have pid : r*k-1=p := by omega
  unfold rowParent at step
  rw [pid] at step
  have row := of_decide_eq_true step
  have reject : Core243Event.trialReject p ≠ true := fun falseFlag => Core243Event.trialReject_sound falseFlag pr
  rcases row with sm|here|comp|five|seven|bad
  · omega
  · exact here
  · exact (reject comp).elim
  · exact (no5 five).elim
  · exact (no7 seven).elim
  · rcases cost with no|pos
    · exact (no bad.1).elim
    · exact (bad.2 pos).elim

theorem supplier_lower {p r : ℕ} (large : 367≤p) (pr : p.Prime) (no5 : ¬5∣p+1)
    (no7 : ¬7∣p+1) (four : 3∣p+1 → 81∣p+1) (ro : r∈O∪pool) (dv : r∣p+1) : L r ≤ p := by
  by_cases hi : p<1000
  · have yes := (List.all_eq_true.mp supplier_all) p (List.mem_range.mpr hi)
    exact of_decide_eq_true yes large pr no5 no7 (by tauto) r ro dv
  · have : L r ≤1000 := by unfold L; split <;> repeat first | split | omega
    omega

theorem mer_bound {R : Finset ℕ} (all : ∀p∈R, p.Prime ∧ 367≤p ∧ ∃k : ℕ, p+1=2^k) :
    ∏p∈R, BW p ≤ (8192/8188:ℚ) := by
  rw [show (8192/8188:ℚ) = (((8191:ℕ):ℚ)+1)/(((8191:ℕ):ℚ)-3) by norm_num]
  unfold BW
  apply tail_bound R.card R 8191 rfl (by decide) (fun p hp => ?_) (fun p hp q hq lt => ?_)
  · obtain ⟨pr,ge,k,eq⟩ := all p hp
    by_cases big : 13≤k
    · have low := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) big
      norm_num at low; omega
    · have kl : 9≤k := by
        by_contra! low
        have upper := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k≤8)
        norm_num at upper; omega
      have ku : k≤12 := by omega
      interval_cases k <;> norm_num at eq <;> have : p=511 ∨ p=1023 ∨ p=2047 ∨ p=4095 := by omega
      all_goals rcases this with rfl|rfl|rfl|rfl <;> norm_num at pr
  · obtain ⟨_,_,k,pk⟩ := all p hp
    obtain ⟨_,_,l,ql⟩ := all q hq
    have cmp : k<l := by
      by_contra! neg
      have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) neg
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
    rw [pow_succ] at hpow; omega

theorem upper_all : ∀ S ∈ pool.powerset,
    rootW*(∏p∈S,AW p) * ((∏r∈opens S, BW (L r))*(BW 647*(8192/8188:ℚ))) < 1999/1000 := by
  decide +kernel

end ElevenFour


/- A full exclusion of the concentrated residual 4-adic multiplicity using the new forest bound. -/
namespace ElevenFour
open Finset OMA.ElevenRootSupport ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem concentrated_upper {T : Finset ℕ} (state : Root absent T)
    (blockedT : ∀p∈T, blocked p = false) (no5 : ∀p∈T, ¬5∣p+1)
    (four : ∀p∈T, 3∣p+1 → 81∣p+1) : rootW * (∏p∈T, AW p) < 1999/1000 := by
  classical
  let S := T.filter (fun p => p≤366)
  let F := T\S
  have hsT : S⊆T := filter_subset _ _
  have hfT : F⊆T := sdiff_subset
  have poolS : S ⊆ pool := (fun p hp => small_support state blockedT four p (hsT hp) (mem_filter.mp hp).2)
  have fbig (p : ℕ) (hp : p∈F) : 367≤p := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    by_contra! small
    exact out (mem_filter.mpr ⟨mem,by omega⟩)
  have isO : absent.slots.toFinset = O := by decide
  have oF : Disjoint O F := Finset.disjoint_left.mpr (fun q qo qt =>
    Finset.disjoint_left.mp state.support.disjoint (isO ▸ qo) (hfT qt))
  have sF : Disjoint S F := Finset.disjoint_left.mpr (fun q qs qf => (mem_sdiff.mp qf).2 qs)
  have openF : Disjoint (opens S) F := Finset.disjoint_left.mpr (fun p hop hf => by
    rcases mem_union.mp (mem_filter.mp hop).1 with ho|hs
    · exact Finset.disjoint_left.mp oF ho hf
    · exact Finset.disjoint_left.mp sF hs hf)
  have closed : Closed (opens S) F := by
    intro p hp r pr r2 r3 dv
    by_cases rf : r∈F
    · exact mem_union.mpr (Or.inr rf)
    have initial := state.support.children p (hfT hp) r pr r2 r3 dv
    rw [isO] at initial
    apply mem_union.mpr; left
    refine mem_filter.mpr ⟨?_,?_⟩
    · rcases mem_union.mp initial with ro|rt
      · exact mem_union_left _ ro
      · apply mem_union_right
        by_contra miss
        exact rf (mem_sdiff.mpr ⟨rt,miss⟩)
    · intro q hq rdv
      have eq := state.unique p (hfT hp) q (hsT hq) r pr r2 r3 dv rdv
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
  have allOpen (r : ℕ) (hr : r∈opens S) : r∈O∪pool := by
    rcases mem_union.mp (mem_filter.mp hr).1 with ro|rs
    · exact mem_union_left _ ro
    · exact mem_union_right _ (poolS rs)
  have opr (r : ℕ) (hr : r∈opens S) : r.Prime ∧ 5≤r := by
    rcases mem_union.mp (mem_filter.mp hr).1 with ro|rs
    · exact state.support.slots_prime r (List.mem_toFinset.mp (isO ▸ ro))
    · exact state.support.future_prime r (hsT rs)
  have fpr (p : ℕ) (hp : p∈F) := state.support.future_prime _ (hfT hp)
  have no7 (p : ℕ) (hp : p∈F) : ¬7∣p+1 := by
    intro d
    have h := state.support.children p (hfT hp) 7 (by decide) (by decide) (by decide) d
    have absent7 : 7∉T := fun ht => by have := blockedT 7 ht; contradiction
    simpa [absent,absent7] using h
  have smooth : ∀ R⊆F, (∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) → ∏p∈R, BW p ≤ BW 647 := by
    intro R rF form
    have rt : R⊆T := rF.trans hfT
    have low (p : ℕ) (hp : p∈R) : 4≤(p+1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (four p (rt hp) (form p hp).1)
    have counts : 4*R.card ≤ 4 := calc
      _ = ∑ _p∈R,4 := by simp [mul_comm]
      _ ≤ ∑p∈R,(p+1).factorization 3 := Finset.sum_le_sum low
      _ ≤ ∑p∈T,(p+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg rt (fun _ _ _ => Nat.zero_le _)
      _ = _ := state.costs
    have single : R.card≤1 := by omega
    have ge (p : ℕ) (hp : p∈R) : 647≤p := by
      obtain ⟨k,j,eq⟩ := (form p hp).2
      have val : (p+1).factorization 3 = j := by
        rw [eq,Nat.factorization_mul (by positivity) (by positivity)]
        simp [Nat.factorization_pow,Nat.prime_two.factorization,Nat.prime_three.factorization]
      have fourJ : j=4 := by
        have small : (p+1).factorization 3 ≤ 4 := state.support.cost_bound p (rt hp)
        have := low p hp
        omega
      rw [fourJ] at eq
      norm_num at eq
      have kb : 3≤k := by
        by_contra! neg
        have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k≤2)
        norm_num at b
        have := fbig p (rF hp)
        omega
      have kpow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) kb
      norm_num at kpow; omega
    have base : 1≤BW 647 := by norm_num [BW]
    simpa using prod_le_pow_of_card (β := BW) base (fun p hp => ⟨(by
      have hh := ge p hp
      unfold BW
      exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega)))),
      B_anti (by decide : 2≤647) (ge p hp)⟩) single
  have graph := weight_by_roots (opens S) F L (BW 647) (8192/8188) opr fpr openF closed
    (fun p hp q hq => state.unique p (hfT hp) q (hfT hq))
    (fun r _ => by unfold L; split <;> repeat first | split | decide)
    (fun r hr p hp dv => supplier_lower (fbig _ hp) (fpr _ hp).1 (no5 p (hfT hp)) (no7 p hp)
      (four p (hfT hp)) (allOpen _ hr) dv) smooth
    (fun R rf mer => mer_bound (fun p hp => ⟨(fpr _ (rf hp)).1,fbig _ (rf hp),mer p hp⟩))
  have split : S∪F=T := Finset.union_sdiff_of_subset hsT
  rw [←split, Finset.prod_union sF]
  have nonneg : 0≤rootW*(∏ p∈S, AW p) := by unfold rootW AW; positivity
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left graph nonneg).trans_lt (upper_all S (Finset.mem_powerset.mpr poolS))


/-- The four remaining threes in the branch without 37 cannot all occur in a single successor. -/
theorem no_concentrated_four {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : PrimeSupport T)
    (balance : OMA.ElevenCensus.balance a T) (used : Consumed T) (cost : Cost T=5)
    (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    ¬ ∀p∈(T.erase 23).erase 31, 3∣p+1 → 81∣p+1 := by
  intro concentrated
  let F := (T.erase 23).erase 31
  have inc : F⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  have state := absent_support pr balance used cost h23 h31
  have exc (p : ℕ) (hp : p∈F) : blocked p=false := by
    have fixed := (pr _ (inc hp)).2.2
    have n37 : p≠37 := fun eq => no37 (eq ▸ inc hp)
    have n31 := (mem_erase.mp hp).1
    have n23 := (mem_erase.mp (mem_of_mem_erase hp)).1
    simp only [initialFixed,mem_insert,mem_singleton,not_or] at fixed
    simp [blocked,mem_insert,mem_singleton,fixed,n31,n23,n37]
  have upper := concentrated_upper state exc (fun p hp => (used p (inc hp)).1) concentrated
  have E := (OMA.ElevenCensus.absent_root balance cost h23 h31).1
  rw [show (2:ℕ)^(a+1)=2*2^a by rw [pow_succ,Nat.mul_comm]] at E
  have pow : 2048≤2^a := by
    exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 11≤a))
  have L := (ElevenCensusState.from_integer_balance 2048 (2^a) (2^29) 282007899 F pow (by decide)
    (fun p hp => (pr p (inc hp)).1.pos) (by simpa only [F] using E)).1
  have weights : (∏p∈F,ElevenCensusState.W p) = ∏p∈F,AW p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have positive := (pr p (inc hp)).1.pos
    unfold ElevenCensusState.W AW
    field_simp [ne_of_gt (show (0:ℚ)<p by exact_mod_cast positive)]
  rw [weights] at L
  change rootW*(∏p∈F,AW p)<1999/1000 at upper
  unfold rootW at upper
  norm_num at L upper
  linarith only [L,upper]

end ElevenFour


/- Small exact inequalities for the concentrated residual four in the 37-absent root. -/
namespace ElevenTwoNo127
open Finset OMA.ElevenRootSupport ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

abbrev O : Finset ℕ := {19,23,31}
abbrev pool : Finset ℕ := {61,71,151,283,367,487,557,607,683,733}
def blocked (p : ℕ) : Bool := p∈({5,7,11,17,19,23,31,37,43,67,83,127,257,331,661} : Finset ℕ)
def L (r : ℕ) : ℕ := match r with
  | 19 => 1367
  | 23 => 827
  | 31 => 991
  | 61 => 1097
  | 71 => 1277
  | 151 => 4831
  | 283 => 10753
  | 367 => 11743
  | 487 => 15583
  | 557 => 20051
  | 607 => 1213
  | 683 => 2731
  | 733 => 26387
  | _ => 2
def opens (S : Finset ℕ) := (O∪S).filter (fun r => ∀ p∈S, ¬ r∣p+1)
def rootW : ℚ := (2:ℚ)^29/282007899

abbrev Exact (p : ℕ) := 3∣p+1 → 9∣p+1 ∧ ¬27∣p+1
def pureCount (S : Finset ℕ) := (S.filter (fun p => 3∣p+1)).card
def exclusive (S : Finset ℕ) : Prop := ¬(61∈S ∧ 557∈S) ∧ ¬(151∈S ∧ 607∈S) ∧
  ¬(151∈S ∧ 683∈S) ∧ ¬(607∈S ∧ 683∈S)
instance (S : Finset ℕ) : Decidable (exclusive S) := by unfold exclusive; infer_instance
private def childTest (p : ℕ) : Bool :=
  (p+1).primeFactorsList.all (fun q => decide (q=2 ∨ q=3 ∨ q∈O∪pool))
private def localSmall (p : ℕ) : Bool := decide (
    (p.Prime ∧ 5 ≤ p ∧ blocked p = false ∧ (Exact p) ∧
     childTest p = true) → p∈pool)
private def tags : Array ℕ := #[0,0,0,0,0,0,2,0,2,3,2,0,2,7,0,3,2,0,2,0,0,3,2,0,2,5,0,3,2,0,2,0,0,3,2,5,2,0,0,3,2,0,2,0,2,3,2,0,2,7,0,3,2,0,2,5,0,3,2,0,2,0,2,3,2,0,2,0,0,3,2,0,2,37,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,5,2,7,0,3,2,0,2,7,2,3,2,0,2,13,0,3,2,0,2,5,0,3,2,0,2,5,2,3,2,0,2,11,0,3,2,5,2,0,0,3,2,0,2,7,0,3,2,0,2,5,0,3,2,11,2,5,0,3,2,0,2,0,2,3,2,0,2,79,0,3,2,0,2,41,0,3,2,0,2,13,2,3,2,0,2,5,0,3,2,5,2,7,0,3,2,0,2,11,0,3,2,0,2,97,0,3,2,11,2,5,0,3,2,0,2,5,2,3,2,0,2,53,0,3,2,0,2,7,0,3,2,0,2,7,2,3,2,0,2,5,0,3,2,13,2,5,0,3,2,0,2,11,0,3,2,0,2,13,0,3,2,7,2,11,0,3,2,0,2,7,2,3,2,0,2,5,0,3,2,0,2,17,0,3,2,0,2,139,2,3,2,0,2,0,0,3,2,7,2,17,0,3,2,0,2,5,0,3,2,0,2,7,0,3,2,5,2,7,0,3,2,0,2,157,2,3,2,0,2,11,0,3,2,0,2,5,0,3,2,0,2,0,2,3,2,0,2,13,0,3,2,11,2,7,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,5,2,19,0,3,2,0,2,0,2,3,2,0,2,11,0,3,2,0,2,5,0,3,2,0,2,5,2,3,2,0,2,17,0,3,2,5,2,199,0,3,2,0,2,13,0,3,2,0,2,5,0,3,2,7,2,5,0,3,2,0,2,211,2,3,2,0,2,7,0,3,2,0,2,7,0,3,2,0,2,5,2,3,2,0,2,5,0,3,2,5,2,11,0,3,2,0,2,229,0,3,2,0,2,29,0,3,2,13,2,7,0,3,2,0,2,5,2,3,2,0,2,13,0,3,2,0,2,0,0,3,2,0,2,17,2,3,2,0,2,5,0,3,2,7,2,5,0,3,2,0,2,7,0,3,2,0,2,11,0,3,2,29,2,131,0,3,2,0,2,23,2,3,2,0,2,5,0,3,2,0,2,271,0,3,2,0,2,137,2,3,2,0,2,7,0,3,2,0,2,13,0,3,2,0,2,5,0,3,2,0,2,11,0,3,2,5,2,17,0,3,2,0,2,11,2,3,2,0,2,19,0,3,2,0,2,5,0,3,2,0,2,7,2,3,2,0,2,0,0,3,2,13,2,307,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,17,2,79,0,3,2,0,2,7,2,3,2,0,2,7,0,3,2,0,2,11,0,3,2,0,2,5,2,3,2,0,2,0,0,3,2,5,2,23,0,3,2,0,2,337,0,3,2,0,2,7,0,3,2,0,2,5,0,3,2,0,2,173,2,3,2,0,2,17,0,3,2,0,2,19,0,3,2,0,2,5,2,3,2,0,2,5,0,3,2,5,2,7,0,3,2,0,2,7,0,3,2,0,2,0,0,3,2,11,2,5,0,3,2,0,2,5,2,3,2,0,2]
private def primes : List ℕ := [5,7,11,13,17,29,37,41,53,79,97,131,137,139,157,173,199,211,229,271,307,337]
private theorem primes_ok : primes.all (fun p => decide p.Prime) = true := by decide +kernel
private def witnessOK (p : ℕ) : Bool :=
  let d := tags[p]?.getD 0
  decide (p<5 ∨ p∈pool ∨ blocked p=true ∨ (¬ Exact p) ∨ (1<d ∧ d<p ∧ d∣p) ∨
    (d∈primes ∧ d∣p+1 ∧ d≠2 ∧ d≠3 ∧ d∉O∪pool))
private theorem witness_all : (List.range 751).all witnessOK = true := by decide +kernel
private theorem localSmall_all : (List.range 751).all localSmall = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have yes := List.all_eq_true.mp witness_all p hp
  let d := tags[p]?.getD 0
  unfold witnessOK at yes
  unfold localSmall
  apply decide_eq_true
  rintro ⟨prime,ge,block,cost,child⟩
  rcases of_decide_eq_true yes with sm|mem|bad|cost'|comp|outside
  · omega
  · exact mem
  · rw [block] at bad; cases bad
  · exact (cost' cost).elim
  · obtain ⟨gt,lt,dv⟩ := comp
    have alt := (Nat.dvd_prime prime).mp dv
    omega
  · obtain ⟨dp,dv,two,three,out⟩ := outside
    have pd : d.Prime := of_decide_eq_true (List.all_eq_true.mp primes_ok d dp)
    have hd := (Nat.mem_primeFactorsList (by omega : p+1≠0)).mpr ⟨pd,dv⟩
    have c := of_decide_eq_true (List.all_eq_true.mp child d hd)
    rcases c with eq|eq|here
    · exact (two eq).elim
    · exact (three eq).elim
    · exact (out here).elim

theorem small_support {T : Finset ℕ} (state : Root absent T)
    (blockedT : ∀p∈T, blocked p = false) (four : ∀p∈T, Exact p) :
    ∀ p∈T, p≤750 → p∈pool := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp sm
    obtain ⟨pr,p5⟩ := state.support.future_prime _ hp
    have hsmall := (List.all_eq_true.mp localSmall_all) p (List.mem_range.mpr (by omega))
    unfold localSmall at hsmall
    apply (of_decide_eq_true hsmall) ⟨pr,p5,blockedT p hp,four p hp,?_⟩
    unfold childTest
    apply List.all_eq_true.mpr
    intro c hcl
    apply decide_eq_true
    have hc := Nat.mem_primeFactorsList'.mp hcl
    by_cases c2 : c=2
    · exact Or.inl c2
    by_cases c3 : c=3
    · exact Or.inr (Or.inl c3)
    right; right
    have cp := hc.1
    have dv := hc.2.1
    have member := state.support.children p hp c cp c2 c3 dv
    rcases mem_union.mp member with open_ | ft
    · exact mem_union.mpr (Or.inl (by simpa [absent,O] using open_))
    · have grow := two_mul_le cp c2 pr (by omega) dv
      have cpos := cp.two_le
      exact mem_union.mpr (Or.inr (ih c (by omega) ft (by omega)))

private def rs : List ℕ := [19,23,31,61,71,151,283,367,487,557,607,683,733]
private def parentTags : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,2,5,2,3,2,0,2,13,0,3,2,0,2,7,0,3,2,0,2,11,2,3,2,0,2,17,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5,0,3,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,7,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,3,0,5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,17,2,3,2,0,2,7,0,3,2,11,2,5,0,3,2,0,2,5,0,3,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,2,31,2,3,2,0,2,17,0,3,2,11,2,5,0,3,2,0,2,7,0,3,2,0,2,5,0,3,2,61,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,2,5,2,3,2,0,2,11,0,3,2,5,2,41,0,3,2,0,2,7,0,3,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,0,3,2,0,2,5,2,3,2,0,2,17,0,3,2,5,2,5,0,3,2,0,2,11,0,3,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,17,2,0,2,3,2,5,2,0,2,3,0,7,2,5,2,3,0,11,2,0,2,3,0,5,2,0,2,3,0,29,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,3,2,0,2,11,2,3,2,0,2,31,0,3,2,79,2,107,0,3,2,0,2,17,0,3,2,0,2,5,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def parentPrimes : List ℕ := [5,7,11,17]
private theorem listedPrime : parentPrimes.all (fun q => decide q.Prime) = true := by decide +kernel
private def rowParent (r k : ℕ) : Bool :=
  let p := r*k-1
  let d := parentTags[rs.idxOf r * 73+k]?.getD 0
  decide (p<751 ∨ L r≤p ∨ ¬ Exact p ∨ (1<d ∧ d<p ∧ d∣p) ∨
    (d∈parentPrimes ∧ d≠2 ∧ d≠3 ∧ d∣p+1 ∧ ((d≤750 ∧ d∉O∪pool) ∨ d*d∣p+1)))
private theorem row_all : rs.all (fun r => (List.range 73).all (rowParent r)) = true := by decide +kernel
private theorem listed_roots : ∀ r∈O∪pool, r∈rs ∧ 2≤L r ∧ L r<73*r := by decide +kernel

theorem supplier_lower {T : Finset ℕ} (state : Root absent T) (blockedT : ∀p∈T, blocked p=false)
    (two : ∀p∈T, Exact p) {p r : ℕ} (hp : p∈T) (large : 751≤p) (ro : r∈O∪pool) (dv : r∣p+1) : L r≤p := by
  by_contra! under
  obtain ⟨k,hk⟩ := dv
  obtain ⟨lr,_,bound⟩ := listed_roots r ro
  have kb : k<73 := by
    by_contra! high
    have le := Nat.mul_le_mul_left r high
    rw [Nat.mul_comm r 73,←hk] at le
    omega
  have checked := List.all_eq_true.mp (List.all_eq_true.mp row_all r lr) k (List.mem_range.mpr kb)
  unfold rowParent at checked
  rw [show r*k-1=p by omega] at checked
  let d := parentTags[rs.idxOf r*73+k]?.getD 0
  rcases of_decide_eq_true checked with sm|end_|cost|co|obj
  · omega
  · omega
  · exact cost (two p hp)
  · have alt := (Nat.dvd_prime (state.support.future_prime p hp).1).mp co.2.2
    omega
  · obtain ⟨dp,d2,d3,div,reason⟩ := obj
    have prime : d.Prime := of_decide_eq_true (List.all_eq_true.mp listedPrime d dp)
    rcases reason with ⟨sm,out⟩|sq
    · have child := state.support.children p hp d prime d2 d3 div
      rcases mem_union.mp child with op|future
      · exact out (mem_union_left _ (by simpa [absent,O] using op))
      · exact out (mem_union_right _ (small_support state blockedT two d future sm))
    · exact state.support.square_free_supply p hp d prime d2 d3 sq

theorem floor_two {r : ℕ} (hr : r∈O∪pool) : 2≤L r := (listed_roots r hr).2.1

def mc : ℚ := (Core243Large.mt 750).val
theorem mer_bound {R : Finset ℕ} (all : ∀p∈R,p.Prime ∧ 751≤p ∧ ∃k : ℕ,p+1=2^k) :
    ∏p∈R,BW p ≤ mc := Core243Large.mersenne_large 750 R (fun p hp => (all p hp).1)
      (fun p hp => (all p hp).2.2) (fun p hp => (all p hp).2.1)

theorem upper_all : ∀ S ∈ pool.powerset, exclusive S →
  rootW*(∏p∈S,AW p)*((∏r∈opens S,BW (L r))*((BW 1151)^(2-pureCount S)*mc)) < 199999/100000 := by decide +kernel
end ElevenTwoNo127


/- A finite root exclusion for the residual 2+2 pattern in the absence of 127. -/
namespace ElevenTwoNo127
open Finset OMA.ElevenRootSupport ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem two_upper {T : Finset ℕ} (state : Root absent T)
    (blockedT : ∀p∈T, blocked p = false) (no5 : ∀p∈T, ¬5∣p+1)
    (four : ∀p∈T, 3∣p+1 → 9∣p+1 ∧ ¬27∣p+1) : rootW * (∏p∈T, AW p) < 199999/100000 := by
  classical
  let S := T.filter (fun p => p≤750)
  let F := T\S
  have hsT : S⊆T := filter_subset _ _
  have hfT : F⊆T := sdiff_subset
  have poolS : S ⊆ pool := (fun p hp => small_support state blockedT four p (hsT hp) (mem_filter.mp hp).2)
  have fbig (p : ℕ) (hp : p∈F) : 751≤p := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    by_contra! small
    exact out (mem_filter.mpr ⟨mem,by omega⟩)
  have isO : absent.slots.toFinset = O := by decide
  have oF : Disjoint O F := Finset.disjoint_left.mpr (fun q qo qt =>
    Finset.disjoint_left.mp state.support.disjoint (isO ▸ qo) (hfT qt))
  have sF : Disjoint S F := Finset.disjoint_left.mpr (fun q qs qf => (mem_sdiff.mp qf).2 qs)
  have openF : Disjoint (opens S) F := Finset.disjoint_left.mpr (fun p hop hf => by
    rcases mem_union.mp (mem_filter.mp hop).1 with ho|hs
    · exact Finset.disjoint_left.mp oF ho hf
    · exact Finset.disjoint_left.mp sF hs hf)
  have closed : Closed (opens S) F := by
    intro p hp r pr r2 r3 dv
    by_cases rf : r∈F
    · exact mem_union.mpr (Or.inr rf)
    have initial := state.support.children p (hfT hp) r pr r2 r3 dv
    rw [isO] at initial
    apply mem_union.mpr; left
    refine mem_filter.mpr ⟨?_,?_⟩
    · rcases mem_union.mp initial with ro|rt
      · exact mem_union_left _ ro
      · apply mem_union_right
        by_contra miss
        exact rf (mem_sdiff.mpr ⟨rt,miss⟩)
    · intro q hq rdv
      have eq := state.unique p (hfT hp) q (hsT hq) r pr r2 r3 dv rdv
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
  have allOpen (r : ℕ) (hr : r∈opens S) : r∈O∪pool := by
    rcases mem_union.mp (mem_filter.mp hr).1 with ro|rs
    · exact mem_union_left _ ro
    · exact mem_union_right _ (poolS rs)
  have opr (r : ℕ) (hr : r∈opens S) : r.Prime ∧ 5≤r := by
    rcases mem_union.mp (mem_filter.mp hr).1 with ro|rs
    · exact state.support.slots_prime r (List.mem_toFinset.mp (isO ▸ ro))
    · exact state.support.future_prime r (hsT rs)
  have fpr (p : ℕ) (hp : p∈F) := state.support.future_prime _ (hfT hp)
  have exclusiveS : exclusive S := by
    have excl (p q r : ℕ) (ne : p≠q) (rr : r.Prime) (r5 : 5≤r) (dp : r∣p+1) (dq : r∣q+1) :
        ¬(p∈S ∧ q∈S) := fun ⟨ps,qs⟩ => ne (state.unique p (hsT ps) q (hsT qs) r rr (by omega) (by omega) dp dq)
    exact ⟨excl 61 557 31 (by decide) (by decide) (by decide) (by decide) (by decide),
      excl 151 607 19 (by decide) (by decide) (by decide) (by decide) (by decide),
      excl 151 683 19 (by decide) (by decide) (by decide) (by decide) (by decide),
      excl 607 683 19 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have smooth : ∀ R⊆F, (∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) →
      ∏p∈R,BW p ≤ (BW 1151)^(2-pureCount S) := by
    intro R rF form
    have rt : R⊆T := rF.trans hfT
    let V := S.filter (fun p => 3∣p+1)
    have vr : Disjoint V R := Finset.disjoint_left.mpr (fun p vp rp =>
      Finset.disjoint_left.mp sF (mem_filter.mp vp).1 (rF rp))
    have sub : V∪R⊆T := fun p hp => (mem_union.mp hp).elim (fun vp => hsT (mem_filter.mp vp).1) (fun rp => rt rp)
    have low (p : ℕ) (hp : p∈V∪R) : 2≤(p+1).factorization 3 := by
      have dv : 3∣p+1 := (mem_union.mp hp).elim (fun vp => (mem_filter.mp vp).2) (fun rp => (form p rp).1)
      exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (four p (sub hp) dv).1
    have counts : 2*(V.card+R.card) ≤ 4 := calc
      _ = ∑ _p∈V∪R,2 := by simp [Finset.card_union_of_disjoint vr,mul_comm]
      _ ≤ ∑p∈V∪R,(p+1).factorization 3 := Finset.sum_le_sum low
      _ ≤ ∑p∈T,(p+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := state.costs
    have single : R.card≤2-pureCount S := by change R.card≤2-V.card; omega
    have ge (p : ℕ) (hp : p∈R) : 1151≤p := by
      obtain ⟨k,j,eq⟩ := (form p hp).2
      have val : (p+1).factorization 3 = j := by
        rw [eq,Nat.factorization_mul (by positivity) (by positivity)]
        simp [Nat.factorization_pow,Nat.prime_two.factorization,Nat.prime_three.factorization]
      have fourJ : j=2 := by
        obtain ⟨nine,not27⟩ := four p (rt hp) (form p hp).1
        have h2 : 2≤(p+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp nine
        have h3 : ¬3≤(p+1).factorization 3 := fun big => not27 ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr big)
        omega
      rw [fourJ] at eq
      norm_num at eq
      have kb : 7≤k := by
        by_contra! neg
        have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k≤6)
        norm_num at b
        have := fbig p (rF hp)
        omega
      have kpow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) kb
      norm_num at kpow; omega
    have base : 1≤BW 1151 := by norm_num [BW]
    simpa using prod_le_pow_of_card (β := BW) base (fun p hp => ⟨(by
      have hh := ge p hp
      unfold BW
      exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega)))),
      B_anti (by decide : 2≤1151) (ge p hp)⟩) single
  have graph := weight_by_roots (opens S) F L ((BW 1151)^(2-pureCount S)) mc opr fpr openF closed
    (fun p hp q hq => state.unique p (hfT hp) q (hfT hq)) (fun r hr => floor_two (allOpen r hr))
    (fun r hr p hp dv => supplier_lower state blockedT four (hfT hp) (fbig p hp) (allOpen r hr) dv) smooth
    (fun R rf mer => mer_bound (fun p hp => ⟨(fpr _ (rf hp)).1,fbig _ (rf hp),mer p hp⟩))
  have split : S∪F=T := Finset.union_sdiff_of_subset hsT
  rw [←split, Finset.prod_union sF]
  have nonneg : 0≤rootW*(∏ p∈S, AW p) := by unfold rootW AW; positivity
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left graph nonneg).trans_lt (upper_all S (Finset.mem_powerset.mpr poolS) exclusiveS)


/-- Two remaining successors receiving two factors of three each force the additional prime 127. -/
theorem requires_127 {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : PrimeSupport T)
    (balance : OMA.ElevenCensus.balance a T) (used : Consumed T) (cost : Cost T=5)
    (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    (∀p∈(T.erase 23).erase 31, Exact p) → 127∈(T.erase 23).erase 31 := by
  intro concentrated
  by_contra no127
  let F := (T.erase 23).erase 31
  have inc : F⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  have state := absent_support pr balance used cost h23 h31
  have exc (p : ℕ) (hp : p∈F) : blocked p=false := by
    have fixed := (pr _ (inc hp)).2.2
    have n37 : p≠37 := fun eq => no37 (eq ▸ inc hp)
    have n127 : p≠127 := fun eq => no127 (eq ▸ hp)
    have n31 := (mem_erase.mp hp).1
    have n23 := (mem_erase.mp (mem_of_mem_erase hp)).1
    simp only [initialFixed,mem_insert,mem_singleton,not_or] at fixed
    simp [blocked,mem_insert,mem_singleton,fixed,n31,n23,n37,n127]
  have upper := two_upper state exc (fun p hp => (used p (inc hp)).1) concentrated
  have E := (OMA.ElevenCensus.absent_root balance cost h23 h31).1
  rw [show (2:ℕ)^(a+1)=2*2^a by rw [pow_succ,Nat.mul_comm]] at E
  have pow : 1048576≤2^a := by
    exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 20≤a))
  have L := (ElevenCensusState.from_integer_balance 1048576 (2^a) (2^29) 282007899 F pow (by decide)
    (fun p hp => (pr p (inc hp)).1.pos) (by simpa only [F] using E)).1
  have weights : (∏p∈F,ElevenCensusState.W p) = ∏p∈F,AW p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have positive := (pr p (inc hp)).1.pos
    unfold ElevenCensusState.W AW
    field_simp [ne_of_gt (show (0:ℚ)<p by exact_mod_cast positive)]
  rw [weights] at L
  change rootW*(∏p∈F,AW p)<199999/100000 at upper
  unfold rootW at upper
  norm_num at L upper
  linarith only [L,upper]

end ElevenTwoNo127


/- Small exact inequalities for the concentrated residual four in the 37-absent root. -/
namespace ElevenTwoNo61
open Finset OMA.ElevenRootSupport ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

abbrev O : Finset ℕ := {19,23,31}
abbrev pool : Finset ℕ := {71,127,151,283}
def blocked (p : ℕ) : Bool := p∈({5,7,11,17,19,23,31,37,43,67,61,83,257,331,661} : Finset ℕ)
def L (r : ℕ) : ℕ := match r with
  | 19 => 607
  | 23 => 367
  | 31 => 557
  | 71 => 1277
  | 127 => 1500
  | 151 => 1500
  | 283 => 1500
  | _ => 2
def opens (S : Finset ℕ) := (O∪S).filter (fun r => ∀ p∈S, ¬ r∣p+1)
def rootW : ℚ := (2:ℚ)^29/282007899

abbrev Exact (p : ℕ) := 3∣p+1 → 9∣p+1 ∧ ¬27∣p+1
def pureCount (S : Finset ℕ) := (S.filter (fun p => 3∣p+1)).card
def exclusive (_S : Finset ℕ) : Prop := True
instance (S : Finset ℕ) : Decidable (exclusive S) := by unfold exclusive; infer_instance
private def childTest (p : ℕ) : Bool :=
  (p+1).primeFactorsList.all (fun q => decide (q=2 ∨ q=3 ∨ q∈O∪pool))
private def localSmall (p : ℕ) : Bool := decide (
    (p.Prime ∧ 5 ≤ p ∧ blocked p = false ∧ (Exact p) ∧
     childTest p = true) → p∈pool)
private def tags : Array ℕ := #[0,0,0,0,0,0,2,0,2,3,2,0,2,7,0,3,2,0,2,0,0,3,2,0,2,5,0,3,2,0,2,0,0,3,2,5,2,0,0,3,2,0,2,0,2,3,2,0,2,7,0,3,2,0,2,5,0,3,2,0,2,0,2,3,2,0,2,0,0,3,2,0,2,37,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,5,2,7,0,3,2,0,2,7,2,3,2,0,2,13,0,3,2,0,2,5,0,3,2,0,2,5,2,3,2,0,2,11,0,3,2,5,2,0,0,3,2,0,2,7,0,3,2,0,2,5,0,3,2,11,2,5,0,3,2,0,2,0,2,3,2,0,2,79,0,3,2,0,2,41,0,3,2,0,2,13,2,3,2,0,2,5,0,3,2,5,2,7,0,3,2,0,2,11,0,3,2,0,2,97,0,3,2,11,2,5,0,3,2,0,2,5,2,3,2,0,2,53,0,3,2,0,2,7,0,3,2,0,2,7,2,3,2,0,2,5,0,3,2,13,2,5,0,3,2,0,2,11,0,3,2,0,2,13,0,3,2,7,2,11,0,3,2,0,2,7,2,3,2,0,2,5,0,3,2,0,2,17,0,3,2,0,2,139,2,3,2,0,2,0,0,3,2,7,2,17,0,3,2,0,2,5,0,3,2,0,2,7,0,3,2,5,2,7,0,3,2,0,2,157,2,3,2,0,2,11,0,3,2,0,2,5,0,3,2,0,2,0,2,3,2,0,2,13,0,3,2,11,2,7,0,3,2,0,2,5,0,3,2,0,2,5,0,3,2,5,2,19,0,3,2,0,2]
private def primes : List ℕ := [5,7,11,13,17,37,41,53,79,97,139,157]
private theorem primes_ok : primes.all (fun p => decide p.Prime) = true := by decide +kernel
private def witnessOK (p : ℕ) : Bool :=
  let d := tags[p]?.getD 0
  decide (p<5 ∨ p∈pool ∨ blocked p=true ∨ (¬ Exact p) ∨ (1<d ∧ d<p ∧ d∣p) ∨
    (d∈primes ∧ d∣p+1 ∧ d≠2 ∧ d≠3 ∧ d∉O∪pool))
private theorem witness_all : (List.range 367).all witnessOK = true := by decide +kernel
private theorem localSmall_all : (List.range 367).all localSmall = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have yes := List.all_eq_true.mp witness_all p hp
  let d := tags[p]?.getD 0
  unfold witnessOK at yes
  unfold localSmall
  apply decide_eq_true
  rintro ⟨prime,ge,block,cost,child⟩
  rcases of_decide_eq_true yes with sm|mem|bad|cost'|comp|outside
  · omega
  · exact mem
  · rw [block] at bad; cases bad
  · exact (cost' cost).elim
  · obtain ⟨gt,lt,dv⟩ := comp
    have alt := (Nat.dvd_prime prime).mp dv
    omega
  · obtain ⟨dp,dv,two,three,out⟩ := outside
    have pd : d.Prime := of_decide_eq_true (List.all_eq_true.mp primes_ok d dp)
    have hd := (Nat.mem_primeFactorsList (by omega : p+1≠0)).mpr ⟨pd,dv⟩
    have c := of_decide_eq_true (List.all_eq_true.mp child d hd)
    rcases c with eq|eq|here
    · exact (two eq).elim
    · exact (three eq).elim
    · exact (out here).elim

theorem small_support {T : Finset ℕ} (state : Root absent T)
    (blockedT : ∀p∈T, blocked p = false) (four : ∀p∈T, Exact p) :
    ∀ p∈T, p≤366 → p∈pool := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp sm
    obtain ⟨pr,p5⟩ := state.support.future_prime _ hp
    have hsmall := (List.all_eq_true.mp localSmall_all) p (List.mem_range.mpr (by omega))
    unfold localSmall at hsmall
    apply (of_decide_eq_true hsmall) ⟨pr,p5,blockedT p hp,four p hp,?_⟩
    unfold childTest
    apply List.all_eq_true.mpr
    intro c hcl
    apply decide_eq_true
    have hc := Nat.mem_primeFactorsList'.mp hcl
    by_cases c2 : c=2
    · exact Or.inl c2
    by_cases c3 : c=3
    · exact Or.inr (Or.inl c3)
    right; right
    have cp := hc.1
    have dv := hc.2.1
    have member := state.support.children p hp c cp c2 c3 dv
    rcases mem_union.mp member with open_ | ft
    · exact mem_union.mpr (Or.inl (by simpa [absent,O] using open_))
    · have grow := two_mul_le cp c2 pr (by omega) dv
      have cpos := cp.two_le
      exact mem_union.mpr (Or.inr (ih c (by omega) ft (by omega)))

private def rs : List ℕ := [19,23,31,71,127,151,283]
private def parentTags : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,3,2,0,2,17,0,3,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,7,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,5,2,0,2,3,0,5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,2,5,2,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,2,0,2,17,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def parentPrimes : List ℕ := [5,7]
private theorem listedPrime : parentPrimes.all (fun q => decide q.Prime) = true := by decide +kernel
private def rowParent (r k : ℕ) : Bool :=
  let p := r*k-1
  let d := parentTags[rs.idxOf r * 73+k]?.getD 0
  decide (p<367 ∨ L r≤p ∨ ¬ Exact p ∨ (1<d ∧ d<p ∧ d∣p) ∨
    (d∈parentPrimes ∧ d≠2 ∧ d≠3 ∧ d∣p+1 ∧ ((d≤366 ∧ d∉O∪pool) ∨ d*d∣p+1)))
private theorem row_all : rs.all (fun r => (List.range 73).all (rowParent r)) = true := by decide +kernel
private theorem listed_roots : ∀ r∈O∪pool, r∈rs ∧ 2≤L r ∧ L r<73*r := by decide +kernel

theorem supplier_lower {T : Finset ℕ} (state : Root absent T) (blockedT : ∀p∈T, blocked p=false)
    (two : ∀p∈T, Exact p) {p r : ℕ} (hp : p∈T) (large : 367≤p) (ro : r∈O∪pool) (dv : r∣p+1) : L r≤p := by
  by_contra! under
  obtain ⟨k,hk⟩ := dv
  obtain ⟨lr,_,bound⟩ := listed_roots r ro
  have kb : k<73 := by
    by_contra! high
    have le := Nat.mul_le_mul_left r high
    rw [Nat.mul_comm r 73,←hk] at le
    omega
  have checked := List.all_eq_true.mp (List.all_eq_true.mp row_all r lr) k (List.mem_range.mpr kb)
  unfold rowParent at checked
  rw [show r*k-1=p by omega] at checked
  let d := parentTags[rs.idxOf r*73+k]?.getD 0
  rcases of_decide_eq_true checked with sm|end_|cost|co|obj
  · omega
  · omega
  · exact cost (two p hp)
  · have alt := (Nat.dvd_prime (state.support.future_prime p hp).1).mp co.2.2
    omega
  · obtain ⟨dp,d2,d3,div,reason⟩ := obj
    have prime : d.Prime := of_decide_eq_true (List.all_eq_true.mp listedPrime d dp)
    rcases reason with ⟨sm,out⟩|sq
    · have child := state.support.children p hp d prime d2 d3 div
      rcases mem_union.mp child with op|future
      · exact out (mem_union_left _ (by simpa [absent,O] using op))
      · exact out (mem_union_right _ (small_support state blockedT two d future sm))
    · exact state.support.square_free_supply p hp d prime d2 d3 sq

theorem floor_two {r : ℕ} (hr : r∈O∪pool) : 2≤L r := (listed_roots r hr).2.1

def mc : ℚ := (Core243Large.mt 366).val
theorem mer_bound {R : Finset ℕ} (all : ∀p∈R,p.Prime ∧ 367≤p ∧ ∃k : ℕ,p+1=2^k) :
    ∏p∈R,BW p ≤ mc := Core243Large.mersenne_large 366 R (fun p hp => (all p hp).1)
      (fun p hp => (all p hp).2.2) (fun p hp => (all p hp).2.1)

theorem upper_all : ∀ S ∈ pool.powerset, exclusive S →
  rootW*(∏p∈S,AW p)*((∏r∈opens S,BW (L r))*((BW 575)^(2-pureCount S)*mc)) < 199999/100000 := by decide +kernel
end ElevenTwoNo61


/- A finite root exclusion for the residual 2+2 pattern in the absence of 127. -/
namespace ElevenTwoNo61
open Finset OMA.ElevenRootSupport ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem two_upper {T : Finset ℕ} (state : Root absent T)
    (blockedT : ∀p∈T, blocked p = false) (no5 : ∀p∈T, ¬5∣p+1)
    (four : ∀p∈T, 3∣p+1 → 9∣p+1 ∧ ¬27∣p+1) : rootW * (∏p∈T, AW p) < 199999/100000 := by
  classical
  let S := T.filter (fun p => p≤366)
  let F := T\S
  have hsT : S⊆T := filter_subset _ _
  have hfT : F⊆T := sdiff_subset
  have poolS : S ⊆ pool := (fun p hp => small_support state blockedT four p (hsT hp) (mem_filter.mp hp).2)
  have fbig (p : ℕ) (hp : p∈F) : 367≤p := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    by_contra! small
    exact out (mem_filter.mpr ⟨mem,by omega⟩)
  have isO : absent.slots.toFinset = O := by decide
  have oF : Disjoint O F := Finset.disjoint_left.mpr (fun q qo qt =>
    Finset.disjoint_left.mp state.support.disjoint (isO ▸ qo) (hfT qt))
  have sF : Disjoint S F := Finset.disjoint_left.mpr (fun q qs qf => (mem_sdiff.mp qf).2 qs)
  have openF : Disjoint (opens S) F := Finset.disjoint_left.mpr (fun p hop hf => by
    rcases mem_union.mp (mem_filter.mp hop).1 with ho|hs
    · exact Finset.disjoint_left.mp oF ho hf
    · exact Finset.disjoint_left.mp sF hs hf)
  have closed : Closed (opens S) F := by
    intro p hp r pr r2 r3 dv
    by_cases rf : r∈F
    · exact mem_union.mpr (Or.inr rf)
    have initial := state.support.children p (hfT hp) r pr r2 r3 dv
    rw [isO] at initial
    apply mem_union.mpr; left
    refine mem_filter.mpr ⟨?_,?_⟩
    · rcases mem_union.mp initial with ro|rt
      · exact mem_union_left _ ro
      · apply mem_union_right
        by_contra miss
        exact rf (mem_sdiff.mpr ⟨rt,miss⟩)
    · intro q hq rdv
      have eq := state.unique p (hfT hp) q (hsT hq) r pr r2 r3 dv rdv
      exact (mem_sdiff.mp hp).2 (eq ▸ hq)
  have allOpen (r : ℕ) (hr : r∈opens S) : r∈O∪pool := by
    rcases mem_union.mp (mem_filter.mp hr).1 with ro|rs
    · exact mem_union_left _ ro
    · exact mem_union_right _ (poolS rs)
  have opr (r : ℕ) (hr : r∈opens S) : r.Prime ∧ 5≤r := by
    rcases mem_union.mp (mem_filter.mp hr).1 with ro|rs
    · exact state.support.slots_prime r (List.mem_toFinset.mp (isO ▸ ro))
    · exact state.support.future_prime r (hsT rs)
  have fpr (p : ℕ) (hp : p∈F) := state.support.future_prime _ (hfT hp)
  have exclusiveS : exclusive S := True.intro
  have smooth : ∀ R⊆F, (∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) →
      ∏p∈R,BW p ≤ (BW 575)^(2-pureCount S) := by
    intro R rF form
    have rt : R⊆T := rF.trans hfT
    let V := S.filter (fun p => 3∣p+1)
    have vr : Disjoint V R := Finset.disjoint_left.mpr (fun p vp rp =>
      Finset.disjoint_left.mp sF (mem_filter.mp vp).1 (rF rp))
    have sub : V∪R⊆T := fun p hp => (mem_union.mp hp).elim (fun vp => hsT (mem_filter.mp vp).1) (fun rp => rt rp)
    have low (p : ℕ) (hp : p∈V∪R) : 2≤(p+1).factorization 3 := by
      have dv : 3∣p+1 := (mem_union.mp hp).elim (fun vp => (mem_filter.mp vp).2) (fun rp => (form p rp).1)
      exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (four p (sub hp) dv).1
    have counts : 2*(V.card+R.card) ≤ 4 := calc
      _ = ∑ _p∈V∪R,2 := by simp [Finset.card_union_of_disjoint vr,mul_comm]
      _ ≤ ∑p∈V∪R,(p+1).factorization 3 := Finset.sum_le_sum low
      _ ≤ ∑p∈T,(p+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := state.costs
    have single : R.card≤2-pureCount S := by change R.card≤2-V.card; omega
    have ge (p : ℕ) (hp : p∈R) : 575≤p := by
      obtain ⟨k,j,eq⟩ := (form p hp).2
      have val : (p+1).factorization 3 = j := by
        rw [eq,Nat.factorization_mul (by positivity) (by positivity)]
        simp [Nat.factorization_pow,Nat.prime_two.factorization,Nat.prime_three.factorization]
      have fourJ : j=2 := by
        obtain ⟨nine,not27⟩ := four p (rt hp) (form p hp).1
        have h2 : 2≤(p+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp nine
        have h3 : ¬3≤(p+1).factorization 3 := fun big => not27 ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr big)
        omega
      rw [fourJ] at eq
      norm_num at eq
      have kb : 6≤k := by
        by_contra! neg
        have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k≤5)
        norm_num at b
        have := fbig p (rF hp)
        omega
      have kpow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) kb
      norm_num at kpow; omega
    have base : 1≤BW 575 := by norm_num [BW]
    simpa using prod_le_pow_of_card (β := BW) base (fun p hp => ⟨(by
      have hh := ge p hp
      unfold BW
      exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega)))),
      B_anti (by decide : 2≤575) (ge p hp)⟩) single
  have graph := weight_by_roots (opens S) F L ((BW 575)^(2-pureCount S)) mc opr fpr openF closed
    (fun p hp q hq => state.unique p (hfT hp) q (hfT hq)) (fun r hr => floor_two (allOpen r hr))
    (fun r hr p hp dv => supplier_lower state blockedT four (hfT hp) (fbig p hp) (allOpen r hr) dv) smooth
    (fun R rf mer => mer_bound (fun p hp => ⟨(fpr _ (rf hp)).1,fbig _ (rf hp),mer p hp⟩))
  have split : S∪F=T := Finset.union_sdiff_of_subset hsT
  rw [←split, Finset.prod_union sF]
  have nonneg : 0≤rootW*(∏ p∈S, AW p) := by unfold rootW AW; positivity
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_left graph nonneg).trans_lt (upper_all S (Finset.mem_powerset.mpr poolS) exclusiveS)


/-- Two remaining successors receiving two factors of three each force the additional prime 127. -/
theorem requires_61 {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : PrimeSupport T)
    (balance : OMA.ElevenCensus.balance a T) (used : Consumed T) (cost : Cost T=5)
    (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) :
    (∀p∈(T.erase 23).erase 31, Exact p) → 61∈(T.erase 23).erase 31 := by
  intro concentrated
  by_contra no61
  let F := (T.erase 23).erase 31
  have inc : F⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  have state := absent_support pr balance used cost h23 h31
  have exc (p : ℕ) (hp : p∈F) : blocked p=false := by
    have fixed := (pr _ (inc hp)).2.2
    have n37 : p≠37 := fun eq => no37 (eq ▸ inc hp)
    have n61 : p≠61 := fun eq => no61 (eq ▸ hp)
    have n31 := (mem_erase.mp hp).1
    have n23 := (mem_erase.mp (mem_of_mem_erase hp)).1
    simp only [initialFixed,mem_insert,mem_singleton,not_or] at fixed
    simp [blocked,mem_insert,mem_singleton,fixed,n31,n23,n37,n61]
  have upper := two_upper state exc (fun p hp => (used p (inc hp)).1) concentrated
  have E := (OMA.ElevenCensus.absent_root balance cost h23 h31).1
  rw [show (2:ℕ)^(a+1)=2*2^a by rw [pow_succ,Nat.mul_comm]] at E
  have pow : 1048576≤2^a := by
    exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 20≤a))
  have L := (ElevenCensusState.from_integer_balance 1048576 (2^a) (2^29) 282007899 F pow (by decide)
    (fun p hp => (pr p (inc hp)).1.pos) (by simpa only [F] using E)).1
  have weights : (∏p∈F,ElevenCensusState.W p) = ∏p∈F,AW p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have positive := (pr p (inc hp)).1.pos
    unfold ElevenCensusState.W AW
    field_simp [ne_of_gt (show (0:ℚ)<p by exact_mod_cast positive)]
  rw [weights] at L
  change rootW*(∏p∈F,AW p)<199999/100000 at upper
  unfold rootW at upper
  norm_num at L upper
  linarith only [L,upper]

end ElevenTwoNo61


/- The forced prime 127 must receive a large successor in the residual 2+2 case. -/
namespace ElevenTwoNo127
open Finset OMA.ElevenRootSupport

theorem seed_free (a : ℕ) : ¬127 ∣ 2^a+1 := by
  have cycle : ∀ m : ℕ, 2^m%127 ∈ ([1,2,4,8,16,32,64] : List ℕ) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ,Nat.mul_mod]
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at ih
      rcases ih with h|h|h|h|h|h|h <;> rw [h] <;> decide
  intro dv
  have rem := Nat.mod_eq_zero_of_dvd dv
  rw [Nat.add_mod] at rem
  have within := cycle a
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at within
  rcases within with h|h|h|h|h|h|h <;> rw [h] at rem <;> norm_num at rem

private def scan127 (k : ℕ) : Bool :=
  let p := 127*k-1
  decide (p<5 ∨ ¬ Exact p ∨ Core243Event.trialReject p = true ∨ Core243Event.divisorReject p 61 = true ∨
    Core243Event.divisorReject p 67 = true ∨ p=7873 ∨ 5∣p+1 ∨ 7∣p+1 ∨ 13∣p+1 ∨ 29∣p+1 ∨ 37∣p+1)
private theorem scanOK : (List.range 122).all scan127 = true := by decide +kernel

/-- Every solution in this partition has a genuine supplier of 127. Below 15493 only 7873 is possible. -/
theorem large_supplier {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : PrimeSupport T)
    (balance : OMA.ElevenCensus.balance a T) (used : Consumed T) (cost : Cost T=5)
    (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) (parts : ∀p∈(T.erase 23).erase 31, Exact p) :
    ∃q∈(T.erase 23).erase 31, 127∣q+1 ∧ (q=7873 ∨ 15493≤q) ∧ (61∈T → 15493≤q) := by
  let F := (T.erase 23).erase 31
  have inc : F⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  have p127 := requires_127 ha pr balance used cost no37 h23 h31 parts
  have h127 : 127∣∏p∈F,p := Finset.dvd_prod_of_mem (fun p : ℕ => p) p127
  have E := (OMA.ElevenCensus.absent_root balance cost h23 h31).1
  change (2^a+1)*2^29*(∏p∈F,(p+1)) = 2^(a+1)*282007899*(∏p∈F,p) at E
  have lhs : 127∣(2^a+1)*2^29*∏p∈F,(p+1) := by
    rw [E]
    exact dvd_mul_of_dvd_right h127 _
  have prime : Nat.Prime 127 := by decide
  have product : 127∣∏p∈F,(p+1) := (prime.dvd_mul.mp lhs).resolve_left (fun d => by
    rcases prime.dvd_mul.mp d with root|twos
    · exact seed_free a root
    · exact (by decide : ¬(127:ℕ)∣2) (prime.dvd_of_dvd_pow twos))
  obtain ⟨q,hq,dv⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp product
  have st := absent_support pr balance used cost h23 h31
  have smallForbidden {r : ℕ} (rr : r.Prime) (r5 : 5≤r) (notOpen : r∉({19,23,31} : Finset ℕ))
      (nf : r∉F) (p : ℕ) (hp : p∈F) : ¬r∣p+1 := by
    intro d
    have mem := st.support.children p hp r rr (by omega) (by omega) d
    rcases mem_union.mp mem with open_|f
    · exact notOpen (by simpa [absent] using open_)
    · exact nf f
  have no7 : 7∉F := fun h => (pr 7 (inc h)).2.2 (by decide)
  have no13 : 13∉F := fun h => smallForbidden (by decide) (by decide) (by decide) no7 13 h (by decide)
  have no29 : 29∉F := fun h => (used 29 (inc h)).1 (by decide)
  have no37F : 37∉F := fun h => no37 (inc h)
  have alt : q=7873 ∨ 15493≤q := by
    by_cases big : 15493≤q
    · exact Or.inr big
    obtain ⟨k,hk⟩ := dv
    have km : k<122 := by omega
    have scan := List.all_eq_true.mp scanOK k (List.mem_range.mpr km)
    unfold scan127 at scan
    rw [show 127*k-1=q by omega] at scan
    obtain ⟨qpr,q5⟩ := st.support.future_prime q hq
    rcases of_decide_eq_true scan with sm|wrong|trial|div61|div67|win|five|seven|thirteen|twentynine|thirtyseven
    · omega
    · exact (wrong (parts q hq)).elim
    · exact (Core243Event.trialReject_sound trial qpr).elim
    · exact (Core243Event.divisorReject_sound div61 qpr).elim
    · exact (Core243Event.divisorReject_sound div67 qpr).elim
    · exact Or.inl win
    · exact ((used q (inc hq)).1 five).elim
    · exact (smallForbidden (by decide) (by decide) (by decide) no7 q hq seven).elim
    · exact (smallForbidden (by decide) (by decide) (by decide) no13 q hq thirteen).elim
    · exact (smallForbidden (by decide) (by decide) (by decide) no29 q hq twentynine).elim
    · exact (smallForbidden (by decide) (by decide) (by decide) no37F q hq thirtyseven).elim
  refine ⟨q,hq,dv,alt,?_⟩
  intro h61
  rcases alt with eq|win
  · subst q
    have h61F : 61∈F := mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,h61⟩⟩
    have impossible := st.unique 7873 hq 61 h61F 31 (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · exact win

end ElevenTwoNo127


/- A large supplier is forced when the remaining four factors of three split twice and twice. -/
namespace ElevenTwoNo127
open Finset OMA.ElevenRootSupport

theorem supplier_15493 {a : ℕ} {T : Finset ℕ} (ha : 262≤a) (pr : PrimeSupport T)
    (balance : OMA.ElevenCensus.balance a T) (used : Consumed T) (cost : Cost T=5)
    (no37 : 37∉T) (h23 : 23∈T) (h31 : 31∈T) (parts : ∀p∈(T.erase 23).erase 31, Exact p) :
    61∈T ∧ 127∈T ∧ ∃q∈T, 15493≤q ∧ 127∣q+1 := by
  have h61 := (ElevenTwoNo61.requires_61 ha pr balance used cost no37 h23 h31) parts
  have prime61 := mem_of_mem_erase (mem_of_mem_erase h61)
  have h127 := requires_127 ha pr balance used cost no37 h23 h31 parts
  obtain ⟨q,hq,dv,_,ge⟩ := large_supplier ha pr balance used cost no37 h23 h31 parts
  exact ⟨prime61,mem_of_mem_erase (mem_of_mem_erase h127),q,mem_of_mem_erase (mem_of_mem_erase hq),ge prime61,dv⟩

end ElevenTwoNo127

#print axioms ElevenFour.no_concentrated_four

#print axioms ElevenTwoNo127.supplier_15493
