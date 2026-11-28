import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2

/-! In the 625 family, a 2-adic exponent of at least 128 leaves just two
possible suppliers of 3, the primes 11 and 23. A supplier is a simple
odd prime divisor q of n with 3 dividing q+1. The two remaining cases
ask for exponent bounds at those individual primes.

The structural setup is due to Aryan-Poonacha in PR 39239, and the
exponent restrictions are due to adammcarter. CataP97 proved the 758
supplier bound using Graham chains and the earlier weights of MatriX- and
adammcarter. The finite checker adapts MatriX-'s PR 42675. This split is
related to RGerhardt-Pressmind's five-supplier proposal. The numerical
certificates here exclude 47 as well as 29 and 59.

https://github.com/CataP97/open-math-agents/blob/2d0b6a2ab0aed5c55f495b83130f217c9a33f18c/research/erdos1052-five-four-supplier/SupplierBound.lean
-/
/- Generic finite certificate checker adapted from MatriX- (PR #42675). -/
namespace FiveEvent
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
      doubles (hi+1) K (2*(5^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*5^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*5^j := by
      have hpos : 0 < (2:Nat)^k*5^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*5^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(5^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*5^j*d = _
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
    (2^k*5^j*l.prod).factorization q =
      (if q=2 then k else 0)+(if q=5 then j else 0)+(if q∈l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (list_prod_pos l hp).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_five.factorization_pow,
    list_factorization l hn hp]
  simp only [Finsupp.single_apply]
  by_cases hq2 : q=2 <;> by_cases hq3 : q=5 <;> simp_all [eq_comm]
theorem divisor_form {n K b : Nat} {slots : List Nat}
    (hn : n ≠ 0) (heven : 2 ∣ n) (hnd : slots.Nodup)
    (hp : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hdvd : n ∣ 2^K*5^b*slots.prod) :
    ∃ k j : Nat, 1 ≤ k ∧ k ≤ K ∧ j ≤ b ∧
      n = 2^k*5^j*(slots.filter (fun c => decide (c ∣ n))).prod := by
  classical
  let k := n.factorization 2
  let j := n.factorization 5
  let C := slots.filter (fun c => decide (c ∣ n))
  have hpr : ∀ c ∈ slots, c.Prime := fun c hc => (hp c hc).1
  have hCpr : ∀ c ∈ C, c.Prime := fun c hc => hpr c (List.mem_filter.mp hc).1
  have hCnd : C.Nodup := List.Nodup.filter _ hnd
  have hM : 2^K*5^b*slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos slots hpr).ne'
  have hD := (Nat.factorization_prime_le_iff_dvd hn hM).mpr hdvd
  have hbound (q : Nat) (hq : q.Prime) :
      n.factorization q ≤ (if q=2 then K else 0)+(if q=5 then b else 0)+
        (if q∈slots then 1 else 0) := by
    have h := hD q hq
    rwa [form_factorization slots hnd hpr] at h
  have h2 : 2 ∉ slots := fun hc => by have := (hp 2 hc).2; omega
  have h3 : 5 ∉ slots := fun hc => by have := (hp 5 hc).2; omega
  have hC2 : 2 ∉ C := fun hc => h2 (List.mem_filter.mp hc).1
  have hC3 : 5 ∉ C := fun hc => h3 (List.mem_filter.mp hc).1
  have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven
  have hkK : k ≤ K := by simpa [k,h2] using hbound 2 Nat.prime_two
  have hjb : j ≤ b := by simpa [j,h3] using hbound 5 Nat.prime_five
  refine ⟨k,j,hk,hkK,hjb,?_⟩
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (by positivity) (list_prod_pos C hCpr).ne')
  intro q
  rw [form_factorization C hCnd hCpr]
  by_cases hq2 : q=2
  · subst q
    simp [k,hC2]
  · by_cases hq3 : q=5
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
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (heven : 2 ∣ p+1) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  obtain ⟨k,j,hk,hkK,hj,hf⟩ := divisor_form (by omega : p+1 ≠ 0) heven hnd hs hdvd
  exact candidate_of_form (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hk hkK hj hlo hhi hf
theorem candidate_of_prime_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hp : p.Prime) (hp5 : 7 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact candidate_of_dvd hnd hs (Nat.dvd_of_mod_eq_zero (by omega)) hlo hhi hdvd
def windowDoubles (K lo hi z : ℕ) : List ℕ :=
  let offset := ((lo+1)/z).log2
  doubles (hi+1) (K-offset) (z * 2^offset)

theorem window_complete {K lo hi z e p : ℕ} (hz : 0<z) (hf : e<K)
    (he : p+1=z*2^e) (hlo : lo<p) (hhi : p≤hi) :
    p+1 ∈ windowDoubles K lo hi z := by
  let off := ((lo+1)/z).log2
  have hdiv : (lo+1)/z ≤ 2^e := by
    have h := Nat.div_le_div_right (c:=z) (show lo+1 ≤ p+1 by omega)
    simpa [he,Nat.mul_div_cancel_left _ hz] using h
  have hOff : off ≤ e := by
    by_cases h : (lo+1)/z=0
    · simp [off,h]
    · exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
        ((Nat.log2_self_le h).trans hdiv)
  have hpow : p+1 = (z*2^off)*2^(e-off) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hOff, he]
  change p+1 ∈ doubles (hi+1) (K-off) (z*2^off)
  rw [hpow]
  exact doubles_complete _ _ _ _ (by omega) (by rw [← hpow]; omega)

def boundedCandidates (K b lo hi : ℕ) (slots : List ℕ) : List ℕ :=
  (products ((hi+1)/2) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      (windowDoubles K lo hi (2*(5^j*d))).filterMap
        (fun z => if lo+1 < z then some (z-1) else none)

theorem bounded_candidate_of_prime_dvd {K b lo hi p : ℕ} {slots : List ℕ}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ boundedCandidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have heven : 2 ∣ p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k,j,hk,hK,hb,hform⟩ := divisor_form (by omega : p+1≠0) heven hnd hs hdvd
  let d := (slots.filter (fun c => decide (c ∣ p+1))).prod
  have hd : 0<d := List.prod_pos (fun c hc => (hs c (List.mem_filter.mp hc).1).1.pos)
  let e := k-1
  have he : k = e+1 := by dsimp [e]; omega
  have hshift : p+1=(2*(5^j*d))*2^e := by rw [hform,he,pow_succ]; dsimp [d]; ac_rfl
  have hdhi : d ≤ (hi+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have h1 : 1≤5^j := Nat.one_le_pow j 5 (by decide)
    have h2 : 1≤2^e := Nat.one_le_pow e 2 (by decide)
    calc
      d*2 = 2*(1*d)*1 := by ring
      _ ≤ (2*(5^j*d))*2^e := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d h1)) h2
      _ = p+1 := hshift.symm
      _ ≤ hi+1 := by omega
  have hdm := products_filter_complete ((hi+1)/2) slots (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hdhi
  apply List.mem_flatMap.mpr
  refine ⟨d,hdm,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_filterMap.mpr
  exact ⟨p+1,window_complete (by positivity) (by omega) hshift hlo hhi,by simp [hlo]⟩

def smallFactorReject (p : ℕ) : Bool :=
  let g := Nat.gcd p 2305567963945518424753102147331756070
  decide (1 < g ∧ g < p)

theorem smallFactorReject_sound {p : ℕ} (h : smallFactorReject p = true) : ¬p.Prime := by
  intro hp
  have hb := of_decide_eq_true h
  have hd := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p 2305567963945518424753102147331756070)
  change 1 < p.gcd 2305567963945518424753102147331756070 ∧ _ at hb
  omega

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
def pool (p : Nat) : Nat :=
  let i := p%509
  (if i < 254 then (if i < 127 then (if i < 63 then (if i < 31 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 72146933007473 else (if i < 2 then 32844061359862995730017069182682806933 else 301873958946327545855)) else (if i < 5 then (if i < 4 then 242123145023552804129594942030872961 else 1872349459537799502820204527463865069) else (if i < 6 then 280753661532870544541731526690497 else 3685687916453742973880953261610171451045800288621))) else (if i < 11 then (if i < 9 then (if i < 8 then 3026642243097609054281820039211964317092492329857631 else 13138850405820597513622832488950463108140901) else (if i < 10 then 182322333656930112373413530015165505011 else 381373204922516617)) else (if i < 13 then (if i < 12 then 65120761306263877119431367375278307617 else 153628254746923611814511109587959) else (if i < 14 then 521221248113213292197219573198577653676296956894695525643 else 1155862613507357012071146981752429)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 77037901323862455139040806024292267 else 92868652111651186369428337) else (if i < 18 then 66575128099833010691459571532507 else 1637391088627512793364260529250214223)) else (if i < 21 then (if i < 20 then 160886117419648727873 else 221959196035361813220520650102685067010463367951893493) else (if i < 22 then 431448338248044931460895341762219532267529977540683 else 868150906453067873331839529185454225251))) else (if i < 27 then (if i < 25 then (if i < 24 then 13783103647726514740407314393754089166788375419 else 898304411117834049197089650134137752665658343867) else (if i < 26 then 19683433023641360835659237623 else 232393411395849402678247423102610192506063721)) else (if i < 29 then (if i < 28 then 1458510128501639762567 else 28363016429259619158233677603828893647) else (if i < 30 then 18637990513101125914250948805462310729 else 853636681458147317701449340907252592999190963))))) else (if i < 47 then (if i < 39 then (if i < 35 then (if i < 33 then (if i < 32 then 226042787811428051811198899001033239315 else 15383107643729152867123474263572812737062505173) else (if i < 34 then 1799532974491068131589992802609938250353 else 8122980512822049093013478560154039)) else (if i < 37 then (if i < 36 then 36322724759699303067358793408084645069 else 31742369467146047366265632078905819) else (if i < 38 then 1913462462835921676151098848526518674830531 else 2397382012561281530929))) else (if i < 43 then (if i < 41 then (if i < 40 then 223544368586355711479710716096833 else 2434295992058523707824607880317077) else (if i < 42 then 6888358407461518786992689377049259212743 else 32104530288179176097070869575237)) else (if i < 45 then (if i < 44 then 4840146355083096380894519807541763434262289 else 122075234861244404456015475148070332290497) else (if i < 46 then 19975979163504204198106164043548725454546115293722179148074186615709722583 else 4271330925111433486198535044404675140784930697)))) else (if i < 55 then (if i < 51 then (if i < 49 then (if i < 48 then 3157452452621518537598852713 else 865593885279039005311029016713943156864320799) else (if i < 50 then 2835150047994638037652157699605948801 else 97962913872243462999124145139707311)) else (if i < 53 then (if i < 52 then 87390633832388974470974102610382506138679277 else 1078672866793019317) else (if i < 54 then 1020331796546948989199545286576200864613 else 1284403868193223813107569959619))) else (if i < 59 then (if i < 57 then (if i < 56 then 581804849272274097271284096168941398765 else 300816183970420551742332425462743) else (if i < 58 then 18588972081716862410694982698272868410459 else 100146388874513184857)) else (if i < 61 then (if i < 60 then 95000672171263340115324161 else 3485480158023573864002044748514021691544840873045) else (if i < 62 then 38578793155427836457974692171923268495678089 else 2483735401601931244794873430196401970441)))))) else (if i < 95 then (if i < 79 then (if i < 71 then (if i < 67 then (if i < 65 then (if i < 64 then 249293969599377830280608769292607123059 else 8763514524000652218369485290988038046089973) else (if i < 66 then 18279145945640149934565491940493351 else 1762384225505082443870192298409583411)) else (if i < 69 then (if i < 68 then 94734129770669669808715304966629603852357 else 406205632086865367732741290007612132455) else (if i < 70 then 463645497500698420062888093836754913165107711906521 else 4191826544423918441164385778515413153488954678068381))) else (if i < 75 then (if i < 73 then (if i < 72 then 133065423609236404902443315424832386840588048298771585 else 346070584196512499379320897330689223728649951393) else (if i < 74 then 46478591457913765089424505 else 3714398350908899369851360315630797753249149868307)) else (if i < 77 then (if i < 76 then 18184421940468649993759712253437443 else 4999761137187219861740976735245018027638598126461) else (if i < 78 then 139134668518606250116619879 else 16097729724223)))) else (if i < 87 then (if i < 83 then (if i < 81 then (if i < 80 then 267428172435417625510704042281776075813 else 57470489780533418557794751) else (if i < 82 then 216401916854585351046765773942036079560053935361975013848057 else 1630079701299634012455779833)) else (if i < 85 then (if i < 84 then 36583196109393178696698283951945 else 6058649843824698374434671048149) else (if i < 86 then 1266313788648483305 else 2692567230358899338741030149))) else (if i < 91 then (if i < 89 then (if i < 88 then 5023588574244778278501227689864678063 else 5642247506044010629997565170681293823775084412813651) else (if i < 90 then 27580605761417449504099137013893325347329798143064181937 else 3646060323859345616186929)) else (if i < 93 then (if i < 92 then 14058348084856103829480989449 else 108717007409348393785) else (if i < 94 then 706899251934287720847789057108863933 else 35640640677534440755132938972073963514523616883035))))) else (if i < 111 then (if i < 103 then (if i < 99 then (if i < 97 then (if i < 96 then 757878679689538383911275322661054983 else 1166005041695833) else (if i < 98 then 457993307294410405713885021281 else 251263285270354304502943539802261313486050306082735)) else (if i < 101 then (if i < 100 then 27579383471546440630403532593 else 644099620710244164157192014697) else (if i < 102 then 768060980876844993419993336695109677786166133263348633624666731 else 395198782757282600851181161330326176737))) else (if i < 107 then (if i < 105 then (if i < 104 then 5429790359133308476024815797 else 77568825454370543522077468749398632900051107731) else (if i < 106 then 329148360970613319275667259736603947717 else 41699577394271731410039056350524851)) else (if i < 109 then (if i < 108 then 150651411244006728074700120621598602155123571275037977354759 else 211417394348807292904026527837530533559) else (if i < 110 then 8060221682197830199157358775725249652690916321 else 283990951200152117482729606447302806395951)))) else (if i < 119 then (if i < 115 then (if i < 113 then (if i < 112 then 1524831275658812423813728968679727563 else 55455346019250785273396732899792149649) else (if i < 114 then 292886260952503149910713075553063074661 else 3193878245798417883932733519793549807963731995)) else (if i < 117 then (if i < 116 then 51777002316996374683400035 else 1014712877562439079717614107345772849) else (if i < 118 then 1159727065778241900073610451030434216746068402527471 else 436925156889213254971180124635980597279652664485))) else (if i < 123 then (if i < 121 then (if i < 120 then 178575200831462617807576042139265410754972318799 else 77112496155921355267515797651903731623592841012646565) else (if i < 122 then 7783586533948233087049820189443 else 824860238492441115502981)) else (if i < 125 then (if i < 124 then 400948190206644259041470894042919457 else 5048625955116637097749561141) else (if i < 126 then 218858741691781104585337629814091664586107198509 else 519948196962287354593092533))))))) else (if i < 190 then (if i < 158 then (if i < 142 then (if i < 134 then (if i < 130 then (if i < 128 then 7716366691438997287887226520131 else (if i < 129 then 10983303188597848542619565 else 92589364223775620193390637289)) else (if i < 132 then (if i < 131 then 99163870875018062798232105282155072506298341 else 6967242399757043119) else (if i < 133 then 6632266610664134193911642051374168718266697 else 7129532218898300760355304999491027))) else (if i < 138 then (if i < 136 then (if i < 135 then 66558710398137495696963542681237340243401156980926671537 else 130871629725452628795766062312964859339) else (if i < 137 then 2766325480417919922954734102429318222849 else 827342065836445094740560829)) else (if i < 140 then (if i < 139 then 117220503974075256213692324306691137209070249 else 43258928231996631107350731643999) else (if i < 141 then 599130362792727977643993803 else 55532428746640239994714426652250271828376809)))) else (if i < 150 then (if i < 146 then (if i < 144 then (if i < 143 then 25051948871219636790601877207622258533 else 192887719002017111672919763) else (if i < 145 then 4951597873140974859966257361550518992531833 else 244013385891796736948161081503588097976494568285)) else (if i < 148 then (if i < 147 then 514419261333201708929 else 452430028473654775157620168216449040506821) else (if i < 149 then 13729486418795893106145932280557568595605503 else 6455199046646761702774184497))) else (if i < 154 then (if i < 152 then (if i < 151 then 3390736368524292706197554343634885536559164909645527 else 28400832948912553178748148501539234979) else (if i < 153 then 1701577793559722368890487506681683 else 6726808018170274117253967228076783)) else (if i < 156 then (if i < 155 then 840100281096179 else 1069886822587556778766956776092550448222582696251849) else (if i < 157 then 345044077285414333062007961480968965181099 else 2761999249213568713))))) else (if i < 174 then (if i < 166 then (if i < 162 then (if i < 160 then (if i < 159 then 4939843885382403453958611593890074246186694407587 else 79519163796379064801795189681) else (if i < 161 then 7752231245641452921725726218511620528085147457968112907 else 632608581213400764503684347114778714646237109874077)) else (if i < 164 then (if i < 163 then 170883993969312399858846641165902314403 else 92743693232175838554947166618655999) else (if i < 165 then 1641039396680547294443 else 1820583931569467711773035193589))) else (if i < 170 then (if i < 168 then (if i < 167 then 9784054820917463670452189851837 else 1708813502493411738910910036729) else (if i < 169 then 149371956791475950109491868945620918998586659 else 16989173614361975371447164851)) else (if i < 172 then (if i < 171 then 22615258228970877947996818575453489196444688180511271 else 67382222783082040068458398904039) else (if i < 173 then 64300020570779686875147989287024950578821 else 998041786466737548326497831)))) else (if i < 182 then (if i < 178 then (if i < 176 then (if i < 175 then 604345857084169367877653 else 31013157344451907580258065526761) else (if i < 177 then 2044111977144552618181993069969499 else 2117807764964770958700249719943257)) else (if i < 180 then (if i < 179 then 117972022941123958195656180341155641564835 else 9844230062466816975509618010640619544698722067) else (if i < 181 then 245072175393896867041284206191 else 28851726378008158624636116995689271855671))) else (if i < 186 then (if i < 184 then (if i < 183 then 10982117167539297614404247381002661 else 6127770923129297560159535784087082411235945161) else (if i < 185 then 3213954132622524265389133421185163 else 6204183703218932910130448662136407)) else (if i < 188 then (if i < 187 then 11484058315297684891039885723757 else 4112187103975939452808333) else (if i < 189 then 40047562373220792155086233257183302672361 else 3186376554697308626385808135265834758980893)))))) else (if i < 222 then (if i < 206 then (if i < 198 then (if i < 194 then (if i < 192 then (if i < 191 then 132834576227295018444751333793232129263 else 31772082740894143296421354636591) else (if i < 193 then 637807761139234196907382928934757 else 9156893533682053320299335573)) else (if i < 196 then (if i < 195 then 305376210764563748993372671 else 172192263073276265857478557550624473) else (if i < 197 then 3894848696493663076648611331 else 1177982237959915439810921323))) else (if i < 202 then (if i < 200 then (if i < 199 then 5628675302254198473360730607063496199 else 279447366077423946798088201) else (if i < 201 then 726282292639412292603099447487081 else 4246986890402990508077)) else (if i < 204 then (if i < 203 then 59520172794937627378417747379 else 748994850651617471394796062879395368162015661) else (if i < 205 then 1267760645725343149074979 else 40295978594983836717883682542767338287051210165)))) else (if i < 214 then (if i < 210 then (if i < 208 then (if i < 207 then 39615835250043761993261671 else 5218623718380303511637) else (if i < 209 then 721667115235404700579460009098406359 else 31317466742254451415966801217504171771045742273464397)) else (if i < 212 then (if i < 211 then 22526063242157717580067931 else 2454669777386171712193035983) else (if i < 213 then 21148440187878176864169989551448906451463904017789429619 else 335947146184418731300212877))) else (if i < 218 then (if i < 216 then (if i < 215 then 136111000017740626801929431500068766418221675207779832529 else 185065301468249761242296872720663596767) else (if i < 217 then 2278080917994688377788127768844328218932318986707 else 130010565502269808130486210049093052994939)) else (if i < 220 then (if i < 219 then 636008815111253581 else 30352906724725160920058558367941881872094846175057629591) else (if i < 221 then 392453642978065124836935226012173383159477 else 42570920980305681119479))))) else (if i < 238 then (if i < 230 then (if i < 226 then (if i < 224 then (if i < 223 then 129614263826564096090862539 else 4044553994418033344328506772401246758489) else (if i < 225 then 281778184064758664611115804304340837573597 else 86061367110290977854011117266432368533)) else (if i < 228 then (if i < 227 then 1849533661198815043393169666907725511937 else 17653106364620848088296495701707546401) else (if i < 229 then 1131551789191802924698763504036872700294362744061945260774607 else 44372140521014834682500671824503))) else (if i < 234 then (if i < 232 then (if i < 231 then 2854378104082683247009468079906239618583333 else 9566534527542746377105060085780876069) else (if i < 233 then 14460260166404184775602415404198705634627 else 325925330456128963)) else (if i < 236 then (if i < 235 then 50650911988612259 else 427398199340730119878518378491744485) else (if i < 237 then 21764481876619443216953245276089001 else 373432612582408470126845480222875680717554527180682507)))) else (if i < 246 then (if i < 242 then (if i < 240 then (if i < 239 then 98383918240077352302396298354534749983 else 8912038728428145226902283278194297506075284216728698073) else (if i < 241 then 332658872858955704331492099590459 else 177120404599858358901402800758841406089637941)) else (if i < 244 then (if i < 243 then 3597832205351331942122929400165 else 165585817054523071355554982977) else (if i < 245 then 467598889325962121939084001151 else 6188213025469381715922504193549860037684066775366063770829077569259))) else (if i < 250 then (if i < 248 then (if i < 247 then 11503887541521642487447622239018551584813 else 5076682602757194716599590304117762617385387) else (if i < 249 then 3608129809203794331364536770683278686197985644957799904756677 else 32946777914242007725036882333263437609)) else (if i < 252 then (if i < 251 then 111837624636789138790218814814029 else 2266592372083114371488680787811820426144742200986723776461) else (if i < 253 then 86333189060590421254903096546432889331047569 else 296929148942084212511845051322521)))))))) else (if i < 381 then (if i < 317 then (if i < 285 then (if i < 269 then (if i < 261 then (if i < 257 then (if i < 255 then 2793147977676482813714145397 else (if i < 256 then 276584061685432065424816275198635215571 else 149966599251053568654799024618013364969977857699134381745)) else (if i < 259 then (if i < 258 then 606677557131935 else 108882512395295794059876649690969221011) else (if i < 260 then 37416775194631 else 143861111876221094571265507))) else (if i < 265 then (if i < 263 then (if i < 262 then 104346149324089297049640121583025665 else 39213520212089424195961) else (if i < 264 then 6214587230609029890024455517121 else 140452246834755898177698300282613404457915812689)) else (if i < 267 then (if i < 266 then 618447684491034236382220869790441983027834632255 else 5850779427419524985835357251347938844868823893837) else (if i < 268 then 531738214213493258043459851 else 3666187353363875993)))) else (if i < 277 then (if i < 273 then (if i < 271 then (if i < 270 then 8358654419713234894343967553964931966580824218189 else 26799057672587711913305915352427063499) else (if i < 272 then 734916870503858448001959302037659104289 else 35142503310138729754465179302702676347)) else (if i < 275 then (if i < 274 then 163079467273393636560517009567370193814790921076039491 else 1788024763083292855194088052729) else (if i < 276 then 78486404142241539234084220626178999423327 else 53467317633890323319193999823))) else (if i < 281 then (if i < 279 then (if i < 278 then 3613948360684004145143692244485539490264104095 else 75202172841446491226270156660455263746851042353825849799) else (if i < 280 then 3031107626229916837 else 143946730414160203433788835143781226706416901)) else (if i < 283 then (if i < 282 then 3742302072861973374385880893813585043 else 42511664978074612467402411726661743023) else (if i < 284 then 2235730670524715788708614526888998537307111666854647 else 128642156748125811391214886841490258594765108147339788313279))))) else (if i < 301 then (if i < 293 then (if i < 289 then (if i < 287 then (if i < 286 then 11015948263812515609248381654057 else 20010612355595420055304543) else (if i < 288 then 1178985737823992349888709 else 9966860668130811490177955)) else (if i < 291 then (if i < 290 then 2010989426580086595738520285251553 else 774787612671374559375216349) else (if i < 292 then 12118563811252795627658819969872541 else 177440519700392552315813))) else (if i < 297 then (if i < 295 then (if i < 294 then 168783023845930734775467245050849592020292725362974057 else 167829953086325667048177656641) else (if i < 296 then 10454501392350274957657841147137197177205 else 29526698812573433179662059920915)) else (if i < 299 then (if i < 298 then 93735215050053676671895780271695242961976419 else 10058919278700372438335322424839824492141164786399393) else (if i < 300 then 2458963777659830068794593623727 else 65506648460662937471022480937)))) else (if i < 309 then (if i < 305 then (if i < 303 then (if i < 302 then 238771196780552126463083664391637841865247796715151503 else 21919584697855193069990593099675894838768905) else (if i < 304 then 20396930695528151 else 32624897595883802917027304693)) else (if i < 307 then (if i < 306 then 221651651705428240068023545282955268986542363 else 9325994622024059251363532145761680254700474704109) else (if i < 308 then 33610877397471283154626376372293057061 else 388187545003154492821266774035436463))) else (if i < 313 then (if i < 311 then (if i < 310 then 2149340885563069472554581328095997710309647101 else 1913166480858537884534522818868811393473) else (if i < 312 then 30522353609914870477579955006947 else 313792243570779807869864769148124729)) else (if i < 315 then (if i < 314 then 22929708077707621071851639184420671576351836656407699 else 2779480112023908000941288630017) else (if i < 316 then 1674001604502819416605085197802321810929397263 else 50923150297336958385929050841931802575160735799465)))))) else (if i < 349 then (if i < 333 then (if i < 325 then (if i < 321 then (if i < 319 then (if i < 318 then 11281107217507837 else 268338658484205369525298643360210749373129) else (if i < 320 then 3260218560012130500915241 else 5002034884330693940681)) else (if i < 323 then (if i < 322 then 37234535848726318715652696987628488509357483662620203 else 392106915404553949383780281) else (if i < 324 then 17631689301629244737109292707557 else 3571090904677598874043890036715634599))) else (if i < 329 then (if i < 327 then (if i < 326 then 293326291019519406241 else 3698213812750184616519862517830668476381) else (if i < 328 then 890697724648210591669492418188724299 else 16438884098900382732930919964353348410695)) else (if i < 331 then (if i < 330 then 3745525934983244952332076471487615096566180064129 else 49757730198274657534190916581836409) else (if i < 332 then 585622461680160376433016150438343314481889016978530521 else 2347313111330388944900602153505)))) else (if i < 341 then (if i < 337 then (if i < 335 then (if i < 334 then 59228632907011087861744361231 else 10904654999405145134763300409) else (if i < 336 then 12400727697182681903617169003 else 904023034742923417593428923)) else (if i < 339 then (if i < 338 then 192027976043006503835254756365962938404869 else 18922060089337770406324794961) else (if i < 340 then 13192090035640893350215729 else 92615929306062431780631375737886207732519066018757271))) else (if i < 345 then (if i < 343 then (if i < 342 then 184549552104950528914854752893 else 20261493580476349401365463350793037412827) else (if i < 344 then 4554653313042505106952855110446654585250953 else 186507241826748123817616589653594752187297986891)) else (if i < 347 then (if i < 346 then 788738309681326050279553709393503 else 2606003977351041102613427370310580113) else (if i < 348 then 2440491971651930000942652534608437847833 else 420161075809912372235359450260565549541921252839358018407))))) else (if i < 365 then (if i < 357 then (if i < 353 then (if i < 351 then (if i < 350 then 256783583553317873619889632202861 else 15128438048563) else (if i < 352 then 84071980026054951331260846342403991 else 58169780070925992159779624677103633785531420897)) else (if i < 355 then (if i < 354 then 6152452603455224991021267666131656529493251 else 6553445697301577320849041988031735426871663517) else (if i < 356 then 2015693903 else 259271030539895099560019656655327893))) else (if i < 361 then (if i < 359 then (if i < 358 then 3371640485364504599480201119162279 else 8752146335490391179847927337273) else (if i < 360 then 1703615814709896198686656760662970746987577489 else 3028309469841024119)) else (if i < 363 then (if i < 362 then 13807650669054207757696950811999853471 else 190125326713639402291937851496190659) else (if i < 364 then 46344238812696056006743689689383946532051194147 else 12049362121289292899579297395)))) else (if i < 373 then (if i < 369 then (if i < 367 then (if i < 366 then 43604600485922072142864177901963 else 9593610592933976335006321940800170811) else (if i < 368 then 4350001074945089160940109729093 else 734431701673158924704505710971103044658227201)) else (if i < 371 then (if i < 370 then 3533172921809174976234475467795900929 else 2345630427129472636397886128093) else (if i < 372 then 28942340113186720872740602821750229 else 25227189832604291931953730920142290796805110269581729))) else (if i < 377 then (if i < 375 then (if i < 374 then 14019725673963538611937700316319873 else 78389461612297709381437925556910577779) else (if i < 376 then 1089299587794941144245814519 else 217448498049978818275804070625220609)) else (if i < 379 then (if i < 378 then 14402194155252391581999737376852595319 else 64327102918651459646849605924458683027) else (if i < 380 then 15327733805246172115317797857987094112888484206401 else 6565893132280910664806147945))))))) else (if i < 445 then (if i < 413 then (if i < 397 then (if i < 389 then (if i < 385 then (if i < 383 then (if i < 382 then 531703886761796735939853573939737 else 30930402319711831702296054136736553116272689242429) else (if i < 384 then 15852036103684523973149519 else 206869637783923910765407435429765633895246845)) else (if i < 387 then (if i < 386 then 22007645348306907127335431671 else 294533445279729552476342294333331433) else (if i < 388 then 1301214013648379250524627 else 49842766946313742249714807))) else (if i < 393 then (if i < 391 then (if i < 390 then 6163982313401088590012087 else 321565271887734789264511190380721) else (if i < 392 then 1818051710911559606561652281 else 42316069954518832395625244976762559865)) else (if i < 395 then (if i < 394 then 11417290806999332587775921323327817 else 3515024745385220886731111) else (if i < 396 then 10152122919403253396282148368967714840447217560805512995971 else 5025000182677914629843322995949271)))) else (if i < 405 then (if i < 401 then (if i < 399 then (if i < 398 then 1809852991198431337293187432453 else 950734945888838891767483668722740571537965) else (if i < 400 then 7405868241449072357956155142804658203 else 33628937999309319069285754274610299)) else (if i < 403 then (if i < 402 then 29395001926634052262467661575547073 else 1667769718374713002441945678140109) else (if i < 404 then 57863916643287091322308359311624007553662793866754229 else 19065392011636517842355163197603229706139))) else (if i < 409 then (if i < 407 then (if i < 406 then 183635521344329473 else 5022761247399607534319622755677837052420439853249487) else (if i < 408 then 492152410480272270506155137517555780673249726453984285623337411 else 4890503893653842140001491254347056735471)) else (if i < 411 then (if i < 410 then 1929657079331936624871451702550076541 else 42468505237813209159807558295941083) else (if i < 412 then 2526940968641149213446402410862950008760976937 else 79753922156779088305594023291408347286949))))) else (if i < 429 then (if i < 421 then (if i < 417 then (if i < 415 then (if i < 414 then 1258618732081968268688755231536743885490779310622796621 else 106464132675183085243726429667) else (if i < 416 then 22145903130740492356730095 else 2797485889090784050329089182369081795)) else (if i < 419 then (if i < 418 then 163219172312263541339292035332583794466936177148631327297 else 4393774474370409498453549418889705) else (if i < 420 then 12420306560867715897456950337349300843 else 3790153907245185034087665723847668683203776451))) else (if i < 425 then (if i < 423 then (if i < 422 then 3561681144461391076706701962812934505780211711443193 else 36861958429909732960652935136921) else (if i < 424 then 2488945891652643350559743484766051 else 18042649988041654631)) else (if i < 427 then (if i < 426 then 438896939745255715729049645382030961 else 24171289618522204905453880361) else (if i < 428 then 20156100921988034103849515519141053346995129759 else 3915194237250105470462130945617)))) else (if i < 437 then (if i < 433 then (if i < 431 then (if i < 430 then 76122100343784276290203 else 1672671289020713) else (if i < 432 then 13742887304841590848045901 else 1237204503581908736761146004542053)) else (if i < 435 then (if i < 434 then 32055867512894803177157044147352989709 else 403593733416223665653791196873607093643) else (if i < 436 then 39609005147863382748349913475487 else 3334334812017689339634397514376172311391))) else (if i < 441 then (if i < 439 then (if i < 438 then 629546896263997351 else 1227544315351277381221143033939228433816984513009523) else (if i < 440 then 2678137399301871574099680754332992641 else 128372317988720011162999034779)) else (if i < 443 then (if i < 442 then 83545891429102043213201687399581605482336411566889 else 726153466352517848059841899427) else (if i < 444 then 217067395361847021864299 else 821749963686603413001480606295849)))))) else (if i < 477 then (if i < 461 then (if i < 453 then (if i < 449 then (if i < 447 then (if i < 446 then 11830088379800588256046026558123545 else 124771249841122370834558439335168991634271) else (if i < 448 then 531793978362563127254461323704486614319 else 22640602369770909108114065321658274225849)) else (if i < 451 then (if i < 450 then 7212910800796863898019068629258847061 else 154787321579860073300398401091993608707769602103530227) else (if i < 452 then 631333669046672724892714295058806169740759 else 240261932641493256595844887587254872686940823793563))) else (if i < 457 then (if i < 455 then (if i < 454 then 367146837023178001723775598869799729111649720249940047 else 34448611637246510533899814130815536636875157100862920912901) else (if i < 456 then 3064701727587863523091027053711451 else 88078509623823467077520795432355013)) else (if i < 459 then (if i < 458 then 15940600512057543766604346511583 else 17188246997342509739881150815574066407723407946933176901907) else (if i < 460 then 59249310775472104554764455123022973373154540051359350517 else 445196582316584070524883749099599)))) else (if i < 469 then (if i < 465 then (if i < 463 then (if i < 462 then 37962651334887938341791008353 else 2671742924951788341951624608001130098712711283) else (if i < 464 then 59413489483356220981874242854321508546457 else 362405943814667346954642518665527063611)) else (if i < 467 then (if i < 466 then 10188683308253909557554984575333509 else 6726222446708131868770701439402260621539417) else (if i < 468 then 2823618591341501527497684528176352179113 else 1815044397454294054561383751))) else (if i < 473 then (if i < 471 then (if i < 470 then 3686491893835563020481143227842837312595857720057939905155 else 49615199644525136400720701710409) else (if i < 472 then 1235838913062149137589554035148843619686957176269 else 1777743694474650431654416913)) else (if i < 475 then (if i < 474 then 14328716730737503 else 68188905486371471) else (if i < 476 then 445976222252437136552888814115 else 51044582003518001054468157907174369621))))) else (if i < 493 then (if i < 485 then (if i < 481 then (if i < 479 then (if i < 478 then 28369648612284965528098434278923 else 110396227436855760167145891173995195509338287565433759303371) else (if i < 480 then 3930669708802193101588199350793039031253 else 45272552033004784626234435621879329864897)) else (if i < 483 then (if i < 482 then 6570686256140001301330783243222331535900240749 else 55957194647471951661063732477171223) else (if i < 484 then 7232146611818531361271280959723 else 29652649870723216067678345773765859435479))) else (if i < 489 then (if i < 487 then (if i < 486 then 1256758525492095805487272823586287513 else 70503935092764672212587681474919731023479071) else (if i < 488 then 3276571463187010760979384641 else 133772068640961639759363166523243647)) else (if i < 491 then (if i < 490 then 642413240554037438154600977543049587205285207817 else 97870341934585062229623265607229270742050627034214872171469) else (if i < 492 then 2427190787588697475917497662650177893019749 else 25846935203894389446416469474188115733)))) else (if i < 501 then (if i < 497 then (if i < 495 then (if i < 494 then 32408706062702272298660660529216862215255760346627758940866956609817 else 302124943180269950108295010828185911099641697998822016967043) else (if i < 496 then 905625354697213756366104235938265185881816831 else 558726527513735109303239837839296765721628797)) else (if i < 499 then (if i < 498 then 17400017410098220584468072800090881371106781269 else 244460344061626146452123428951) else (if i < 500 then 6567846805229981746472109557036806748196243321811000091117 else 14924391095799849996339534249095697361561))) else (if i < 505 then (if i < 503 then (if i < 502 then 7670722841520439221879272513949872897737 else 23372054546695519438363864979575246643079601) else (if i < 504 then 905905051372597917735116890057909519 else 41245918040320411789815769604820211294955893)) else (if i < 507 then (if i < 506 then 667341358409653506433309435103591880985028275039 else 129016480367209367489844930069665282990419065473775526591755071755) else (if i < 508 then 26673754040987383812077476543932532447 else 1)))))))))

def witness (p : Nat) : Nat :=
  if p = 14659 then 107 else if p = 48613 then 173 else if p = 54463 then 107 else if p = 100423 then 233 else if p = 3908383 then 1117 else if p = 4253911 then 853 else if p = 270008113 then 11399 else 0
def poolReject (p : Nat) : Bool :=
  let g := Nat.gcd p (pool p)
  decide (1 < g ∧ g < p)
theorem poolReject_sound {p : ℕ} (h : poolReject p = true) : ¬p.Prime := by
  intro hp
  have hb := of_decide_eq_true h
  have hd := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (pool p))
  change 1 < p.gcd (pool p) ∧ _ at hb
  omega
def preReject (p : Nat) : Bool :=
  smallFactorReject p || poolReject p || divisorReject p 3 || divisorReject p (witness p)
theorem preReject_sound {p : Nat} (h : preReject p = true) : ¬p.Prime := by
  simp only [preReject,Bool.or_eq_true] at h
  rcases h with ((h|h)|h)|h
  · exact smallFactorReject_sound h
  · exact poolReject_sound h
  · exact divisorReject_sound h
  · exact divisorReject_sound h

def autoReject (fuel p : Nat) : Bool :=
  preReject p || (trialReject p || fermatBases.any (fermatReject fuel p))
theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha
theorem autoReject_sound {fuel p : Nat} (h : autoReject fuel p = true) : ¬ p.Prime := by
  simp only [autoReject, Bool.or_eq_true] at h
  rcases h with h | (h | h)
  · exact preReject_sound h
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
end FiveEvent
namespace FiveLarge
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
    FiveEvent.divisorReject (2^k-1) (mDiv k)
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
    exact False.elim (FiveEvent.divisorReject_sound h hq)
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
  FiveEvent.boundedCandidates cfg.K s.b lo hi s.slots
def skip (cfg : Cfg) (s : St) (p : Nat) : Bool :=
  cfg.fixed.contains p || !(ltU cfg (s.w.mul (aWeight p)))
def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p+1 = 2^e.k * 5^e.j * e.consumed.prod)
def checkPrune (cfg : Cfg) (s : St) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n) &&
  ltL cfg s.w && ltL cfg (cap s s.last)
def checkBranch (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi) &&
  FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
    (FiveEvent.autoReject cfg.K) (es.map Edge.p) && es.all (shape s)
structure Rules (cfg : Cfg) (V : St → Prop) : Prop where
  prune : ∀ s, checkPrune cfg s = true → ¬ V s
  branch : ∀ s lo hi es, checkBranch cfg s lo hi es = true →
    (∀ e ∈ es, ¬ V (next s e)) → ¬ V s
structure Valid (cfg : Cfg) (s : St) (T : Finset Nat) : Prop where
  last_ge : 3 ≤ s.last
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 7 ≤ q ∧ (q ≤ s.last ∨ q ∈ cfg.fixed)
  future_prime : ∀ p ∈ T, p.Prime ∧ 7 ≤ p ∧ s.last < p
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p+1 →
    c ∈ s.slots.toFinset ∪ T
  unique_supply : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
    c ∣ p+1 → c ∣ p'+1 → p = p'
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
    ¬ c*c ∣ p+1
  excluded : ∀ p ∈ T, p ∉ cfg.fixed
  budget : ¬ 5^(s.b+1) ∣ ∏ p ∈ T, (p+1)
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : cfg.lower.val ≤ s.w.val * ∏ p ∈ T, (1+1/(p:ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1+1/(p:ℚ)) < cfg.upper.val
def Viable (cfg : Cfg) (s : St) : Prop := ∃ T : Finset Nat, Valid cfg s T
variable {cfg : Cfg}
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
    ∑ p ∈ T, (p+1).factorization 5 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_five.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
private theorem budget_card {s : St} {T R : Finset Nat} (h : Valid cfg s T)
    (hR : R ⊆ T) (h3 : ∀ p ∈ R, 5 ∣ p+1) : R.card ≤ s.b := by
  calc
    R.card = ∑ p ∈ R, (1 : Nat) := by simp
    _ ≤ ∑ p ∈ R, (p+1).factorization 5 :=
      Finset.sum_le_sum (fun p hp => Nat.prime_five.factorization_pos_of_dvd (by omega) (h3 p hp))
    _ ≤ ∑ p ∈ T, (p+1).factorization 5 :=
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
  have hO : ∀ p ∈ O, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have h' := h.slots_prime p (List.mem_toFinset.mp hp)
    exact ⟨h'.1,h'.2.1⟩
  have hdis : Disjoint O T := Finset.disjoint_left.mpr (fun p hp hpt => by
    rcases (h.slots_prime p (List.mem_toFinset.mp hp)).2.2 with hm | hm
    · exact (not_lt_of_ge (hm.trans hx)) (hTx p hpt)
    · exact h.excluded p hpt hm)
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({5} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
  have hmem : ∀ p ∈ O ∪ T, 7 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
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
  let R3 := R.filter (fun p => 5 ∣ p+1)
  let RM := R.filter (fun p => ¬ 5 ∣ p+1)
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
        have : c = 5 := by simpa using h'
        exact h3 (this ▸ hd)
      exact two_pow_of_no_odd_prime hno
    exact mersenne_large x RM (fun p hp => (h.future_prime p (hRM hp)).1)
      hmer (fun p hp => hTx p (hRM hp))
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 5 ∣ p+1) BW).symm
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
    (2^k * 5^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 5 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_five.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 5 <;> simp_all [eq_comm]
private theorem least_children {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 5) (hd : c ∣ p+1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)
private theorem least_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 5^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 5^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 5 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 5
    · subst q
      have hbound : (p+1).factorization 5 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 5)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (5:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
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
    e.p+1 = 2^e.k * 5^e.j * e.consumed.prod := by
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
  have hcons : ∀ c ∈ e.consumed, c.Prime ∧ 7 ≤ c ∧ (c ≤ s.last ∨ c ∈ cfg.fixed) :=
    fun c hc => h.slots_prime c (hsub c hc)
  have hjexact : (e.p+1).factorization 5 = e.j := by
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    have h3 : 5 ∉ e.consumed := fun hc => by have := (hcons 5 hc).2.1; omega
    simp [h3]
  have hdcons : ∀ c ∈ e.consumed, c ∣ e.p+1 := by
    intro c hc
    have hc' := hcons c hc
    have hc2 : c ≠ 2 := by omega
    have hc3 : c ≠ 5 := by omega
    apply (hc'.1.dvd_iff_one_le_factorization (by omega)).mpr
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    simp [hc2,hc3,hc]
  have hnewnodup : (next s e).slots.Nodup := by
    let l := s.slots.filter (fun c => !(e.consumed.contains c))
    have hl : l.Nodup := List.Nodup.filter _ h.slots_nodup
    have hnp : e.p ∉ l := by
      intro hm
      have ho : e.p ∈ s.slots := (List.mem_filter.mp hm).1
      rcases (h.slots_prime e.p ho).2.2 with hle | hm
      · omega
      · exact h.excluded e.p hp hm
    change (l ++ [e.p]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl,by simp,?_⟩
    intro a ha b hb hab
    have hb' : b = e.p := by simpa using hb
    exact hnp ((hab.trans hb') ▸ ha)
  have hnextprime : ∀ r ∈ T.erase e.p, r.Prime ∧ 7 ≤ r ∧ e.p < r := by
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
      exact ⟨hpr,h5,hle.imp_left (by intro hl; change c ≤ e.p; omega)⟩
    · exact ⟨hpp.1,hpp.2.1,Or.inl le_rfl⟩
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
    change 5^(s.b-e.j+1) ∣ ∏ r ∈ T.erase e.p, (r+1) at hbad
    have hf := (Nat.prime_five.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r+1).factorization 5) hp, hjexact] at hall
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
      FiveEvent.bounded_candidate_of_prime_dvd h.slots_nodup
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
      FiveEvent.cover_prime hcand hraw hppPrime hskip
        (fun q hq => FiveEvent.autoReject_sound hq)
    obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
    have hp' : e.p ∈ T := by rw [hep]; exact hp
    have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
    exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
def checkWindow (reject : Nat → Bool) (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
    reject (es.map Edge.p) && es.all (shape s)

/-- A branch whose upper cutoff comes from a separately verified estimate. -/
theorem branch_window (reject : Nat → Bool) (reject_sound : ∀ p, reject p = true → ¬ p.Prime) (cfg : Cfg) (s : St) (lo hi : ℕ) (es : List Edge)
    (hck : checkWindow reject cfg s lo hi es = true)
    (noTail : ∀ T : Finset ℕ, Valid cfg s T → (∀ p ∈ T, hi < p) → False)
    (hclosed : ∀ e ∈ es, ¬ Viable cfg (next s e)) : ¬ Viable cfg s := by
  classical
  intro hv
  obtain ⟨T,h⟩ := hv
  simp only [checkWindow, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
  rcases hck with ⟨hx,hd,hn,hlo,hhi,hhiK,hw,hloCheck,hcand,hshape⟩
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
    exact noTail T h (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
  have hdiv := least_dvd h hp hmin (by omega : p+1 ≤ 2^cfg.K)
  have hraw : p ∈ cand cfg s lo hi :=
    FiveEvent.bounded_candidate_of_prime_dvd h.slots_nodup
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
    FiveEvent.cover_prime hcand hraw hppPrime hskip
      reject_sound
  obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
  have hp' : e.p ∈ T := by rw [hep]; exact hp
  have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
  exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
end FiveLarge
namespace FivePreorder
open FiveLarge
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
end FivePreorder
namespace FiveLarge
def fiveCfg (fixed : List Nat) : Cfg :=
  ⟨⟨62499999999999999999999999687,31300000000000000000000000000⟩, ⟨625,313⟩,60,fixed,by decide,by decide⟩
def fiveRoot (fixed slots : List Nat) (b : Nat) : St :=
  ⟨3,slots,b,⟨(fixed.map (·+1)).prod,fixed.prod⟩⟩
end FiveLarge

/- Compact certificates record only interval choices. Actual candidates and their
integer factors are reconstructed by the checker. -/
namespace FivePriceKernel
open FiveLarge FivePreorder

def valBound (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1 + valBound p k (n/p) else 0

def edgeOf (s : St) (p : Nat) : Edge :=
  ⟨p,valBound 2 60 (p+1), valBound 5 s.b (p+1), s.slots.filter (fun r => (p+1)%r==0)⟩

def put (n : Nat) : List Nat → List Nat
  | [] => [n]
  | a::as => if n≤a then n::a::as else a::put n as

private theorem mem_put {p : Nat} (n : Nat) (l : List Nat) : p ∈ put n l ↔ p = n ∨ p ∈ l := by
  induction l with
  | nil => simp [put]
  | cons a l ih =>
    by_cases h : n ≤ a
    · simp [put,h]
    · simp only [put,h,if_false,List.mem_cons,ih]
      tauto

def sorted : List Nat → List Nat
  | [] => []
  | a::as => put a (sorted as)

private theorem mem_sorted {p : Nat} (l : List Nat) : p ∈ sorted l ↔ p ∈ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sorted,mem_put,ih]

def edges (reject : Nat → Bool) (cfg : Cfg) (s : St) (lo hi : Nat) : List Edge :=
  (sorted ((cand cfg s lo hi).filter (fun p => !(skip cfg s p || reject p)))).map (edgeOf s)

private theorem coverage (reject : Nat → Bool) (cfg : Cfg) (s : St) (lo hi : Nat) :
    FiveEvent.cover (cand cfg s lo hi) (skip cfg s) reject
      ((edges reject cfg s lo hi).map Edge.p) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases a : skip cfg s p = true
  · simp [a]
  by_cases b : reject p = true
  · simp [b]
  have he : edgeOf s p ∈ edges reject cfg s lo hi := by
    apply List.mem_map.mpr
    exact ⟨p,(mem_sorted _).mpr (List.mem_filter.mpr ⟨hp,by simp [a,b]⟩),rfl⟩
  have hm : p ∈ (edges reject cfg s lo hi).map Edge.p := List.mem_map.mpr ⟨_,he,rfl⟩
  simp only [Bool.or_eq_true,List.contains_iff_mem]
  exact Or.inl (Or.inl hm)

def low (cfg : Cfg) (s : St) : Nat :=
  max s.last (s.w.n*cfg.upper.d / (cfg.upper.n*s.w.d-s.w.n*cfg.upper.d))

def bisect : Nat → Nat → Nat → Nat → Nat
  | 0, _, hi, _ => hi
  | k+1, lo, hi, b =>
    let m := (lo+hi)/2
    if b%2=0 then bisect k lo m (b/2) else bisect k m hi (b/2)

def high (lo hint : Nat) : Nat :=
  if hint=0 then lo else
    bisect 4 lo (lo*2^((hint-1)/16+1)) ((hint-1)%16)

def boundsOK (cfg : Cfg) (s : St) (lo hi : Nat) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo))))

variable (decode : Nat → Nat × Nat) (reject : Nat → Bool) (mass : Cfg → St → Nat → Bool)

def check (decode : Nat → Nat × Nat) (reject : Nat → Bool) (mass : Cfg → St → Nat → Bool) (cfg : Cfg) : Nat → Nat → List St → List St → Bool
  | 0, _, refs, goals => decide (refs=[] ∧ goals=[])
  | _+1, _, _, [] => false
  | k+1, data, refs, s::ss =>
    let (hint,tail) := decode data
    if hint=10000 then
      match refs with
      | [] => false
      | r::rs => if r=s then check decode reject mass cfg k tail rs ss else false
    else
      let lo := low cfg s
      let hi := high lo hint
      let es := edges reject cfg s lo hi
      boundsOK cfg s lo hi && mass cfg s hi && es.all (shape s) && check decode reject mass cfg k tail refs (es.map (next s) ++ ss)

theorem sound (reject_sound : ∀ p, reject p = true → ¬p.Prime)
    (mass_sound : ∀ cfg s hi, mass cfg s hi = true → ∀ T : Finset Nat, Valid cfg s T → (∀ p ∈ T, hi<p) → False) (cfg : Cfg) (fuel data : Nat) (refs goals : List St)
    (h : check decode reject mass cfg fuel data refs goals = true) (hr : Closed (Viable cfg) refs) :
    Closed (Viable cfg) goals := by
  induction fuel generalizing data refs goals with
  | zero =>
    obtain ⟨_,hg⟩ := of_decide_eq_true h
    rw [hg]
    exact closed_nil _
  | succ k ih =>
    cases goals with
    | nil => exact closed_nil _
    | cons s ss =>
      obtain ⟨hint,tail,hdec⟩ : ∃ a b, decode data = (a,b) := ⟨_,_,rfl⟩
      by_cases href : hint=10000
      · cases refs with
        | nil => simp [check,hdec,href] at h
        | cons r rs =>
          by_cases eqrs : r=s
          · have hh := ih tail rs ss (by simpa [check,hdec,href,eqrs] using h)
              (fun q hq => hr q (List.mem_cons_of_mem _ hq))
            exact closed_cons (eqrs ▸ hr r (by simp)) hh
          · simp [check,hdec,href,eqrs] at h
      · let lo := low cfg s
        let hi := high lo hint
        let es := edges reject cfg s lo hi
        have hb : (boundsOK cfg s lo hi && mass cfg s hi && es.all (shape s) &&
            check decode reject mass cfg k tail refs (es.map (next s) ++ ss)) = true := by
          simpa [check,hdec,href,lo,hi,es] using h
        obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp hb
        obtain ⟨rangeMass,shapes⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨bounds,hmass⟩ := Bool.and_eq_true_iff.mp rangeMass
        have hs := ih tail refs _ rest hr
        apply closed_cons
        · apply branch_window reject reject_sound cfg s lo hi es
          · unfold checkWindow
            change (boundsOK cfg s lo hi && _ && _) = true
            simp [bounds,show FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
              reject (es.map Edge.p) = true from coverage reject cfg s lo hi,shapes]
          · exact mass_sound cfg s hi hmass
          · intro e he
            exact hs _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,he,rfl⟩)))
        · exact fun q hq => hs q (List.mem_append.mpr (Or.inr hq))
theorem close (reject_sound : ∀ p, reject p = true → ¬p.Prime)
    (mass_sound : ∀ cfg s hi, mass cfg s hi = true → ∀ T : Finset Nat, Valid cfg s T → (∀ p ∈ T, hi<p) → False) (cfg : Cfg) (root : St) (fuel data : Nat) (refs : List St)
    (h : check decode reject mass cfg fuel data refs [root] = true) (hr : Closed (Viable cfg) refs) :
    ¬ Viable cfg root := sound decode reject mass reject_sound mass_sound cfg fuel data refs [root] h hr root (by simp)
end FivePriceKernel

-- Reuses @adammcarter's path bound and @MatriX-'s finite candidate, factorization,
-- and Mersenne code from the checker. The deterministic root allocation,
-- arithmetic parent weights, and nonrepeating slot budget are proved below.
/-
An upper bound for the product of proposed parent contributions. A potentially
competing set of parents is bounded by checking one rational price inequality
per parent, using the fact that different parents consume disjoint old primes.
-/
namespace FixedSupplierPrices

theorem price_bound {P C : Finset ℕ} (child : ℕ → Finset ℕ)
    (weight price : ℕ → ℚ) (j : ℕ → ℕ) (five : ℚ) (b : ℕ)
    (hfive : 1 ≤ five) (hpos : ∀ p ∈ P, 0 ≤ weight p)
    (hc : ∀ c ∈ C, 1 ≤ price c) (hsub : ∀ p ∈ P, child p ⊆ C)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (child p) (child q))
    (hbudget : ∑ p ∈ P, j p ≤ b)
    (hp : ∀ p ∈ P, weight p ≤ five^(j p) * ∏ c ∈ child p, price c) :
    ∏ p ∈ P, weight p ≤ five^b * ∏ c ∈ C, price c := by
  have t := Finset.prod_le_prod hpos hp
  rw [Finset.prod_mul_distrib, ← Finset.prod_biUnion hdisj, Finset.prod_pow_eq_pow_sum] at t
  have hb := pow_le_pow_right₀ hfive hbudget
  have hs : P.biUnion child ⊆ C := by
    intro c hm
    obtain ⟨p,hp,hpc⟩ := Finset.mem_biUnion.mp hm
    exact hsub p hp hpc
  have hc' := Finset.prod_le_prod_of_subset_of_one_le hs (fun c hc0 => le_trans zero_le_one (hc c (hs hc0))) (fun c hc0 _ => hc c hc0)
  exact t.trans (mul_le_mul hb hc'
    (Finset.prod_nonneg fun c hc0 => le_trans zero_le_one (hc c (hs hc0))) (by positivity))

open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (path_bound two_mul_le B_step one_add_le_B B_anti)

def A (p : ℕ) : ℚ := 1 + 1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def IsRoot (T : Finset ℕ) (p : ℕ) : Prop := ∀ c ∈ T, ¬ c ∣ p+1

theorem roots_bound {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T) (β : ℕ → ℚ)
    (hA : ∀ p ∈ T, A p ≤ β p)
    (hedge : ∀ p ∈ T, ∀ c ∈ T, c ∣ p+1 → A c * β p ≤ β c) :
    ∃ R ⊆ T, (∀ p ∈ R, IsRoot T p) ∧
      ∏ p ∈ T, A p ≤ ∏ r ∈ R, β r := by
  classical
  let g (p : ℕ) := if h : ∃ c ∈ T, c ∣ p+1 then h.choose else 0
  have spec p (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases hx : ∃ c ∈ T, c ∣ p+1
    · simpa [g,hx] using hx.choose_spec.2
    · have hzero : 0 ∈ T := by simpa [g,hx] using hg
      have := (h.future_prime 0 hzero).2.1
      omega
  have spec' p (hn : g p ∉ T) : IsRoot T p := by
    intro c hc hdiv
    have hx : ∃ z ∈ T, z ∣ p+1 := ⟨c,hc,hdiv⟩
    exact hn (by simpa [g,hx] using hx.choose_spec.1)
  refine ⟨T.filter (fun p => g p ∉ T), Finset.filter_subset _ _,
    fun p hp => spec' p (Finset.mem_filter.mp hp).2,?_⟩
  apply path_bound g β T.card T rfl (fun p hp => (h.future_prime p hp).1.pos)
  · intro p hp hg
    obtain ⟨hgp,hgv,_⟩ := h.future_prime _ hg
    obtain ⟨hpp,hpv,_⟩ := h.future_prime p hp
    have := two_mul_le hgp (by omega) hpp (by omega) (spec p hg)
    omega
  · intro p hp q hq hg he
    obtain ⟨hgp,hgv,_⟩ := h.future_prime _ hg
    exact h.unique_supply p hp q hq (g p) hgp (by omega) (by omega)
      (spec p hg) (he ▸ spec q (he ▸ hg))
  · exact hA
  · exact fun p hp hg => hedge p hp _ hg (spec p hg)

theorem old_children {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {p : ℕ} (hp : p ∈ T) (hr : IsRoot T p) {c : ℕ} (hc : c.Prime)
    (hc2 : c ≠ 2) (hc5 : c ≠ 5) (hd : c ∣ p+1) : c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc5 hd) with h | h
  · exact List.mem_toFinset.mp h
  · exact (hr c h hd).elim

end FixedSupplierPrices

/- Arithmetic weights and root prices for the 625 finite checker. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_step B_anti two_mul_le one_add_le_B two_pow_of_no_odd_prime)

theorem future_mod_three {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {p : ℕ} (hp : p ∈ T) : p%3=1 := by
  obtain ⟨hpp,h7,_⟩ := h.future_prime p hp
  have h0 : ¬ 3 ∣ p := fun hh => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hh
    omega
  have h1 : ¬ 3 ∣ p+1 := by
    intro hd
    rcases Finset.mem_union.mp (h.children p hp 3 Nat.prime_three (by decide) (by decide) hd) with hs | ht
    · have := (h.slots_prime 3 (List.mem_toFinset.mp hs)).2.1
      omega
    · have := (h.future_prime 3 ht).2.1
      omega
  omega

def nextLower (reject : ℕ → Bool) (c : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k*c-1
  | d+1, k => if reject (k*c-1) then nextLower reject c d (k+6) else k*c-1

theorem nextLower_ge (reject : ℕ → Bool) (c d k : ℕ) : k*c-1 ≤ nextLower reject c d k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [nextLower]
    split
    · exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right c (by omega : k ≤ k+6)) 1).trans (ih (k+6))
    · rfl

theorem nextLower_le {reject : ℕ → Bool} (hsound : ∀ n, reject n = true → ¬ n.Prime)
    {p c : ℕ} (hp : p.Prime) (d k m : ℕ) (hpos : 0 < c) (hk : k ≤ m)
    (hcon : m%6=k%6) (he : m*c = p+1) : nextLower reject c d k ≤ p := by
  induction d generalizing k with
  | zero =>
    have := Nat.mul_le_mul_right c hk
    unfold nextLower
    omega
  | succ d ih =>
    rw [nextLower]
    split
    next h =>
      have hne : k ≠ m := by
        rintro rfl
        have hk' : k*c-1=p := by omega
        exact hsound p (hk' ▸ h) hp
      exact ih (k+6) (by omega) (by omega)
    next =>
      have := Nat.mul_le_mul_right c hk
      omega

def firstParent (reject : ℕ → Bool) (c : ℕ) : ℕ := nextLower reject c 5 2
def gamma (reject : ℕ → Bool) (c : ℕ) : ℚ := A c * B (firstParent reject c)

theorem Apos (p : ℕ) : 0 < A p := by unfold A; positivity
theorem Bone {p : ℕ} (hp : 2 ≤ p) : 1 ≤ B p :=
  (show (1:ℚ) ≤ A p from le_add_of_nonneg_right (by positivity)).trans (one_add_le_B hp)

theorem gamma_le_B (reject : ℕ → Bool) {p : ℕ} (hp : 2 ≤ p) : gamma reject p ≤ B p := by
  have hlo : 2*p-1 ≤ firstParent reject p := nextLower_ge _ _ _ _
  exact B_step hp (by omega)

theorem A_le_gamma (reject : ℕ → Bool) {p : ℕ} (hp : 2 ≤ p) : A p ≤ gamma reject p := by
  have hlo : 2*p-1 ≤ firstParent reject p := nextLower_ge _ _ _ _
  have hh := Bone (by omega : 2 ≤ firstParent reject p)
  exact le_mul_of_one_le_right (Apos p).le hh

theorem gamma_edge {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {reject : ℕ → Bool} (hr : ∀ n, reject n = true → ¬ n.Prime)
    {p c : ℕ} (hp : p ∈ T) (hc : c ∈ T) (hd : c ∣ p+1) :
    A c * gamma reject p ≤ gamma reject c := by
  obtain ⟨hpp,h7,_⟩ := h.future_prime p hp
  obtain ⟨hcp,h7c,_⟩ := h.future_prime c hc
  have hpm := future_mod_three h hp
  have hcm := future_mod_three h hc
  have hoddp := hpp.eq_two_or_odd.resolve_left (by omega)
  have hodd := hcp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨m,hm⟩ := hd
  have hm2 := congrArg (fun z : ℕ => z%2) hm
  have hm3 := congrArg (fun z : ℕ => z%3) hm
  change (p+1)%2=(c*m)%2 at hm2
  change (p+1)%3=(c*m)%3 at hm3
  rw [Nat.mul_mod,hodd] at hm2
  rw [Nat.mul_mod,hcm] at hm3
  simp only [one_mul,Nat.mod_mod] at hm2 hm3
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm
  rw [Nat.add_mod,hoddp] at hm2
  rw [Nat.add_mod,hpm] at hm3
  norm_num at hm2 hm3
  have z2 := Nat.mod_mod_of_dvd m (by decide : 2 ∣ 6)
  have z3 := Nat.mod_mod_of_dvd m (by decide : 3 ∣ 6)
  have zm := Nat.mod_lt m (by decide : 0 < 6)
  have hm' : 2 ≤ m ∧ m%6=2%6 := by
    interval_cases z : m%6 <;> norm_num [z] at z2 z3 ⊢ <;> omega
  have hl := nextLower_le (c:=c) hr hpp 5 2 m (by omega) hm'.1 hm'.2 (by simpa [Nat.mul_comm] using hm.symm)
  have hb := gamma_le_B reject (by omega : 2 ≤ p)
  have hc2 : 2*c-1 ≤ firstParent reject c := nextLower_ge _ _ _ _
  exact mul_le_mul_of_nonneg_left (hb.trans (B_anti (by omega : 2 ≤ firstParent reject c) hl)) (Apos c).le

def oldKids (s : St) (p : ℕ) := s.slots.toFinset.filter (fun c => c ∣ p+1)

private theorem budgetSum {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 5 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_five.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega

theorem priced_roots {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {β price : ℕ → ℚ} {five rm : ℚ}
    (hA : ∀ p ∈ T, A p ≤ β p)
    (hedge : ∀ p ∈ T, ∀ c ∈ T, c ∣ p+1 → A c * β p ≤ β c)
    (hprice : ∀ c ∈ s.slots.toFinset, 1 ≤ price c) (hf : 1 ≤ five)
    (hMer : ∀ M ⊆ T, (∀ p ∈ M, ∃ k : ℕ, p+1=2^k) → ∏ p ∈ M, β p ≤ rm)
    (hpaid : ∀ p ∈ T, IsRoot T p → (¬ ∃ k : ℕ, p+1=2^k) →
       β p ≤ five^((p+1).factorization 5) * ∏ c ∈ oldKids s p, price c) :
    ∏ p ∈ T, A p ≤ (five^s.b * ∏ c ∈ s.slots.toFinset, price c) * rm := by
  classical
  obtain ⟨R,hRT,hroot,hprod⟩ := roots_bound h β hA hedge
  let S := R.filter (fun p => ¬ ∃ k : ℕ,p+1=2^k)
  let M := R.filter (fun p => ¬ ¬ ∃ k : ℕ,p+1=2^k)
  have hST : S ⊆ T := (Finset.filter_subset _ _).trans hRT
  have hMT : M ⊆ T := (Finset.filter_subset _ _).trans hRT
  have hb : ∑ p ∈ S, (p+1).factorization 5 ≤ s.b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hST (by intros; exact Nat.zero_le _)).trans (budgetSum h)
  have hwp : ∏ p ∈ S, β p ≤ five^s.b * ∏ c ∈ s.slots.toFinset, price c := by
    apply price_bound (oldKids s) β price (fun p => (p+1).factorization 5) five s.b hf
      (fun p hp => (Apos p).le.trans (hA p (hST hp))) hprice (fun _ _ => Finset.filter_subset _ _)
    · intro p hp q hq hne
      apply Finset.disjoint_left.mpr
      intro c hcp hcq
      obtain ⟨hco,hc1⟩ := Finset.mem_filter.mp hcp
      obtain ⟨hprime,h7,_⟩ := h.slots_prime c (List.mem_toFinset.mp hco)
      exact hne (h.unique_supply p (hST hp) q (hST hq) c hprime (by omega) (by omega)
        hc1 (Finset.mem_filter.mp hcq).2)
    · exact hb
    · exact fun p hp => hpaid p (hST hp) (hroot p (Finset.mem_filter.mp hp).1) (Finset.mem_filter.mp hp).2
  have hmp := hMer M hMT (fun p hp => not_not.mp (Finset.mem_filter.mp hp).2)
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun p => ¬ ∃ k : ℕ, p+1=2^k) β] at hprod
  exact hprod.trans (mul_le_mul hwp hmp
    (Finset.prod_nonneg fun p hp => (Apos p).le.trans (hA p (hMT hp)))
    (mul_nonneg (by positivity) (Finset.prod_nonneg (fun c hc => le_trans zero_le_one (hprice c hc)))))

end FixedSupplierPrices

/- A finite verification interface for the 625 root-price bound. Finite
candidate coverage and Fermat/Mersenne certificates reuse the event checker. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti tail_bound two_pow_of_no_odd_prime)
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
    exact False.elim (FiveEvent.divisorReject_sound h hq)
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
    (2^k * 5^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 5 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_five.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 5 <;> simp_all [eq_comm]
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 5 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_five.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
theorem root_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hroot : IsRoot T p) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 5^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 5^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 5 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 5
    · subst q
      have hbound : (p+1).factorization 5 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 5)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (5:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := old_children h hp hroot hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _


def gammaMer (x : ℕ) : ℚ :=
  (∏ p ∈ mValues.toFinset, (if x<p then gamma FiveEvent.trialReject p else 1)) *
    ((2^60 : ℚ)/(2^60-1))

theorem merCost {M : Finset ℕ} {x : ℕ} (hp : ∀ p ∈ M, p.Prime)
    (hm : ∀ p ∈ M, ∃ k : ℕ,p+1=2^k) (hx : ∀ p ∈ M,x<p) :
    ∏ p ∈ M,gamma FiveEvent.trialReject p ≤ gammaMer x := by
  classical
  let G := gamma FiveEvent.trialReject
  let S := M.filter (fun p => p<2^62-1)
  let Q := M.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ M := Finset.filter_subset _ _
  have hQ : Q ⊆ M := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hg1 p (h2 : 2 ≤ p) : 1 ≤ G p :=
    (show (1:ℚ) ≤ A p from le_add_of_nonneg_right (by positivity)).trans (A_le_gamma _ h2)
  have hsmall : (∏ p ∈ S,G p) ≤
      ∏ p ∈ mValues.toFinset,(if x<p then G p else 1) := by
    calc
      _ = ∏ p ∈ S,(if x<p then G p else 1) :=
        Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
      _ ≤ _ := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsub
        · intro p hps
          rw [if_pos (hx p (hS hps))]
          exact le_trans zero_le_one (hg1 p (hp p (hS hps)).two_le)
        · intro p hpm _
          split
          · exact hg1 p (mValues_ge p (List.mem_toFinset.mp hpm))
          · rfl
  have hlarge : (∏ p ∈ Q,G p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have hh := mersenne_large (2^62-2) Q (fun p hq => hp p (hQ hq))
      (fun p hq => hm p (hQ hq))
      (fun p hq => by have := (Finset.mem_filter.mp hq).2; omega)
    have he : (mt (2^62-2)).val = (2^60 : ℚ)/(2^60-1) := by
      have ht : mt (2^62-2) = ⟨2^60,2^60-1⟩ := by decide
      rw [ht]
      norm_num [Frac.val]
    rw [he] at hh
    exact (Finset.prod_le_prod
      (fun p hq => le_trans zero_le_one (hg1 p (hp p (hQ hq)).two_le))
      (fun p hq => gamma_le_B _ (hp p (hQ hq)).two_le)).trans hh
  rw [← Finset.prod_filter_mul_prod_filter_not M (fun p => p<2^62-1) (gamma FiveEvent.trialReject)]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p hq => le_trans zero_le_one (hg1 p (hp p (hQ hq)).two_le))
    (Finset.prod_nonneg fun p hm => by
      split
      · exact le_trans zero_le_one (hg1 p (mValues_ge p (List.mem_toFinset.mp hm)))
      · norm_num)

end FixedSupplierPrices

/- Finite root checks are integer cross multiplications. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

def prodF (S : Finset ℕ) (f : ℕ → Frac) : Frac := ⟨∏ p ∈ S,(f p).n,∏ p ∈ S,(f p).d⟩
theorem prodF_val (S : Finset ℕ) (f : ℕ → Frac) :
    (prodF S f).val = ∏ p ∈ S,(f p).val := by
  simp [prodF,Frac.val,Finset.prod_div_distrib]

theorem fmul (a b : Frac) : (a.mul b).val = a.val*b.val := by
  simp [Frac.mul,Frac.val,div_mul_div_comm]

theorem fpow (a : Frac) (k : ℕ) : (a.pow k).val = a.val^k := by simp [Frac.pow,Frac.val,div_pow]

theorem bval {p : ℕ} (hp : 2 ≤ p) : (bWeight p).val = B p := by
  simp [bWeight,Frac.val,B,Nat.cast_sub (by omega : 1 ≤ p)]
theorem aval {p : ℕ} (hp : 0 < p) : (aWeight p).val = A p := by
  have hz : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight,Frac.val,A,Nat.cast_add,Nat.cast_one]
  field_simp

def gammaF (p : ℕ) : Frac := (aWeight p).mul (bWeight (firstParent FiveEvent.trialReject p))
theorem gammaF_val {p : ℕ} (hp : 2 ≤ p) : (gammaF p).val = gamma FiveEvent.trialReject p := by
  have hb : 2*p-1 ≤ firstParent FiveEvent.trialReject p := nextLower_ge _ _ _ _
  rw [gammaF,fmul,aval (by omega),bval (by omega)]
  rfl

def merF (x : ℕ) : Frac := (prodF mValues.toFinset
    (fun p => if x<p then gammaF p else ⟨1,1⟩)).mul ⟨2^60,2^60-1⟩
theorem merF_val (x : ℕ) : (merF x).val = gammaMer x := by
  rw [merF,fmul,prodF_val,gammaMer]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    by_cases hxp : x<p
    · rw [if_pos hxp,if_pos hxp]
      have h2 : ∀ r ∈ mValues,2 ≤ r := by decide
      exact gammaF_val (h2 p (List.mem_toFinset.mp hp))
    · simp [hxp,Frac.val]
  · norm_num [Frac.val]

def priceCap (s : St) (x : ℕ) (price : ℕ → Frac) (five : Frac) : Frac :=
  s.w.mul (((five.pow s.b).mul (prodF s.slots.toFinset price)).mul (merF x))

end FixedSupplierPrices

/- Allocate each direct non-Mersenne root to its least old prime child,
or to 5 when it has no old child. This computes and proves the prices
in one pass, with no separately transmitted or rechecked candidate hints. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

def key (s : St) (p : ℕ) : ℕ :=
  if hh : (oldKids s p).Nonempty then (oldKids s p).min' hh else 5

def readPrice (tail : Frac) (t : List (ℕ × Frac)) (k : ℕ) : Frac :=
  (t.lookup k).getD tail

def smallLE (a b : Frac) : Bool := decide (a.n*b.d ≤ b.n*a.d)

theorem smallLE_iff {a b : Frac} (ha : 0<a.d) (hb : 0<b.d) :
    smallLE a b = true ↔ a.val ≤ b.val := by
  rw [smallLE,decide_eq_true_eq]
  change _ ↔ (a.n:ℚ)/a.d ≤ (b.n:ℚ)/b.d
  rw [div_le_div_iff₀ (by exact_mod_cast ha : (0:ℚ)<a.d) (by exact_mod_cast hb : (0:ℚ)<b.d)]
  norm_cast

theorem gammaDen {p : ℕ} (hp : 7≤p) : 0 < (gammaF p).d := by
  have hh : 2*p-1 ≤ firstParent FiveEvent.trialReject p := nextLower_ge _ _ _ _
  change 0 < p * (firstParent FiveEvent.trialReject p - 1)
  exact Nat.mul_pos (by omega) (by omega)

def basic (cfg : Cfg) (p : ℕ) : Bool :=
  decide (7≤p) && decide (p%3=1) && !cfg.fixed.contains p &&
    !(decide (p+1=2^(Nat.log2 (p+1))))

def tab (cfg : Cfg) (s : St) (tail : Frac) (reject : ℕ → Bool) :
    List ℕ → List (ℕ × Frac)
  | [] => []
  | p::ps =>
    let t := tab cfg s tail reject ps
    if basic cfg p && !smallLE (gammaF p) (readPrice tail t (key s p)) && !reject p
    then (key s p,gammaF p)::t else t

theorem read_cons {k a : ℕ} {v tail : Frac} {t : List (ℕ × Frac)} :
    readPrice tail ((k,v)::t) a = if a=k then v else readPrice tail t a := by
  by_cases h : a=k
  · subst a
    simp [readPrice]
  · have hh : (a == k) = false := beq_eq_false_iff_ne.mpr h
    simp [readPrice,List.lookup_cons,h,hh]

theorem tab_spec (cfg : Cfg) (s : St) (tail : Frac) (ht : 0<tail.d)
    (reject : ℕ → Bool) (ps : List ℕ) :
    (∀ k, 0 < (readPrice tail (tab cfg s tail reject ps) k).d ∧
      tail.val ≤ (readPrice tail (tab cfg s tail reject ps) k).val) ∧
    (∀ p ∈ ps, basic cfg p = true → reject p = false →
      (gammaF p).val ≤ (readPrice tail (tab cfg s tail reject ps) (key s p)).val) := by
  induction ps with
  | nil =>
    exact ⟨fun _ => ⟨ht,le_rfl⟩, by simp⟩
  | cons p ps ih =>
    let t := tab cfg s tail reject ps
    let g := gammaF p
    let k := key s p
    by_cases hguard : (basic cfg p && !smallLE g (readPrice tail t k) && !reject p) = true
    · obtain ⟨hbg,hr⟩ := Bool.and_eq_true_iff.mp hguard
      obtain ⟨hbasic,hnle⟩ := Bool.and_eq_true_iff.mp hbg
      have h7 : 7≤p := by
        simp only [basic,Bool.and_eq_true,decide_eq_true_eq] at hbasic
        exact hbasic.1.1.1
      have hg : 0<g.d := gammaDen h7
      have hprior := ih.1 k
      have hge : (readPrice tail t k).val ≤ g.val := by
        apply le_of_lt
        by_contra! hbad
        have hy := (smallLE_iff hg hprior.1).mpr hbad
        change smallLE g (readPrice tail t k) = true at hy
        simp [hy] at hnle
      have htab : tab cfg s tail reject (p::ps) = (k,g)::t := by
        unfold tab
        exact if_pos hguard
      have hmono i : (readPrice tail t i).val ≤ (readPrice tail ((k,g)::t) i).val := by
        rw [read_cons]
        split
        next he => simpa [he] using hge
        next => rfl
      constructor
      · intro i
        rw [htab,read_cons]; split
        next he => subst i; exact ⟨hg,hprior.2.trans hge⟩
        next => exact ih.1 i
      · intro q hq hqb hqr
        rw [htab]
        rcases List.mem_cons.mp hq with he | he
        · subst q; rw [read_cons,if_pos rfl]
        · exact (ih.2 q he hqb hqr).trans (hmono (key s q))
    · have htab : tab cfg s tail reject (p::ps) = t := by
        unfold tab
        exact if_neg hguard
      constructor
      · intro i
        rw [htab]
        exact ih.1 i
      · intro q hq hqb hqr
        rw [htab]
        rcases List.mem_cons.mp hq with he | he
        · subst q
          have h7 : 7≤p := by
            simp only [basic,Bool.and_eq_true,decide_eq_true_eq] at hqb
            exact hqb.1.1.1
          have hle : smallLE g (readPrice tail t k)=true := by
            by_contra hh
            simp [hqb,hh,hqr] at hguard
          exact (smallLE_iff (gammaDen h7) (ih.1 k).1).mp hle
        · exact ih.2 q he hqb hqr

end FixedSupplierPrices

/- Soundness of the single-pass root-price bound for valid states. -/
namespace FixedSupplierPrices
open FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

theorem cap_from_point_cost {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x ≤ H) (hK : H+1 ≤ 2^cfg.K)
    (hTx : ∀ p ∈ T,x<p) (price : ℕ → Frac) (five : Frac)
    (hB5 : B (H+1) ≤ five.val)
    (hbprice : ∀ c ∈ s.slots.toFinset,B (H+1) ≤ (price c).val)
    (hfinite : ∀ p ∈ T, IsRoot T p → (¬∃ k,p+1=2^k) →
      p ∈ FiveEvent.boundedCandidates cfg.K s.b x H s.slots →
       gamma FiveEvent.trialReject p ≤ five.val^((p+1).factorization 5) *
        ∏ c ∈ oldKids s p,(price c).val) :
    s.w.val * (∏ p ∈ T, A p) ≤ (priceCap s x price five).val := by
  have hH2 : 2 ≤ H+1 := by have := h.last_ge; omega
  have hB1 := Bone hH2
  have h1price c (hc : c ∈ s.slots.toFinset) : 1 ≤ (price c).val := hB1.trans (hbprice c hc)
  have hf1 := hB1.trans hB5
  have hh := priced_roots h (β := gamma FiveEvent.trialReject)
    (fun p hp => A_le_gamma _ (by have := (h.future_prime p hp).2.1; omega))
    (fun _ hp _ hc hd => gamma_edge h (fun _ => FiveEvent.trialReject_sound) hp hc hd)
    h1price hf1 (rm := gammaMer x)
    (fun M hM hm => merCost (fun p hp => (h.future_prime p (hM hp)).1) hm (fun p hp => hTx p (hM hp)))
  have hfinal := hh (fun p hp hroot hnm => by
    obtain ⟨hpr,h7,_⟩ := h.future_prime p hp
    by_cases hsmall : p≤H
    · have hd := root_dvd h hp hroot (by omega : p+1 ≤ 2^cfg.K)
      have hmem := FiveEvent.bounded_candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩) hpr h7 (hTx p hp) hsmall hd
      exact hfinite p hp hroot hnm hmem
    · have hG := (gamma_le_B FiveEvent.trialReject (by omega : 2 ≤ p)).trans
          (B_anti hH2 (by omega : H+1 ≤ p))
      have hprec : ∀ c ∈ oldKids s p,1 ≤ (price c).val :=
        fun c hc => h1price c (Finset.mem_filter.mp hc).1
      have hone := Finset.one_le_prod hprec
      have hpow := one_le_pow₀ hf1 (n := (p+1).factorization 5)
      obtain hm|⟨c,hc,hd,ho⟩ := Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p+1)
      · exact (hnm hm).elim
      · by_cases hc5 : c=5
        · subst c
          have hj := Nat.prime_five.factorization_pos_of_dvd (by omega : p+1≠0) hd
          exact ((hG.trans hB5).trans (le_self_pow₀ hf1 hj.ne')).trans
            (le_mul_of_one_le_right (le_trans zero_le_one hpow) hone)
        · have ho2 : c ≠ 2 := by intro he; subst c; norm_num at ho
          have hco := old_children h hp hroot hc ho2 hc5 hd
          have hcm : c ∈ oldKids s p := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hco,hd⟩
          have hle : (price c).val ≤ ∏ r ∈ oldKids s p,(price r).val := by
            calc
              _ = ∏ r ∈ ({c} : Finset ℕ),(price r).val := by simp
              _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hcm)
                (fun r hr => by rw [Finset.mem_singleton.mp hr]; exact le_trans zero_le_one (hprec c hcm))
                (fun r hr _ => hprec r hr)
          exact ((hG.trans (hbprice c (List.mem_toFinset.mpr hco))).trans hle).trans
            (le_mul_of_one_le_left (le_trans zero_le_one hone) hpow))
  rw [priceCap,fmul,fmul,fmul,fpow,prodF_val,merF_val]
  exact mul_le_mul_of_nonneg_left hfinal (by unfold Frac.val; positivity)

def detPrices (cfg : Cfg) (s : St) (x H : ℕ) (reject : ℕ → Bool) : ℕ → Frac :=
  let tail := bWeight (H+1)
  readPrice tail (tab cfg s tail reject (FiveEvent.boundedCandidates cfg.K s.b x H s.slots))

def detCap (cfg : Cfg) (s : St) (x H : ℕ) (reject : ℕ → Bool) : Frac :=
  let price := detPrices cfg s x H reject
  priceCap s x price (price 5)

theorem detCap_sound {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x ≤ H) (hK : H+1 ≤ 2^cfg.K)
    (hTx : ∀ p ∈ T,x<p) (reject : ℕ → Bool)
    (hr : ∀ {p}, reject p = true → ¬p.Prime) :
    s.w.val * (∏ p ∈ T,A p) ≤ (detCap cfg s x H reject).val := by
  let price := detPrices cfg s x H reject
  have hH2 : 2 ≤ H+1 := by have := h.last_ge; omega
  have hd : 0 < (bWeight (H+1)).d := by change 0<H+1-1; omega
  have ht := tab_spec cfg s (bWeight (H+1)) hd reject
    (FiveEvent.boundedCandidates cfg.K s.b x H s.slots)
  have hbase k : B (H+1) ≤ (price k).val := by
    simpa only [price,detPrices,bval hH2] using (ht.1 k).2
  have h1 k := (Bone hH2).trans (hbase k)
  apply cap_from_point_cost h hx hH hK hTx price (price 5) (hbase _) (fun c _ => hbase c)
  intro p hp hroot hnm hmem
  obtain ⟨hpr,h7,_⟩ := h.future_prime p hp
  have hfixed := h.excluded p hp
  have hnp : p+1 ≠ 2^Nat.log2 (p+1) := fun he => hnm ⟨_,he⟩
  have hbasic : basic cfg p = true := by
    simp [basic,h7,future_mod_three h hp,hfixed,hnp]
  have hr0 : reject p = false := by
    cases he : reject p with
    | false => rfl
    | true => exact (hr he hpr).elim
  have hbound : gamma FiveEvent.trialReject p ≤ (price (key s p)).val := by
    simpa only [price,detPrices,gammaF_val (by omega : 2≤p)] using ht.2 p hmem hbasic hr0
  apply hbound.trans
  have hone := Finset.one_le_prod (s:=oldKids s p) (fun c _ => h1 c)
  have hpow := one_le_pow₀ (h1 5) (n := (p+1).factorization 5)
  by_cases hkids : (oldKids s p).Nonempty
  · have hm : key s p ∈ oldKids s p := by simp [key,hkids,Finset.min'_mem]
    have hle : (price (key s p)).val ≤ ∏ r ∈ oldKids s p,(price r).val := by
      calc
        _ = ∏ r ∈ ({key s p} : Finset ℕ),(price r).val := by simp
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hm)
          (fun r _ => le_trans zero_le_one (h1 r)) (fun r _ _ => h1 r)
    exact hle.trans (le_mul_of_one_le_left (le_trans zero_le_one hone) hpow)
  · have hk : key s p = 5 := by simp [key,hkids]
    rw [hk]
    obtain hmer|⟨c,hc,hdv,hod⟩ := Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p+1)
    · exact (hnm hmer).elim
    · have hc5 : c=5 := by
        by_contra hno
        have ho2 : c≠2 := by intro he; subst c; norm_num at hod
        have hco := old_children h hp hroot hc ho2 hno hdv
        exact hkids ⟨c,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hco,hdv⟩⟩
      subst c
      have hj := Nat.prime_five.factorization_pos_of_dvd (by omega : p+1≠0) hdv
      exact (le_self_pow₀ (h1 5) hj.ne').trans
        (le_mul_of_one_le_right (le_trans zero_le_one hpow) hone)

theorem det_reject {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x ≤ H) (hK : H+1 ≤ 2^cfg.K)
    (hTx : ∀ p ∈ T,x<p) (reject : ℕ → Bool) (hr : ∀ {p},reject p = true → ¬p.Prime)
    (hcap : ltL cfg (detCap cfg s x H reject) = true) : False := by
  let v := detCap cfg s x H reject
  have hh : v.n*cfg.lower.d < cfg.lower.n*v.d := of_decide_eq_true hcap
  have hd : 0<v.d := by
    by_contra! he
    have hz : v.d=0 := by omega
    rw [hz,Nat.mul_zero] at hh
    omega
  have hlo := h.weight_lo.trans (detCap_sound h hx hH hK hTx reject hr)
  apply (not_lt_of_ge hlo)
  apply (div_lt_div_iff₀ (by exact_mod_cast hd : (0:ℚ)<v.d)
    (by exact_mod_cast cfg.lowerDen : (0:ℚ)<cfg.lower.d)).mpr
  exact_mod_cast hh

end FixedSupplierPrices

/- A list-only executable equivalent of the least-child selection. -/
namespace FixedSupplierPrices
open FiveLarge

def keyFast (s : St) (p : ℕ) : ℕ :=
  ((s.slots.filter (fun c => decide (c ∣ p+1))).min?).getD 5

theorem keyFast_eq (s : St) (p : ℕ) : keyFast s p = key s p := by
  let l := s.slots.filter (fun c => decide (c ∣ p+1))
  have hmem c : c ∈ l ↔ c ∈ oldKids s p := by
    simp [l,oldKids]
  change l.min?.getD 5 = _
  unfold key
  split
  next h =>
    have hm : l.min? = some ((oldKids s p).min' h) :=
      List.min?_eq_some_iff.mpr ⟨(hmem _).mpr (Finset.min'_mem _ h),
        fun c hc => Finset.min'_le _ c ((hmem c).mp hc)⟩
    simp [hm]
  next h =>
    have he : l = [] := List.eq_nil_iff_forall_not_mem.mpr (fun c hc => h ⟨c,(hmem c).mp hc⟩)
    simp [he]

end FixedSupplierPrices

/- Precomputed Mersenne tail weights at the nine possible cutoffs. -/
namespace FixedSupplierPrices
open FiveLarge

theorem merF_congr (x y : ℕ) (h : ∀ p ∈ mValues, x<p ↔ y<p) : merF x = merF y := by
  unfold merF
  congr 1
  unfold prodF
  congr 1 <;> apply Finset.prod_congr rfl <;> intro p hp <;>
    simp only [h p (List.mem_toFinset.mp hp)]

def merFast (x : ℕ) : Frac :=
  if x<3 then ⟨24353536388033257569392073560402629202077481790546297796742362475322396801196014081644383004788407132691165876070645760,8483167627035619312797451529525249917847457361926240696111010578736726297214908411044313452632851824357963961466880000⟩ else
  if x<7 then ⟨1014730682834719065391336398350109550086561741272762408197598436471766533383167253401849291866183630528798578169610240,706930635586301609399787627460437493153954780160520058009250881561393858101242367587026121052737652029830330122240000⟩ else
  if x<31 then ⟨9060095382452848798136932128125978125772872689935378644621414611355058333778279048230797248805210986864273019371520,8415840899836923921426043184052827299451842620958572119157748590016593548824313899845549060151638714640837263360000⟩ else
  if x<127 then ⟨4566580333897605240996437564579626071458101154201299720071277525884606015009213229955038935889723279669492449280,4524645645073615011519378055942380268522496032773425870514918596783114811195867688089004871049268126150987776000⟩ else
  if x<8191 then ⟨20065471798973588833118486205443379461904620510234901047838501502234805676186433272791755729267977009233920,20060321544803925531670648258239254223072710651084565290996837078736232936067371107722409338198145554688000⟩ else
  if x<131071 then ⟨149517666521831471621614208315554421436380104436471970413638342565591635775171024164942459363655680,149515792332332395048607119925091658740613567282925445666912753185106624338331456647468500733913600⟩ else
  if x<524287 then ⟨621652859511759841353204975177024653605666361080157817473912269568859037361338329333760,621650487515339359961962985099658089168415264875090600628204035763282140557341362224800⟩ else
  if x<2147483647 then ⟨1130782120931604512100125894137152907869520064687147472549005115278208532480,1130782119878481594384717026276559146883593777822613897828860298535830028200⟩ else
  if x<2305843009213693951 then ⟨122599643269271108615498642340628099773346847363474391040,122599643269271108450674370863298531655484451377037443050⟩ else
  ⟨1152921504606846976,1152921504606846975⟩

theorem merFast_eq (x : ℕ) : merFast x=merF x := by
  unfold merFast
  split_ifs
  · rw [merF_congr x 0 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 3 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 7 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 31 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 127 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 8191 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 131071 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 524287 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 2147483647 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel
  · rw [merF_congr x 2305843009213693951 (by
      intro p hp
      simp only [mValues,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)]
    decide +kernel

end FixedSupplierPrices

/- One gcd with the primorial replaces a scan of the 16 trial divisors. -/
namespace FixedSupplierPrices
open FiveLarge

def trialFast (y : ℕ) : Bool :=
  if y≤53 then FiveEvent.trialReject y else decide (y.gcd 32589158477190044730 ≠ 1)

theorem trialFast_eq (y : ℕ) : trialFast y = FiveEvent.trialReject y := by
  by_cases hy : y≤53
  · simp [trialFast,hy]
  · rw [trialFast,if_neg hy]
    apply Bool.eq_iff_iff.mpr
    change (decide (y.gcd _ ≠ 1) = true) ↔ FiveEvent.trialReject y = true
    rw [decide_eq_true_eq]
    change ¬ Nat.Coprime y 32589158477190044730 ↔ _
    have he : (∏ z ∈ FiveEvent.trialBases.toFinset,z) = 32589158477190044730 := by decide +kernel
    rw [← he,Nat.coprime_prod_right_iff]
    push Not
    simp only [List.mem_toFinset,FiveEvent.trialReject,List.any_eq_true,FiveEvent.divisorReject,decide_eq_true_eq]
    have hp : ∀ a ∈ FiveEvent.trialBases,a.Prime ∧ a≤53 := by decide +kernel
    constructor
    · rintro ⟨a,ha,hn⟩
      obtain ⟨hpr,h53⟩ := hp a ha
      have hdiv : a ∣ y := by
        by_contra hd
        exact hn ((hpr.coprime_iff_not_dvd.mpr hd).symm)
      exact ⟨a,ha,hpr.one_lt,by omega,Nat.mod_eq_zero_of_dvd hdiv⟩
    · rintro ⟨a,ha,_,_,hz⟩
      exact ⟨a,ha,fun hc => (hp a ha).1.coprime_iff_not_dvd.mp (Nat.Coprime.symm hc) (Nat.dvd_of_mod_eq_zero hz)⟩

def gammaFast (p : ℕ) : Frac := (aWeight p).mul (bWeight (firstParent trialFast p))

theorem gammaFast_eq (p : ℕ) : gammaFast p = gammaF p := by
  rw [gammaFast,show trialFast = FiveEvent.trialReject from funext trialFast_eq]
  rfl

end FixedSupplierPrices

/- Executable single-pass certificate using list products and precomputed
Mersenne cutoffs. Each replacement is proved equal to the kernel-checked bound. -/
namespace FixedSupplierPrices
open FiveLarge

def tabFast (cfg : Cfg) (s : St) (tail : Frac) (reject : ℕ → Bool) :
    List ℕ → List (ℕ × Frac)
  | [] => []
  | p :: ps =>
    let t := tabFast cfg s tail reject ps
    let k := keyFast s p
    let g := gammaFast p
    if basic cfg p && !smallLE g (readPrice tail t k) && !reject p then (k,g)::t else t

theorem tabFast_eq (cfg : Cfg) (s : St) (tail : Frac) (reject : ℕ → Bool) (L : List ℕ) :
    tabFast cfg s tail reject L = tab cfg s tail reject L := by
  induction L with
  | nil => rfl
  | cons p ps hi => simp only [tabFast,tab,keyFast_eq,gammaFast_eq,hi]

def prodList (f : ℕ → Frac) : List ℕ → Frac
  | [] => ⟨1,1⟩
  | c::cs => (f c).mul (prodList f cs)

theorem prodList_eq (f : ℕ → Frac) (L : List ℕ) (hn : L.Nodup) :
    prodList f L = prodF L.toFinset f := by
  induction L with
  | nil => simp [prodList,prodF]
  | cons c cs hi =>
    obtain ⟨hc,hn⟩ := List.nodup_cons.mp hn
    simp [prodList,hi hn,prodF,Frac.mul,Finset.prod_insert,hc]

def detCapFast (cfg : Cfg) (s : St) (x H : ℕ) (reject : ℕ → Bool) : Frac :=
  let tail := bWeight (H+1)
  let t := tabFast cfg s tail reject (FiveEvent.boundedCandidates cfg.K s.b x H s.slots)
  let price := readPrice tail t
  s.w.mul ((((price 5).pow s.b).mul (prodList price s.slots)).mul (merFast x))

theorem detCapFast_eq (cfg : Cfg) (s : St) (x H : ℕ) (reject : ℕ → Bool) (hs : s.slots.Nodup) :
    detCapFast cfg s x H reject = detCap cfg s x H reject := by
  simp [detCapFast,detCap,priceCap,detPrices,tabFast_eq,merFast_eq,prodList_eq _ _ hs]

theorem det_reject_fast {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x ≤ H) (hK : H+1 ≤ 2^cfg.K)
    (hTx : ∀ p ∈ T,x<p) (reject : ℕ → Bool) (hr : ∀ {p}, reject p = true → ¬p.Prime)
    (hcap : ltL cfg (detCapFast cfg s x H reject) = true) : False := by
  rw [detCapFast_eq _ _ _ _ _ h.slots_nodup] at hcap
  exact det_reject h hx hH hK hTx reject hr hcap

end FixedSupplierPrices

namespace FivePricePack
open FiveLarge FivePreorder FixedSupplierPrices
def extraPool (p : Nat) : Nat := let i := p%59; (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 1 else (if i < 2 then 295647596178095501 else 740230712023400122739)) else (if i < 5 then (if i < 4 then 30215040543055 else 41148147246450186882384991743388603) else (if i < 6 then 6164545139 else 1099007950935263550616147))) else (if i < 10 then (if i < 8 then 622755056731663174325687811626585973491 else (if i < 9 then 164580718533772654961010719 else 772044991814143)) else (if i < 12 then (if i < 11 then 15994274903455909066729 else 268770709847910307729) else (if i < 13 then 256717511708801132200873 else 31374321359225511938659)))) else (if i < 21 then (if i < 17 then (if i < 15 then 396681151358185698733 else (if i < 16 then 15502416428853063617149189 else 895215912725900351)) else (if i < 19 then (if i < 18 then 16598843926275461999 else 433262501628819635738079125729) else (if i < 20 then 1871413741591037573484497 else 33588927026762226070921))) else (if i < 25 then (if i < 23 then (if i < 22 then 75091197075799 else 52039642332983) else (if i < 24 then 783394756235892767 else 501401669929002184355031046815883)) else (if i < 27 then (if i < 26 then 485665821341 else 3398326950907083428267548559) else (if i < 28 then 903508859299 else 204194016341156578581781))))) else (if i < 44 then (if i < 36 then (if i < 32 then (if i < 30 then 16266764808880232117767 else (if i < 31 then 6325976049895350263250630240398887453 else 162659919821102590880277115081441)) else (if i < 34 then (if i < 33 then 1576594704682101788376143 else 47635879786311148019) else (if i < 35 then 15409617833728645794901439957493315599 else 3267407257868693539910327))) else (if i < 40 then (if i < 38 then (if i < 37 then 332118621780503 else 587981254106636566450350693005) else (if i < 39 then 10584992389900671287254043862193 else 876580009)) else (if i < 42 then (if i < 41 then 52223826951923437 else 5310722115125092127003) else (if i < 43 then 92134695603299892616718671377911101 else 83438619457554858511435889889059)))) else (if i < 51 then (if i < 47 then (if i < 45 then 3541463845703828888462944209075137933 else (if i < 46 then 783116484114754227364986447192559 else 70231996481617)) else (if i < 49 then (if i < 48 then 134985240980838319061 else 31363463972137141156304190621335491) else (if i < 50 then 18555972892012399 else 1823503670688638483))) else (if i < 55 then (if i < 53 then (if i < 52 then 12449851 else 3703989655668509) else (if i < 54 then 28442937382708984150065657914387 else 17703388389839)) else (if i < 57 then (if i < 56 then 3479681652844699863373935971 else 4471365579987116992022013283) else (if i < 58 then 153554053305399499 else 163393661))))))
def extraWitness (p : Nat) : Nat := 0
def extraReject (p : Nat) : Bool :=
  let g := Nat.gcd p (extraPool p)
  decide (1 < g ∧ g < p)
theorem extraReject_sound {p : ℕ} (h : extraReject p = true) : ¬p.Prime := by
  intro hp
  have hb := of_decide_eq_true h
  have hd := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (extraPool p))
  change 1 < p.gcd (extraPool p) ∧ _ at hb
  omega
def reject (p : Nat) : Bool :=
  FiveEvent.preReject p || extraReject p || FiveEvent.divisorReject p (extraWitness p)
theorem rejectSound (p : ℕ) (h : reject p = true) : ¬p.Prime := by
  simp only [reject,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact FiveEvent.preReject_sound h
  · exact extraReject_sound h
  · exact FiveEvent.divisorReject_sound h
def decode (z : Nat) : Nat × Nat :=
  (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (8,z) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (34,z) else let z := z/2; (10000,z)) else let z := z/2; (28,z))) else let z := z/2; (if z%2=0 then let z := z/2; (4,z) else let z := z/2; (26,z))) else let z := z/2; (if z%2=0 then let z := z/2; (7,z) else let z := z/2; (if z%2=0 then let z := z/2; (6,z) else let z := z/2; (14,z)))) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (11,z) else let z := z/2; (if z%2=0 then let z := z/2; (20,z) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (42,z) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (63,z) else let z := z/2; (44,z)) else let z := z/2; (40,z)) else let z := z/2; (36,z)) else let z := z/2; (46,z)) else let z := z/2; (38,z)) else let z := z/2; (39,z))) else let z := z/2; (32,z)))) else let z := z/2; (16,z)) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (2,z) else let z := z/2; (18,z)) else let z := z/2; (13,z)))) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (15,z) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (24,z) else let z := z/2; (47,z)) else let z := z/2; (30,z))) else let z := z/2; (if z%2=0 then let z := z/2; (10,z) else let z := z/2; (5,z))) else let z := z/2; (if z%2=0 then let z := z/2; (1,z) else let z := z/2; (if z%2=0 then let z := z/2; (9,z) else let z := z/2; (3,z)))) else let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (if z%2=0 then let z := z/2; (31,z) else let z := z/2; (if z%2=0 then let z := z/2; (22,z) else let z := z/2; (12,z))) else let z := z/2; (if z%2=0 then let z := z/2; (27,z) else let z := z/2; (23,z))) else let z := z/2; (0,z))))

def hmax (cfg : Cfg) (x : Nat) : Nat := min (10*x) (2^cfg.K-1)

def mass (cfg : Cfg) (s : St) (x : Nat) : Bool :=
  let H := hmax cfg x
  decide (s.last≤x ∧ x≤H ∧ H+1≤2^cfg.K) && ltL cfg (detCapFast cfg s x H reject)

theorem massSound (cfg : Cfg) (s : St) (x : Nat) (h : mass cfg s x = true)
    (T : Finset Nat) (v : Valid cfg s T) (future : ∀ p ∈ T, x<p) : False := by
  simp only [mass,Bool.and_eq_true,decide_eq_true_eq] at h
  exact det_reject_fast v h.1.1 h.1.2.1 h.1.2.2 future reject (fun {p} => rejectSound p) h.2

theorem close (cfg : Cfg) (root : St) (fuel data : Nat) (refs : List St)
    (h : FivePriceKernel.check decode reject mass cfg fuel data refs [root] = true)
    (hr : Closed (Viable cfg) refs) : ¬Viable cfg root :=
  FivePriceKernel.close decode reject mass rejectSound massSound cfg root fuel data refs h hr
end FivePricePack

/- Experimental one- and two-child direct root prices. -/
namespace FivePairProbe
open FiveLarge FixedSupplierPrices FivePricePack

def maximum (a b : Frac) : Frac := if 0<b.d && smallLE a b then b else a

def firstLift (x d : ℕ) : ℕ :=
  let z := 2*d
  let u := z*2^((x+1)/z).log2
  let v := if x+1<u then u else 2*u
  if v%3=2 then v else 2*v

def priceBase (x H d : ℕ) (v : Frac) : Frac :=
  if H+1 < 2*d then v else
  let y := firstLift x d
  if H+1 < y then v else
  let p := y-1
  if !reject p then maximum v (gammaFast p)
  else if 4*y ≤ H+1 && !reject (4*y-1) then maximum v (gammaFast (4*y-1)) else v

def withFive (x H : ℕ) : ℕ → ℕ → Frac → Frac
  | 0, _, v => v
  | b+1, d, v => if H+1<2*d then v else withFive x H b (5*d) (priceBase x H d v)

def withPairs (x H b r : ℕ) : List ℕ → Frac → Frac
  | [],v => v
  | d::ds,v => if H+1 < 2*r*d then v else withPairs x H b r ds (withFive x H (b+1) (r*d) v)

def slotPrice (x H b r : ℕ) (rs : List ℕ) : Frac :=
  let upper := match rs with
    | a::c::_ => min (H+1) (max (x+1) (2*r*a*c-1))
    | _ => H+1
  withPairs x H b r rs (withFive x H (b+1) r (bWeight upper))

def perPrice (x H b : ℕ) : List ℕ → ℕ → Frac
  | [], _ => bWeight (H+1)
  | r::rs, n => if n=r then slotPrice x H b r rs else perPrice x H b rs n

def foldSlots (x H b : ℕ) : List ℕ → Frac
  | [] => ⟨1,1⟩
  | r::rs => (slotPrice x H b r rs).mul (foldSlots x H b rs)

def pairCap (s : St) (x H : ℕ) : Frac :=
  let lam := withFive x H s.b 5 (bWeight (H+1))
  s.w.mul (((lam.pow s.b).mul (foldSlots x H s.b s.slots)).mul (merFast x))

def sortSt (s : St) : St := {s with slots := s.slots.insertionSort (· ≤ ·)}

def massPair (cfg : Cfg) (s : St) (x : Nat) : Bool :=
  let H := hmax cfg x
  decide (s.last≤x ∧ x≤H ∧ H+1≤2^cfg.K) && ltL cfg (pairCap (sortSt s) x H)

open FivePriceKernel

def check (cfg : Cfg) : Nat → Nat → Nat → List St → List St → Bool
  | 0, _, _, refs, goals => decide (refs=[] ∧ goals=[])
  | _+1, _, _, _, [] => false
  | k+1, data, modes, refs, s::ss =>
    let (hint,tail) := decode data
    if hint=10000 then
      match refs with
      | [] => false
      | r::rs => if r=s then check cfg k tail (modes/2) rs ss else false
    else
      let lo := low cfg s
      let hi := high lo hint
      let es := edges reject cfg s lo hi
      let massOK := if modes%2=1 then massPair cfg s hi else FivePricePack.mass cfg s hi
      boundsOK cfg s lo hi && massOK && es.all (shape s) && check cfg k tail (modes/2) refs (es.map (next s) ++ ss)
end FivePairProbe

/- Bounds for a chain of powers of 2 with one fixed odd factor. -/
namespace FivePairProbe
open FiveLarge FixedSupplierPrices FivePricePack

private theorem peel {P u n : ℕ} (h : P=u*2^n) (hne : P≠u) : ∃ k,P=(2*u)*2^k := by
  cases n with
  | zero => simp at h; exact (hne h).elim
  | succ k => exact ⟨k,by rw [h,pow_succ]; ring⟩

theorem firstLift_complete {x H d e p : ℕ} (hd : 0<d) (hf : p+1=(2*d)*2^e)
    (hx : x<p) (hp : p≤H) (hH : H≤10*x) (hm : p%3=1) :
    p+1=firstLift x d ∨ p+1=4*firstLift x d := by
  let z := 2*d
  let off := ((x+1)/z).log2
  let u := z*2^off
  let v := if x+1<u then u else 2*u
  let y := if v%3=2 then v else 2*v
  change p+1=y ∨ p+1=4*y
  have hz : 0<z := by dsimp [z]; omega
  have hdiv : (x+1)/z ≤ 2^e := by
    have hh := Nat.div_le_div_right (c:=z) (show x+1 ≤ p+1 by omega)
    simpa only [hf,show 2*d=z from rfl,Nat.mul_div_cancel_left _ hz] using hh
  have hoff : off≤e := by
    by_cases hzero : (x+1)/z=0
    · simp [off,hzero]
    · exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp ((Nat.log2_self_le hzero).trans hdiv)
  have hu : p+1=u*2^(e-off) := by dsimp [u]; rw [mul_assoc,← pow_add,Nat.add_sub_of_le hoff]; exact hf
  have hu2 : x+1<2*u := by
    have hb : (x+1)/z < 2^(off+1) := Nat.lt_log2_self
    have hh := (Nat.div_lt_iff_lt_mul hz).mp hb
    simpa only [u,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hh
  have hvg : x+1<v := by dsimp [v]; split <;> omega
  obtain ⟨i,hi⟩ : ∃ i,p+1=v*2^i := by
    dsimp [v]; split
    · exact ⟨_,hu⟩
    · exact peel hu (by omega)
  have hm2 : (p+1)%3=2 := by omega
  have hv0 : v%3≠0 := by
    intro h
    rw [hi,Nat.mul_mod,h] at hm2
    simp at hm2
  have hym : y%3=2 := by dsimp [y]; split <;> omega
  have hyg : x+1<y := by dsimp [y]; split <;> omega
  obtain ⟨k,hk⟩ : ∃ k,p+1=y*2^k := by
    dsimp [y]; split
    · exact ⟨_,hi⟩
    · exact peel hi (by intro he; rw [he] at hm2; contradiction)
  have hk4 : k<4 := by
    by_contra! hno
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) hno
    have hh := Nat.mul_le_mul_left y hpow
    norm_num at hh
    omega
  interval_cases k <;> norm_num at hk <;> omega

theorem max_den {a : Frac} (ha : 0<a.d) (b : Frac) : 0<(maximum a b).d := by
  unfold maximum
  split
  next h => exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  next => exact ha

theorem max_left {a b : Frac} (ha : 0<a.d) : a.val ≤ (maximum a b).val := by
  unfold maximum
  split
  next h =>
    obtain ⟨hp,hab⟩ := Bool.and_eq_true_iff.mp h
    exact (smallLE_iff ha (of_decide_eq_true hp)).mp hab
  next => rfl

theorem max_right {a b : Frac} (ha : 0<a.d) (hb : 0<b.d) : b.val ≤ (maximum a b).val := by
  unfold maximum
  split
  next => rfl
  next hn =>
    have hna : ¬ a.val ≤ b.val := by
      intro hh
      apply hn
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hb,(smallLE_iff ha hb).mpr hh⟩
    exact le_of_lt (lt_of_not_ge hna)

end FivePairProbe

/- The family bound selects at most the first two permitted powers in its range. -/
namespace FivePairProbe
open FiveLarge FixedSupplierPrices FivePricePack
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

theorem firstLift_gt (x : ℕ) {d : ℕ} (hd : 0<d) : x+1<firstLift x d := by
  let z := 2*d
  let off := ((x+1)/z).log2
  let u := z*2^off
  have hz : 0<z := by dsimp [z]; omega
  have hb : (x+1)/z<2^(off+1) := Nat.lt_log2_self
  have hh := (Nat.div_lt_iff_lt_mul hz).mp hb
  have hu : x+1<2*u := by simpa only [u,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hh
  let v := if x+1<u then u else 2*u
  have hv : x+1<v := by dsimp [v]; split <;> omega
  change x+1 < (if v%3=2 then v else 2*v)
  split <;> omega

theorem base_den {x H d : ℕ} {v : Frac} (hv : 0<v.d) : 0<(priceBase x H d v).d := by
  simp only [priceBase]
  split <;> try exact hv
  split <;> try exact hv
  split <;> try exact max_den hv _
  split <;> first | exact max_den hv _ | exact hv

theorem base_mono {x H d : ℕ} {v : Frac} (hv : 0<v.d) : v.val≤(priceBase x H d v).val := by
  simp only [priceBase]
  split
  · exact le_rfl
  · split
    · exact le_rfl
    · split
      · exact max_left hv
      · split
        · exact max_left hv
        · exact le_rfl

private theorem parentThin {c p : ℕ} (hc : 2≤c) (hp : 2*c+1≤p) : B p ≤ A c := by
  have h := B_anti (show 2≤2*c+1 by omega) hp
  have he : ((↑(2*c+1) : ℚ)+1)/((↑(2*c+1) : ℚ)-1) = A c := by
    unfold A
    push_cast
    rw [add_sub_cancel_right]
    have hcq : (0:ℚ)<c := by exact_mod_cast (show 0<c by omega)
    field_simp
    <;> ring
  exact h.trans_eq he

theorem priceBase_hit {x H d e p : ℕ} {v : Frac} (hv : 0<v.d) (hd : 0<d)
    (hx : 3≤x) (hxp : x<p) (hpH : p≤H) (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1)
    (hf : p+1=2*d*2^e) : gamma FiveEvent.trialReject p ≤ (priceBase x H d v).val := by
  let y := firstLift x d
  have hyg : x+1<y := firstLift_gt x hd
  have hs := firstLift_complete hd hf hxp hpH hH hm
  change p+1=y ∨ p+1=4*y at hs
  have hh0 : ¬ H+1<2*d := by
    have hpow : 1≤2^e := Nat.one_le_pow _ _ (by decide)
    have hmul := Nat.mul_le_mul_left (2*d) hpow
    simp only [mul_one,← hf] at hmul
    omega
  have hh1 : ¬ H+1<y := by rcases hs with ha|ha <;> omega
  have hpa : reject p = false := by
    cases he : reject p with
    | false => rfl
    | true => exact (rejectSound p he hpr).elim
  have hpd : 0<(gammaFast p).d := by
    rw [gammaFast_eq]
    have hpar : 2*p-1≤firstParent FiveEvent.trialReject p := nextLower_ge _ _ _ _
    change 0<p*(firstParent FiveEvent.trialReject p-1)
    exact Nat.mul_pos hpr.pos (by omega)
  have hp7 : 2≤p := hpr.two_le
  have hval : (gammaFast p).val=gamma FiveEvent.trialReject p := by rw [gammaFast_eq,gammaF_val hp7]
  unfold priceBase
  rw [if_neg hh0]
  change _≤(if H+1<y then v else if !reject (y-1) then maximum v (gammaFast (y-1)) else
    if 4*y≤H+1 && !reject (4*y-1) then maximum v (gammaFast (4*y-1)) else v).val
  rw [if_neg hh1]
  rcases hs with he|he
  · have he' : y-1=p := by omega
    rw [he',hpa]; simpa [← hval] using max_right hv hpd
  · have he' : 4*y-1=p := by omega
    rw [he']
    by_cases hrej : reject (y-1)=true
    · simp only [hrej,Bool.not_true, Bool.false_eq_true,reduceIte,hpa,Bool.not_false,Bool.and_true]
      rw [if_pos (decide_eq_true (by omega))]
      rw [← hval]; exact max_right hv hpd
    · have hr0 : reject (y-1)=false := by cases he : reject (y-1) <;> simp_all
      simp [hr0]
      have hc2 : 2≤y-1 := by omega
      have hd7 : 0<(gammaFast (y-1)).d := by
        rw [gammaFast_eq]
        have hu : 2*(y-1)-1 ≤ firstParent FiveEvent.trialReject (y-1) := nextLower_ge _ _ _ _
        change 0 < (y-1) * (firstParent FiveEvent.trialReject (y-1)-1)
        exact Nat.mul_pos (by omega) (by omega)
      have leG := (gamma_le_B FiveEvent.trialReject hp7).trans ((parentThin hc2 (by omega : 2*(y-1)+1≤p)).trans (A_le_gamma FiveEvent.trialReject hc2))
      refine leG.trans ?_
      rw [← gammaF_val hc2,← gammaFast_eq]
      exact max_right hv hd7

theorem five_den {x H b d : ℕ} {v : Frac} (hv : 0<v.d) : 0<(withFive x H b d v).d := by
  induction b generalizing d v with
  | zero => exact hv
  | succ b ih => simp only [withFive]; split <;> first | exact hv | exact ih (base_den hv)

theorem five_mono {x H b d : ℕ} {v : Frac} (hv : 0<v.d) : v.val≤(withFive x H b d v).val := by
  induction b generalizing d v with
  | zero => rfl
  | succ b ih => simp only [withFive]; split <;> first | rfl | exact (base_mono hv).trans (ih (base_den hv))

theorem withFive_hit {x H d j e p b : ℕ} {v : Frac} (hv : 0<v.d) (hd : 0<d) (hj : j<b)
    (hx : 3≤x) (hxp : x<p) (hpH : p≤H) (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1)
    (hf : p+1=(2*d*5^j)*2^e) : gamma FiveEvent.trialReject p ≤ (withFive x H b d v).val := by
  induction b generalizing d j v with
  | zero => omega
  | succ b ih =>
    have hdiv : 2*d≤p+1 := by
      calc 2*d = 2*d*1*1 := by simp
           _ ≤ 2*d*5^j*2^e := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide))
           _ = _ := hf.symm
    rw [withFive,if_neg (show ¬H+1<2*d by omega)]
    cases j with
    | zero =>
      simp only [pow_zero,mul_one] at hf
      exact (priceBase_hit hv hd hx hxp hpH hH hpr hm hf).trans (five_mono (base_den hv))
    | succ j =>
      apply ih (base_den hv) (by omega : 0<5*d) (by omega : j<b)
      rw [hf,pow_succ]; ring

end FivePairProbe

/- Prices for the empty, singleton and pair sets of direct old children. -/
namespace FivePairProbe
open FiveLarge FixedSupplierPrices FivePricePack
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti)

def capFloor (x H r : ℕ) : List ℕ → ℕ
  | a::c::_ => min (H+1) (max (x+1) (2*r*a*c-1))
  | _ => H+1

theorem floor_bounds (r : ℕ) (rs : List ℕ) {x H : ℕ} (hH : x≤H) :
    x+1≤capFloor x H r rs ∧ capFloor x H r rs≤H+1 := by
  cases rs with
  | nil => simp [capFloor,hH]
  | cons a rs => cases rs <;> simp [capFloor,hH]

theorem slot_eq (x H b r : ℕ) (rs : List ℕ) : slotPrice x H b r rs = withPairs x H b r rs
    (withFive x H (b+1) r (bWeight (capFloor x H r rs))) := rfl

theorem pairs_den {x H b r : ℕ} {rs : List ℕ} {v : Frac} (hv : 0<v.d) : 0<(withPairs x H b r rs v).d := by
  induction rs generalizing v with
  | nil => exact hv
  | cons c cs ih => simp only [withPairs]; split <;> first | exact hv | exact ih (five_den hv)

theorem pairs_mono {x H b r : ℕ} {rs : List ℕ} {v : Frac} (hv : 0<v.d) : v.val≤(withPairs x H b r rs v).val := by
  induction rs generalizing v with
  | nil => rfl
  | cons c cs ih => simp only [withPairs]; split <;> first | rfl | exact (five_mono hv).trans (ih (five_den hv))

theorem slot_start {x H b r : ℕ} {rs : List ℕ} (hx : 3≤x) (hH : x≤H) :
    B (capFloor x H r rs) ≤ (slotPrice x H b r rs).val := by
  have hg := (floor_bounds r rs hH).1
  have hd : 0<(bWeight (capFloor x H r rs)).d := by change 0<capFloor x H r rs-1; omega
  rw [slot_eq,← bval (by omega : 2≤capFloor x H r rs)]
  exact (five_mono hd).trans (pairs_mono (five_den hd))

theorem slot_tail {x H b r : ℕ} {rs : List ℕ} (hx : 3≤x) (hH : x≤H) :
    B (H+1) ≤ (slotPrice x H b r rs).val := by
  have hb := floor_bounds r rs hH
  exact (B_anti (by omega : 2≤capFloor x H r rs) hb.2).trans (slot_start hx hH)

theorem five_tail {x H b : ℕ} (hx : 3≤x) (hH : x≤H) :
    B (H+1) ≤ (withFive x H b 5 (bWeight (H+1))).val := by
  rw [← bval (by omega : 2≤H+1)]
  exact five_mono (by change 0<H+1-1; omega)

theorem five_hit {x H j e p b : ℕ} (hj : j<b) (hx : 3≤x) (hxp : x<p) (hpH : p≤H)
    (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1) (hf : p+1=(2*5*5^j)*2^e) :
    gamma FiveEvent.trialReject p ≤ (withFive x H b 5 (bWeight (H+1))).val :=
  withFive_hit (by change 0<H+1-1; omega) (by decide) hj hx hxp hpH hH hpr hm hf

theorem pair_base {x H r j e p b : ℕ} {rs : List ℕ} (hr : 0<r) (hj : j≤b) (hx : 3≤x)
    (hxp : x<p) (hpH : p≤H) (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1)
    (hf : p+1=(2*r*5^j)*2^e) : gamma FiveEvent.trialReject p ≤ (slotPrice x H b r rs).val := by
  have hz := (floor_bounds r rs (show x≤H by omega)).1
  have hv : 0<(bWeight (capFloor x H r rs)).d := by change 0<capFloor x H r rs-1; omega
  rw [slot_eq]
  exact (withFive_hit hv hr (by omega : j<b+1) hx hxp hpH hH hpr hm hf).trans (pairs_mono (five_den hv))

theorem pairs_hit {x H r d j e p b : ℕ} {rs : List ℕ} {v : Frac} (hv : 0<v.d) (hr : 0<r)
    (hd : 0<d) (hds : d∈rs) (hs : rs.Pairwise (·<·)) (hj : j≤b) (hx : 3≤x)
    (hxp : x<p) (hpH : p≤H) (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1)
    (hf : p+1=(2*(r*d)*5^j)*2^e) : gamma FiveEvent.trialReject p ≤ (withPairs x H b r rs v).val := by
  have hdH : 2*(r*d)≤H+1 := by
    have hc : 2*(r*d)≤p+1 := by
      calc 2*(r*d) = 2*(r*d)*1*1 := by simp
           _ ≤ 2*(r*d)*5^j*2^e := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide))) (Nat.one_le_pow _ _ (by decide))
           _ = _ := hf.symm
    omega
  induction rs generalizing v with
  | nil => simp at hds
  | cons a rs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hds with hd0|hdin
    · subst a
      rw [withPairs,if_neg (by rw [Nat.mul_assoc]; omega)]
      exact (withFive_hit hv (Nat.mul_pos hr hd) (by omega : j<b+1) hx hxp hpH hH hpr hm hf).trans (pairs_mono (five_den hv))
    · have hmul := Nat.mul_le_mul_left (2*r) (hhead d hdin).le
      rw [← Nat.mul_assoc] at hdH
      rw [withPairs,if_neg (by omega)]
      exact ih (five_den hv) hdin htail

theorem pair_with {x H r d j e p b : ℕ} {rs : List ℕ} (hr : 0<r) (hd : 0<d)
    (hds : d∈rs) (hs : rs.Pairwise (·<·)) (hj : j≤b) (hx : 3≤x) (hxp : x<p) (hpH : p≤H)
    (hH : H≤10*x) (hpr : p.Prime) (hm : p%3=1) (hf : p+1=(2*(r*d)*5^j)*2^e) :
    gamma FiveEvent.trialReject p ≤ (slotPrice x H b r rs).val := by
  have hz := (floor_bounds r rs (show x≤H by omega)).1
  rw [slot_eq]
  exact pairs_hit (five_den (by change 0<capFloor x H r rs-1; omega)) hr hd hds hs hj hx hxp hpH hH hpr hm hf

theorem pair_many {x H b r a c p : ℕ} {rs : List ℕ} (hx : 3≤x) (hxp : x<p) (hpH : p≤H)
    (hf : 2*r*a*c≤p+1) : gamma FiveEvent.trialReject p ≤ (slotPrice x H b r (a::c::rs)).val := by
  have hb := floor_bounds r (a::c::rs) (show x≤H by omega)
  have hf' : capFloor x H r (a::c::rs)≤p := by simp only [capFloor]; omega
  exact (gamma_le_B _ (by omega : 2≤p)).trans ((B_anti (by omega) hf').trans (slot_start hx (by omega)))

theorem foldSlots_val (x H b : ℕ) (rs : List ℕ) (hn : rs.Nodup) :
    (foldSlots x H b rs).val = ∏ c ∈ rs.toFinset, (perPrice x H b rs c).val := by
  induction rs with
  | nil => simp [foldSlots,Frac.val]
  | cons r rs ih =>
    obtain ⟨hr,hnr⟩ := List.nodup_cons.mp hn
    rw [foldSlots,fmul,ih hnr,List.toFinset_cons,Finset.prod_insert (by simpa using hr)]
    simp only [perPrice,if_pos rfl]
    congr 1
    apply Finset.prod_congr rfl
    intro c hc
    have hne : c≠r := by intro he; subst c; exact hr (List.mem_toFinset.mp hc)
    simp [hne]

end FivePairProbe

/- Replaying a bit-selected pair or full price rule. -/
namespace FivePairProbe
open FiveLarge FivePreorder FivePriceKernel FivePricePack
private theorem mem_put {p : Nat} (n : Nat) (l : List Nat) : p ∈ put n l ↔ p = n ∨ p ∈ l := by
  induction l with
  | nil => simp [put]
  | cons a l ih =>
    by_cases h : n ≤ a
    · simp [put,h]
    · simp only [put,h,if_false,List.mem_cons,ih]
      tauto

private theorem mem_sorted {p : Nat} (l : List Nat) : p ∈ sorted l ↔ p ∈ l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sorted,mem_put,ih]

private theorem coverage (reject : Nat → Bool) (cfg : Cfg) (s : St) (lo hi : Nat) :
    FiveEvent.cover (cand cfg s lo hi) (skip cfg s) reject
      ((edges reject cfg s lo hi).map Edge.p) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases a : skip cfg s p = true
  · simp [a]
  by_cases b : reject p = true
  · simp [b]
  have he : edgeOf s p ∈ edges reject cfg s lo hi := by
    apply List.mem_map.mpr
    exact ⟨p,(mem_sorted _).mpr (List.mem_filter.mpr ⟨hp,by simp [a,b]⟩),rfl⟩
  have hm : p ∈ (edges reject cfg s lo hi).map Edge.p := List.mem_map.mpr ⟨_,he,rfl⟩
  simp only [Bool.or_eq_true,List.contains_iff_mem]
  exact Or.inl (Or.inl hm)

theorem sound (pair_sound : ∀ cfg s hi, massPair cfg s hi = true → ∀ T : Finset Nat, Valid cfg s T → (∀ p ∈ T, hi<p) → False)
    (cfg : Cfg) (fuel data modes : Nat) (refs goals : List St)
    (h : check cfg fuel data modes refs goals = true) (hr : Closed (Viable cfg) refs) :
    Closed (Viable cfg) goals := by
  induction fuel generalizing data modes refs goals with
  | zero =>
    obtain ⟨_,hg⟩ := of_decide_eq_true h
    rw [hg]
    exact closed_nil _
  | succ k ih =>
    cases goals with
    | nil => exact closed_nil _
    | cons s ss =>
      obtain ⟨hint,tail,hdec⟩ : ∃ a b, decode data = (a,b) := ⟨_,_,rfl⟩
      by_cases href : hint=10000
      · cases refs with
        | nil => simp [check,hdec,href] at h
        | cons r rs =>
          by_cases eqrs : r=s
          · have hh := ih tail (modes/2) rs ss (by simpa [check,hdec,href,eqrs] using h)
              (fun q hq => hr q (List.mem_cons_of_mem _ hq))
            exact closed_cons (eqrs ▸ hr r (by simp)) hh
          · simp [check,hdec,href,eqrs] at h
      · let lo := low cfg s
        let hi := high lo hint
        let es := edges reject cfg s lo hi
        have hb : (boundsOK cfg s lo hi && (if modes%2=1 then massPair cfg s hi else FivePricePack.mass cfg s hi) && es.all (shape s) &&
            check cfg k tail (modes/2) refs (es.map (next s) ++ ss)) = true := by
          simpa [check,hdec,href,lo,hi,es] using h
        obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp hb
        obtain ⟨rangeMass,shapes⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨bounds,hmass⟩ := Bool.and_eq_true_iff.mp rangeMass
        have hs := ih tail (modes/2) refs _ rest hr
        apply closed_cons
        · apply branch_window reject rejectSound cfg s lo hi es
          · unfold checkWindow
            change (boundsOK cfg s lo hi && _ && _) = true
            simp [bounds,show FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
              reject (es.map Edge.p) = true from coverage reject cfg s lo hi,shapes]
          · split at hmass
            next => exact pair_sound cfg s hi hmass
            next => exact FivePricePack.massSound cfg s hi hmass
          · intro e he
            exact hs _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,he,rfl⟩)))
        · exact fun q hq => hs q (List.mem_append.mpr (Or.inr hq))
theorem close (pair_sound : ∀ cfg s hi, massPair cfg s hi = true → ∀ T : Finset Nat, Valid cfg s T → (∀ p ∈ T, hi<p) → False)
    (cfg : Cfg) (root : St) (fuel data modes : Nat) (refs : List St)
    (h : check cfg fuel data modes refs [root] = true) (hr : Closed (Viable cfg) refs) :
    ¬ Viable cfg root := sound pair_sound cfg fuel data modes refs [root] h hr root (by simp)
end FivePairProbe
/- A direct root spends the price of its first old child, with separate
bounds for zero, one, two, or at least three old prime divisors. -/
namespace FixedSupplierPrices
open FiveLarge

def headPrice (slot : ℕ → List ℕ → Frac) (tail : Frac) : List ℕ → ℕ → Frac
  | [], _ => tail
  | r::rs, k => if k=r then slot r rs else headPrice slot tail rs k

private theorem head_le {r c : ℕ} {rs : List ℕ} (hs : (r::rs).Pairwise (·<·)) (hm : c ∈ r::rs) : r≤c := by
  rcases List.mem_cons.mp hm with h|h
  · omega
  · exact (List.pairwise_cons.mp hs).1 c h |>.le

private theorem first_two {l : List ℕ} {f : ℕ → Bool} {d e : ℕ} {ds : List ℕ}
    (hs : l.Pairwise (·<·)) (he : l.filter f=d::e::ds) :
    ∃ a c as, l=a::c::as ∧ a≤d ∧ c≤e := by
  have hde : d<e := (List.pairwise_cons.mp (he ▸ hs.filter f)).1 e (by simp)
  have hin (n : ℕ) (hn : n∈d::e::ds) : n∈l :=
    (List.mem_filter.mp (he ▸ hn : n∈l.filter f)).1
  cases l with
  | nil => simp at he
  | cons a r =>
    cases r with
    | nil =>
      have hd := hin d (by simp)
      have he := hin e (by simp)
      simp at hd he
      omega
    | cons c rest =>
      have hd := head_le hs (hin d (by simp))
      have hne : e≠a := by omega
      have hm : e∈c::rest := (List.mem_cons.mp (hin e (by simp))).resolve_left hne
      exact ⟨a,c,rest,rfl,hd,head_le (List.pairwise_cons.mp hs).2 hm⟩

theorem headRoute {p k j : ℕ} (hk : 1≤k)
    (slot : ℕ → List ℕ → Frac) (tail : Frac) (g : ℚ)
    (one : ∀ r rs, 0<r → p+1=(2*r*5^j)*2^(k-1) → g ≤ (slot r rs).val)
    (two : ∀ r rs d, 0<r → 0<d → d∈rs → rs.Pairwise (·<·) →
      p+1=(2*(r*d)*5^j)*2^(k-1) → g ≤ (slot r rs).val)
    (many : ∀ r a c rs, 2*r*a*c≤p+1 → g ≤ (slot r (a::c::rs)).val)
    (l : List ℕ) (hs : l.Pairwise (·<·)) (hpos : ∀r∈l, 0<r)
    (hn : l.filter (fun c => decide (c ∣ p+1)) ≠ [])
    (he : p+1 = 2^k*5^j*(l.filter (fun c => decide (c ∣ p+1))).prod) :
    ∃ r∈l,r ∣ p+1 ∧ g ≤ (headPrice slot tail l r).val := by
  induction l with
  | nil => simp at hn
  | cons r rs hi =>
    have hsr := (List.pairwise_cons.mp hs).2
    have hpos' : ∀ n∈rs,0<n := fun n h => hpos n (List.mem_cons_of_mem _ h)
    by_cases hr : r ∣ p+1
    · refine ⟨r,by simp,hr,?_⟩
      simp only [headPrice]
      simp only [List.filter_cons,decide_eq_true_eq,hr,if_true,List.prod_cons] at he
      have hp2 : 2^k = 2^(k-1)*2 := by
        have hk' : k=k-1+1 := by omega
        conv_lhs => rw [hk',pow_succ]
      have hrpos := hpos r (by simp)
      cases hf : rs.filter (fun c => decide (c ∣ p+1)) with
      | nil =>
        apply one r rs hrpos
        rw [hf,List.prod_nil,hp2,mul_one] at he
        exact he.trans (by ac_rfl)
      | cons d xs =>
        have hd : d∈rs := (List.mem_filter.mp (hf ▸ List.mem_cons_self : d∈rs.filter _)).1
        cases xs with
        | nil =>
          apply two r rs d hrpos (hpos' d hd) hd hsr
          rw [hf,List.prod_cons,List.prod_nil,hp2,mul_one] at he
          exact he.trans (by ac_rfl)
        | cons e ds =>
          obtain ⟨a,c,as,hrseq,had,hce⟩ := first_two hsr hf
          subst rs
          apply many
          have hds : ∀ n∈ds,0<n := by
            intro n hn
            have hm : n∈(a::c::as).filter (fun z => decide (z ∣ p+1)) := by rw [hf]; simp [hn]
            exact hpos' n (List.mem_filter.mp hm).1
          have hprod : 1 ≤ ds.prod := List.prod_pos hds
          have h2 : 2≤2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
          have h5 : 1≤5^j := Nat.one_le_pow _ _ (by decide)
          rw [hf,List.prod_cons,List.prod_cons] at he
          calc
            2*r*a*c ≤ 2*r*d*e := Nat.mul_le_mul (Nat.mul_le_mul_left _ had) hce
            _ = 2*1*(r*(d*(e*1))) := by ring
            _ ≤ 2^k*5^j*(r*(d*(e*ds.prod))) := Nat.mul_le_mul (Nat.mul_le_mul h2 h5)
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod)))
            _ = _ := he.symm
    · simp only [List.filter_cons,decide_eq_true_eq,hr,if_false] at hn he
      obtain ⟨c,hc,hdiv,hval⟩ := hi hsr hpos' hn he
      have hne : c≠r := fun eq => hr (eq ▸ hdiv)
      exact ⟨c,List.mem_cons_of_mem _ hc,hdiv,by simpa only [headPrice,if_neg hne] using hval⟩

end FixedSupplierPrices

/- Adapt numerical one-child and two-child price lemmas to the full valid-state
abundance bound, including coverage of roots above the finite horizon. -/
namespace FixedSupplierPrices
open FiveLarge

private theorem doubles_high {fuel z H v : ℕ} (hm : v∈FiveEvent.doubles H fuel z) : v≤H := by
  induction fuel generalizing z with
  | zero => simp [FiveEvent.doubles] at hm
  | succ n hi =>
    rw [FiveEvent.doubles] at hm
    split at hm
    next h =>
      rcases List.mem_cons.mp hm with rfl|hr
      · exact h
      · exact hi hr
    next => simp at hm

private theorem candidate_high {cfg : Cfg} {s : St} {x H p : ℕ}
    (hm : p∈ FiveEvent.boundedCandidates cfg.K s.b x H s.slots) : p≤H := by
  obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hm
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hd
  obtain ⟨v,hv,hvp⟩ := List.mem_filterMap.mp hj
  have hhi := doubles_high hv
  split at hvp
  next he => simp at hvp; omega
  next => simp at hvp

theorem pair_route_cap {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x≤H) (hK : H+1 ≤ 2^cfg.K) (hTx : ∀ p∈T,x<p)
    (hs : s.slots.Pairwise (·<·)) (slot : ℕ → List ℕ → Frac) (tail five : Frac)
    (hf : B (H+1) ≤ five.val)
    (hb : ∀ c ∈ s.slots, B (H+1) ≤ (headPrice slot tail s.slots c).val)
    (zero : ∀ p k j, x<p → p≤H → p.Prime → p%3=1 → j < s.b →
      p+1=(2*5*5^j)*2^k → gamma FiveEvent.trialReject p ≤ five.val)
    (one : ∀ p k j r rs, x<p → p≤H → p.Prime → p%3=1 → j ≤ s.b → 0<r →
      p+1=(2*r*5^j)*2^k → gamma FiveEvent.trialReject p ≤ (slot r rs).val)
    (two : ∀ p k j r rs d, x<p → p≤H → p.Prime → p%3=1 → j ≤ s.b →
      0<r → 0<d → d∈rs → rs.Pairwise (·<·) → p+1=(2*(r*d)*5^j)*2^k →
      gamma FiveEvent.trialReject p ≤ (slot r rs).val)
    (many : ∀ p r a c rs, x<p → p≤H → p.Prime → p%3=1 → 2*r*a*c≤p+1 →
      gamma FiveEvent.trialReject p ≤ (slot r (a::c::rs)).val) :
    s.w.val * (∏ p∈T,A p) ≤ (priceCap s x (headPrice slot tail s.slots) five).val := by
  let price := headPrice slot tail s.slots
  have hH2 : 2≤H+1 := by have := h.last_ge; omega
  have h1 c (hc : c∈s.slots.toFinset) : 1≤(price c).val := (Bone hH2).trans (hb c (List.mem_toFinset.mp hc))
  have hf1 := (Bone hH2).trans hf
  apply cap_from_point_cost h hx hH hK hTx price five hf (fun c hc => hb c (List.mem_toFinset.mp hc))
  intro p hp hroot hnm hm
  have hphi := candidate_high hm
  have hpr := (h.future_prime _ hp).1
  have h7 := (h.future_prime _ hp).2.1
  have hxp := hTx p hp
  have hm3 := future_mod_three h hp
  have hdvd := root_dvd h hp hroot (by omega : p+1≤2^cfg.K)
  have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
  obtain ⟨k,j,hk,_,hj,he⟩ := FiveEvent.divisor_form (by omega : p+1≠0)
    (Nat.dvd_of_mod_eq_zero (by omega) : 2∣p+1) h.slots_nodup
    (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩) hdvd
  have hprod := Finset.one_le_prod (s:=oldKids s p) (fun c hc => h1 c (Finset.mem_filter.mp hc).1)
  have hpow := one_le_pow₀ hf1 (n := (p+1).factorization 5)
  by_cases hz : s.slots.filter (fun c => decide (c∣p+1))=[]
  · rw [hz,List.prod_nil,mul_one] at he
    have hjp : 0<j := by
      by_contra! hne
      have hj0 : j=0 := by omega
      exact hnm ⟨k,by simpa [hj0] using he⟩
    have hk2 : 2^k = 2^(k-1)*2 := by conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
    have hj5 : 5^j = 5^(j-1)*5 := by conv_lhs => rw [show j=j-1+1 by omega,pow_succ]
    have he' : p+1=(2*5*5^(j-1))*2^(k-1) := by rw [he,hk2,hj5]; ac_rfl
    have hd5 : 5∣p+1 := by rw [he']; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 5∣2*5) _) _
    have hjval := Nat.prime_five.factorization_pos_of_dvd (by omega : p+1≠0) hd5
    exact ((zero p _ _ hxp hphi hpr hm3 (by omega) he').trans (le_self_pow₀ hf1 hjval.ne')).trans
      (le_mul_of_one_le_right (le_trans zero_le_one hpow) hprod)
  · obtain ⟨r,hr,hrd,hval⟩ := headRoute hk slot tail _
      (fun r rs hr he => one p _ _ r rs hxp hphi hpr hm3 hj hr he)
      (fun r rs d hr hd hm hs he => two p _ _ r rs d hxp hphi hpr hm3 hj hr hd hm hs he)
      (fun r a c rs he => many p r a c rs hxp hphi hpr hm3 he)
      s.slots hs (fun r hr => (h.slots_prime r hr).1.pos) hz he
    have hmem : r∈oldKids s p := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,hrd⟩
    have hprod' : (price r).val ≤ ∏ c∈oldKids s p,(price c).val := by
      calc
        _ = ∏ c∈({r} : Finset ℕ),(price c).val := by simp
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hmem)
          (fun c hc => by rw [Finset.mem_singleton.mp hc]; exact le_trans zero_le_one (h1 r (List.mem_toFinset.mpr hr)))
          (fun c hc _ => h1 c (Finset.mem_filter.mp hc).1)
    exact (hval.trans hprod').trans (le_mul_of_one_le_left (le_trans zero_le_one hprod) hpow)

end FixedSupplierPrices

namespace FixedSupplierPrices
open FiveLarge

theorem impossible_of_marked_cap {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    (v : Frac) (hbound : s.w.val * (∏ p∈T,A p) ≤ v.val) (hc : ltL cfg v = true) : False := by
  have hz : v.n*cfg.lower.d < cfg.lower.n*v.d := of_decide_eq_true hc
  have hv : 0<v.d := by
    by_contra! hneg
    have he : v.d=0 := by omega
    rw [he,Nat.mul_zero] at hz
    omega
  have hlo := h.weight_lo.trans hbound
  apply (not_lt_of_ge hlo)
  apply (div_lt_div_iff₀ (by exact_mod_cast hv : (0:ℚ)<v.d)
    (by exact_mod_cast cfg.lowerDen : (0:ℚ)<cfg.lower.d)).mpr
  exact_mod_cast hz

end FixedSupplierPrices

/- The concrete pair cap bounds the weight of a valid remaining support. -/
namespace FivePairProbe
open FiveLarge FivePricePack FixedSupplierPrices

theorem headPrice_per (x H b : ℕ) (l : List ℕ) (r : ℕ) :
    headPrice (slotPrice x H b) (bWeight (H+1)) l r = perPrice x H b l r := by
  induction l with
  | nil => rfl
  | cons z zs ih => simp only [headPrice,perPrice,ih]

theorem concrete_pair_reject {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x≤H) (hK : H+1 ≤ 2^cfg.K) (hTx : ∀ p∈T,x<p)
    (hs : s.slots.Pairwise (·<·))
    (hf : B (H+1) ≤ (withFive x H s.b 5 (bWeight (H+1))).val)
    (hb : ∀ c∈s.slots, B (H+1) ≤ (perPrice x H s.b s.slots c).val)
    (hfold : (foldSlots x H s.b s.slots).val = ∏ c∈s.slots.toFinset,(perPrice x H s.b s.slots c).val)
    (zero : ∀ p k j, x<p → p≤H → p.Prime → p%3=1 → j < s.b →
      p+1=(2*5*5^j)*2^k → gamma FiveEvent.trialReject p ≤ (withFive x H s.b 5 (bWeight (H+1))).val)
    (one : ∀ p k j r rs, x<p → p≤H → p.Prime → p%3=1 → j ≤ s.b → 0<r →
      p+1=(2*r*5^j)*2^k → gamma FiveEvent.trialReject p ≤ (slotPrice x H s.b r rs).val)
    (two : ∀ p k j r rs d, x<p → p≤H → p.Prime → p%3=1 → j ≤ s.b →
      0<r → 0<d → d∈rs → rs.Pairwise (·<·) → p+1=(2*(r*d)*5^j)*2^k →
      gamma FiveEvent.trialReject p ≤ (slotPrice x H s.b r rs).val)
    (many : ∀ p r a c rs, x<p → p≤H → p.Prime → p%3=1 → 2*r*a*c≤p+1 →
      gamma FiveEvent.trialReject p ≤ (slotPrice x H s.b r (a::c::rs)).val)
    (hcap : ltL cfg (pairCap s x H) = true) : False := by
  apply impossible_of_marked_cap h _ _ hcap
  have aux := pair_route_cap h hx hH hK hTx hs (slotPrice x H s.b) (bWeight (H+1)) _ hf
    (fun c hc => (headPrice_per x H s.b s.slots c).symm ▸ hb c hc) zero one two many
  rw [priceCap,fmul,fmul,fmul,fpow,prodF_val] at aux
  simpa only [pairCap,fmul,fpow,hfold,merFast_eq,headPrice_per] using aux

end FivePairProbe

/- Sorting the open old prime factors preserves validity. -/
namespace FivePairProbe
open FiveLarge

theorem ordered_valid {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T) :
    Valid cfg {s with slots := s.slots.mergeSort} T := by
  have hperm : s.slots.mergeSort.Perm s.slots := List.mergeSort_perm _ _
  have hset : s.slots.mergeSort.toFinset=s.slots.toFinset := by ext; simpa using hperm.mem_iff
  refine { h with slots_nodup := hperm.nodup_iff.mpr h.slots_nodup,
                  slots_prime := fun r hr => h.slots_prime r (hperm.mem_iff.mp hr),
                  children := ?_ }
  intro p hp c hc h2 h5 hd
  simpa only [hset] using h.children p hp c hc h2 h5 hd

theorem ordered_strict {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T) :
    s.slots.mergeSort.Pairwise (·<·) := by
  have hn : s.slots.mergeSort.Pairwise (·≠·) := (ordered_valid h).slots_nodup
  have hs : s.slots.mergeSort.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) s.slots
  exact (hs.and hn).imp (fun ⟨hle,hne⟩ => lt_of_le_of_ne hle hne)

end FivePairProbe

/- Contradiction at an ascendingly sorted price state, and at the original
state after its old prime factors are put in ascending order. -/
namespace FivePairProbe
open FiveLarge FivePricePack FixedSupplierPrices

theorem per_start {x H b : ℕ} (hx : 3≤x) (hH : x≤H) (l : List ℕ) (r : ℕ) (hmem : r∈l) :
    B (H+1) ≤ (perPrice x H b l r).val := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    simp only [perPrice]
    split
    next he => exact slot_tail hx hH
    next he => exact ih ((List.mem_cons.mp hmem).resolve_left he)

theorem pair_reject {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x≤H) (h10 : H≤10*x)
    (hK : H+1≤2^cfg.K) (hTx : ∀ p∈T,x<p) (hs : s.slots.Pairwise (·<·))
    (hcap : ltL cfg (pairCap s x H) = true) : False := by
  have hx3 := h.last_ge.trans hx
  exact concrete_pair_reject h hx hH hK hTx hs (five_tail hx3 hH) (per_start hx3 hH s.slots)
    (foldSlots_val _ _ _ s.slots h.slots_nodup)
    (fun _ _ _ hxp hpH hp hm hj he => five_hit hj hx3 hxp hpH h10 hp hm he)
    (fun _ _ _ _ _ hxp hpH hp hm hj hr he => pair_base hr hj hx3 hxp hpH h10 hp hm he)
    (fun _ _ _ _ _ _ hxp hpH hp hm hj hr hd hmem hsorted he =>
      pair_with hr hd hmem hsorted hj hx3 hxp hpH h10 hp hm he)
    (fun _ _ _ _ _ hxp hpH _ _ hmul => pair_many hx3 hxp hpH hmul) hcap

theorem pair_reject_sorted {cfg : Cfg} {s : St} {T : Finset ℕ} (h : Valid cfg s T)
    {x H : ℕ} (hx : s.last ≤ x) (hH : x≤H) (h10 : H≤10*x)
    (hK : H+1≤2^cfg.K) (hTx : ∀ p∈T,x<p)
    (hcap : ltL cfg (pairCap {s with slots := s.slots.mergeSort} x H) = true) : False :=
  pair_reject (ordered_valid h) hx hH h10 hK hTx (ordered_strict h) hcap

theorem massPairSound (cfg : Cfg) (s : St) (x : ℕ) (hc : massPair cfg s x = true)
    (T : Finset ℕ) (v : Valid cfg s T) (future : ∀ p ∈ T, x<p) : False := by
  simp only [massPair,Bool.and_eq_true,decide_eq_true_eq] at hc
  apply pair_reject_sorted v hc.1.1 hc.1.2.1 (Nat.min_le_left _ _) hc.1.2.2 future
  simpa only [sortSt,List.mergeSort_eq_insertionSort] using hc.2

end FivePairProbe

namespace FiveLarge.Packed
open FivePricePack FivePreorder
private abbrev c11 := fiveCfg [3,11,79,157,313]
private abbrev c23 := fiveCfg [3,23,79,157,313]
private abbrev c29 := fiveCfg [3,29,79,157,313]
private abbrev c41 := fiveCfg [3,7,41,79,157,313]
private abbrev c47 := fiveCfg [3,47,79,157,313]
private abbrev c59 := fiveCfg [3,59,79,157,313]
private abbrev c83 := fiveCfg [3,7,79,83,157,313]
private abbrev c113 := fiveCfg [3,19,79,113,157,313]
private abbrev c149 := fiveCfg [3,79,149,157,313]
private abbrev c167 := fiveCfg [3,7,79,157,167,313]
private abbrev c191 := fiveCfg [3,79,157,191,313]
private abbrev c227 := fiveCfg [3,19,79,157,227,313]
private abbrev c239 := fiveCfg [3,79,157,239,313]
private abbrev c311 := fiveCfg [3,7,13,79,157,311,313]
private abbrev c383 := fiveCfg [3,79,157,313,383]
private abbrev c389 := fiveCfg [3,7,13,79,157,313,389]
private abbrev c419 := fiveCfg [3,7,79,157,313,419]
private abbrev c443 := fiveCfg [3,19,37,79,157,313,443]
private abbrev c479 := fiveCfg [3,79,157,313,479]
private abbrev c569 := fiveCfg [3,19,79,157,313,569]
private abbrev c599 := fiveCfg [3,79,157,313,599]
private abbrev c617 := fiveCfg [3,7,13,79,103,157,313,617]
private abbrev c743 := fiveCfg [3,31,79,157,313,743]
private def r232 : St := ⟨3,[29],1,⟨476275200,337746093⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z232 : ¬Viable c29 r232 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r232 79 0x1e9eaa62e3eaf5fee9676df03804c79b5346ff5efffbf49a8f3996c99b4dfaac8d7fdded3e9e001d008675cc0e63 0x7fffffffffffdb9deeff [] (by decide +kernel) (closed_nil _)
private def r233 : St := ⟨3,[41],2,⟨5334282240,3342521679⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z233 : ¬Viable c41 r233 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r233 2 0xf8b2 0x3 [] (by decide +kernel) (closed_nil _)
private def r234 : St := ⟨8191,[73,103,487,751,5119,8191],0,⟨15244523696850396344573497442304000,7635359299669768587586460425662759⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z234 : ¬Viable c47 r234 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r234 391 0x4cc1ffd5ca50e68e9add59d8d7ab3742258398d21422c4cc10ff7bba66a539da07ce6c07b90d582deb56c94b67635a0f3b732d26edbe9076d1af0e5c5c96c934bf3db4941c0baafc817101b94d1ecc806652957b232ff558796d3c669ab7a216766f7750e6dfaf724de26e9fe65487f2bcb1ce86ddf090685a448e9f4f964d6c3a62175cb647fedafcd137841175069cc3bda505078c662d99bddd7859fb2e4429a378ec18a70bf85b3ae9e691b57be748571420566fd4de0d12ab166d368d3e0f020024c5d724f85b9efa708bf3f3b7beb5ed979f6029eeb7be4408e32149bab3ccd4d89824edbb11a20 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbf7fff7fdffffff [] (by decide +kernel) (closed_nil _)
private def r235 : St := ⟨5119,[73,103,487,751,5119],0,⟨1860903771588183147530944512000,932164485370500376948658335449⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z235 : ¬Viable c47 r235 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r235 62 0x1cf5943ec43eb5fac69df20eb0085533551522a832c548ff6f24d1cae95b6f846858f1c0 0x3bfffffffffdfdef [r234] (by decide +kernel) (closed_cons z234 (closed_nil _))
private def r236 : St := ⟨15583,[73,103,6007,8191,15583],1,⟨278774318165748670393763861702796902400,139621741830101836575397811206936581441⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z236 : ¬Viable c47 r236 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r236 365 0x7f2751fff357cf70159d7fda2e949995cafd73434af27a23078c1400034f32f2367fd13649d30e3ac7c656130e7d175421119799e0637160b0c8a05fb65660cd64b0fc8279f9dcaf3bdc9166f6b0d717fba7f752744e1ed3d8f61dd136614c7c3df1106c04f6f3d3a1e023e83362c898fdfa904c2b1e3652d9f904a33cf37b949b3cfb120599fdf28c36c47ff1bdcb7bde8736acb7fb7b53fe2ed053daefee43724862b7672df2b2c9a6459d0967dbe3149fc876e2e9f3a3b989aee8cc42d6e8b28d8b42469703ddbb7ffe470b25e1400ef509d64332201 0x1fffffffffffffffffffffffffffffffffffffcfffffffffffffffffffffffffbffbfffffdffffff1f7ff7ffff9f [] (by decide +kernel) (closed_nil _)
private def r237 : St := ⟨8191,[73,103,487,6007,8191],1,⟨17888495775522886960585463404953600,8959875622800605568593840159592927⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z237 : ¬Viable c47 r237 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r237 197 0x7fb0e874feb9b78a9015e429def1caf0a4bf4a7389cf83bb6efde3cf52b1bade1e9bfffd6b72de65a2e67a84ef052667fca05ffbdaa0c78d076aaaab6aab910b197ebffeaa0e55f70299ff0fba961f1577c97892184febdffa93f34b5dfe56b60530dabaee4d59b592a4a32f022656 0x1effffffffffffffffffffffffffffffffffffffffffffffff [r236] (by decide +kernel) (closed_cons z236 (closed_nil _))
private def r238 : St := ⟨6007,[73,103,487,6007],1,⟨2183654269473008662180842700800,1093868346087242774825276542497⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z238 : ¬Viable c47 r238 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r238 47 0x3d1859822108ddb49ebbb1f1eb4ac04a028d750f3f5d8519472ca1b 0x7ffffffffffd [r237] (by decide +kernel) (closed_cons z237 (closed_nil _))
private def r239 : St := ⟨751,[73,103,487,751],1,⟨363457767888317021002137600,182098942248583781392588071⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z239 : ¬Viable c47 r239 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r239 170 0xfe897e7abdfbe329f059fbb12ff9c0ff014abde3ffff541d1993c4e1719adc41f20516e679779acb66fc94a913a42686739fda8d0fa6b6cbf18a4b26d6c4c3c258cff4aa36b55b65b5e8bc25260c65066bfbcb116cd9beed76bfe5197d18319aa851 0x3ffffffffffffffffffffbffffffffffffffffffffd [r235,r238] (by decide +kernel) (closed_cons z235 (closed_cons z238 (closed_nil _)))
private def r240 : St := ⟨487,[47,73,103,487],1,⟨483321499851485400268800,242475289279072944597321⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z240 : ¬Viable c47 r240 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r240 129 0x1ffe7f573f8a84b10bb377ddf847bb217ffb17df12d952f13582caf25739e44e5810cbaebcabc08a2199e35f91accf745444ebccbc2ef0b3947585dc0e40885004f4d294b6ab19621412 0x1fffffffef7fffffffffffffffffffffd [r239] (by decide +kernel) (closed_cons z239 (closed_nil _))
private def r241 : St := ⟨103,[47,61,73,103],1,⟨990412909531732377600,497895871209595368783⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z241 : ¬Viable c47 r241 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r241 249 0x7ffd323f5cf579eb2208fab7f3b66cb676b62922f43d38cd24b2fb8917574dd44825ec5420b29f01415b4624ad3fd1e1899d873de4d757aa883595f4082bb10762e95afd355a71c936202bc105402eff4b4b9f5e4e6b9394591fda9d5f51c397ca878890ad20c11faf2734477cbf287889c11d4a269b10d45a69a1ac9a08e101bebd33c8dae494f31fa8145604e84cd90ea810 0x1ffffffffffffffffffffffffffffffffffff76fff6757fefefffffffffdffd [r240] (by decide +kernel) (closed_cons z240 (closed_nil _))
private def r242 : St := ⟨73,[47,13,61,73],1,⟨9523201053189734400,4833940497180537561⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z242 : ¬Viable c47 r242 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r242 149 0xffff3fff9b88cf554f67a68358c7c4005d31bab32b95fc0ac701c9f5aac3285d6aea2ad9a0720acac2a3c3a6ba9fe416d46714a78e014c774ccd166d67cdaa02c0effe6fdcdce53b3c1a9b82d1cb15a379e26ae9270b2a1c 0x1ffffffffffffffffffffffffffffffffffffd [r241] (by decide +kernel) (closed_cons z241 (closed_nil _))
private def r243 : St := ⟨61,[47,13,37,61],1,⟨128691906124185600,66218362975075857⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z243 : ¬Viable c47 r243 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r243 4 0x26ea1c 0xd [r242] (by decide +kernel) (closed_cons z242 (closed_nil _))
private def r244 : St := ⟨37,[47,13,31,37],1,⟨2075675905228800,1085546934017637⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z244 : ¬Viable c47 r244 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r244 4 0xaa50a 0xc [r243] (by decide +kernel) (closed_cons z243 (closed_nil _))
private def r245 : St := ⟨31,[47,13,19,31],1,⟨54623050137600,29339106324801⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z245 : ¬Viable c47 r245 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r245 2 0xd0e 0x0 [r244] (by decide +kernel) (closed_cons z244 (closed_nil _))
private def r246 : St := ⟨19,[47,13,19],1,⟨1706970316800,946422784671⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z246 : ¬Viable c47 r246 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r246 2 0x1a0c 0x0 [r245] (by decide +kernel) (closed_cons z245 (closed_nil _))
private def r247 : St := ⟨13,[47,13],2,⟨85348515840,49811725509⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z247 : ¬Viable c47 r247 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r247 2 0x1a01 0x1 [r246] (by decide +kernel) (closed_cons z246 (closed_nil _))
private def r248 : St := ⟨7,[47,7],2,⟨6096322560,3831671193⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z248 : ¬Viable c47 r248 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r248 3 0xfa18 0x1 [r247] (by decide +kernel) (closed_cons z247 (closed_nil _))
private def r249 : St := ⟨3,[47],2,⟨762040320,547381599⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z249 : ¬Viable c47 r249 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r249 2 0x1a03 0x1 [r248] (by decide +kernel) (closed_cons z248 (closed_nil _))
private def r250 : St := ⟨18541,[59,61,103,8191,18541],0,⟨24070371630825317001408282624000,12054979589827611211004878698687⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z250 : ¬Viable c59 r250 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r250 114 0x7f6e76e5ae200ab17e66eb8d6e5f028c0ce803df30573d7b362564d9cf53901ea847b0a517c0eec3fae09af754b96f72141ddf2ed6ce3a62e155bb9db759afdc06951 0x3ffffffffffffffefffffffffffff [] (by decide +kernel) (closed_nil _)
private def r251 : St := ⟨26161,[59,61,73,8191,26161],0,⟨33962305177739830837603467264000,17009347988214235310452436850027⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z251 : ¬Viable c59 r251 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r251 58 0x3ffea55b506e1e6d6abebea5699b5e752ce6ec824873956f7a8dc73a9dc16076191a 0x3ffffffffffffff [] (by decide +kernel) (closed_nil _)
private def r252 : St := ⟨8191,[59,61,73,103,127,8191],0,⟨1298154008781432261967872000,650179579840764317512802907⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z252 : ¬Viable c59 r252 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r252 395 0x3c7428345d5794ad2a624227effe8abf9404739a91ce74b8acbf0997b21c47334dd9adcd7abcc11ebfab4de4a7f53b066ab408547fea5503502edcf70d9cbdec124c037f5fd568ad8a15fcaf114f3d354e6a03806c0575cba4cf6b55f561d8d5566fe97f2bf33f07e670a83a8a6544e916cac48a6606d3cd7bef2369afd75fe95b56ae9527c83c0d896459cd0069d9931a7cf3ceceb31b3b3c53c836fc03596d47eceb38e3db3574bd5a0757f99c2a3ffd2ac88ff5fd44417bc6ab3d4d6fbb02f1486bcb3f547d765f162b463b4abf5e9d6362f519557d8b5c8e45dfae04fb58ecc21cb1 0x67ffffffffffffea7fffff7fbfbdfffffffffffffff9f7fffffffffffffcffffffffffffffffffffffffffffcffffffffff [r250,r251] (by decide +kernel) (closed_cons z250 (closed_cons z251 (closed_nil _)))
private def r253 : St := ⟨127,[59,61,73,103,127],0,⟨158466065525077180416000,79377314105819108474277⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z253 : ¬Viable c59 r253 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r253 14 0xff9433b3ea99b1412 0x3ffd [r252] (by decide +kernel) (closed_cons z252 (closed_nil _))
private def r254 : St := ⟨103,[59,61,73,103],0,⟨1238016136914665472000,625018221305662271451⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z254 : ¬Viable c59 r254 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r254 2 0xd05 0x1 [r253] (by decide +kernel) (closed_cons z253 (closed_nil _))
private def r255 : St := ⟨73,[59,13,61,73],0,⟨11904001316487168000,6068138070928759917⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z255 : ¬Viable c59 r255 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r255 2 0xd04 0x1 [r254] (by decide +kernel) (closed_cons z254 (closed_nil _))
private def r256 : St := ⟨61,[59,13,37,61],0,⟨160864882655232000,83125179053818629⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z256 : ¬Viable c59 r256 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r256 2 0xd0e 0x1 [r255] (by decide +kernel) (closed_cons z255 (closed_nil _))
private def r257 : St := ⟨37,[59,13,31,37],0,⟨2594594881536000,1362707853341289⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z257 : ¬Viable c59 r257 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r257 2 0x1a0c 0x1 [r256] (by decide +kernel) (closed_cons z256 (closed_nil _))
private def r258 : St := ⟨31,[59,13,19,31],0,⟨68278812672000,36829941982197⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z258 : ¬Viable c59 r258 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r258 2 0xd0e 0x1 [r257] (by decide +kernel) (closed_cons z257 (closed_nil _))
private def r259 : St := ⟨19,[59,13,19],0,⟨2133712896000,1188062644587⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z259 : ¬Viable c59 r259 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r259 2 0x1a0c 0x1 [r258] (by decide +kernel) (closed_cons z258 (closed_nil _))
private def r260 : St := ⟨13,[59,13],1,⟨106685644800,62529612873⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z260 : ¬Viable c59 r260 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r260 2 0x1a01 0x1 [r259] (by decide +kernel) (closed_cons z259 (closed_nil _))
private def r261 : St := ⟨7,[59,7],1,⟨7620403200,4809970221⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z261 : ¬Viable c59 r261 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r261 2 0x3433 0x1 [r260] (by decide +kernel) (closed_cons z260 (closed_nil _))
private def r262 : St := ⟨3,[59],1,⟨952550400,687138603⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z262 : ¬Viable c59 r262 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r262 2 0x1a03 0x1 [r261] (by decide +kernel) (closed_cons z261 (closed_nil _))
private def r263 : St := ⟨3,[83],2,⟨10668564480,6766568277⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z263 : ¬Viable c83 r263 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r263 2 0xf8b2 0x3 [] (by decide +kernel) (closed_nil _)
private def r264 : St := ⟨3,[113],1,⟨36196915200,25004857299⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z264 : ¬Viable c113 r264 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r264 3 0x1ce63 0x1 [] (by decide +kernel) (closed_nil _)
private def r265 : St := ⟨3,[149],0,⟨2381376000,1735316133⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z265 : ¬Viable c149 r265 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r265 2 0x1e3 0x3 [] (by decide +kernel) (closed_nil _)
private def r266 : St := ⟨3,[167],2,⟨21337128960,13614661473⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z266 : ¬Viable c167 r266 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r266 2 0xf8b2 0x3 [] (by decide +kernel) (closed_nil _)
private def r267 : St := ⟨3,[191],2,⟨3048161280,2224465647⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z267 : ¬Viable c191 r267 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r267 10 0xfe9cce60703 0x39f [] (by decide +kernel) (closed_nil _)
private def r268 : St := ⟨3,[227],1,⟨72393830400,50230996521⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z268 : ¬Viable c227 r268 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r268 3 0x16e63 0x1 [] (by decide +kernel) (closed_nil _)
private def r269 : St := ⟨3,[239],1,⟨3810201600,2783493663⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z269 : ¬Viable c239 r269 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r269 7 0x3d9cc0e63 0x7f [] (by decide +kernel) (closed_nil _)
private def r270 : St := ⟨3,[311],2,⟨554765352960,329605247517⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z270 : ¬Viable c311 r270 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r270 4 0xfe611 0x7 [] (by decide +kernel) (closed_nil _)
private def r271 : St := ⟨3,[383],2,⟨6096322560,4460577711⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z271 : ¬Viable c383 r271 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r271 8 0x3f2ce60703 0x9f [] (by decide +kernel) (closed_nil _)
private def r272 : St := ⟨3,[389],1,⟨693456691200,412271515383⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z272 : ¬Viable c389 r272 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r272 4 0xfe611 0xf [] (by decide +kernel) (closed_nil _)
private def r273 : St := ⟨3,[419],1,⟨53342822400,34158941061⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z273 : ¬Viable c419 r273 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r273 1 0x23 0x1 [] (by decide +kernel) (closed_nil _)
private def r274 : St := ⟨3,[443],1,⟨5357143449600,3627031999893⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z274 : ¬Viable c443 r274 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r274 4 0xf1e63 0x5 [] (by decide +kernel) (closed_nil _)
private def r275 : St := ⟨3,[479],1,⟨7620403200,5578633743⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z275 : ¬Viable c479 r275 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r275 6 0x5bcc0e63 0x3f [] (by decide +kernel) (closed_nil _)
private def r276 : St := ⟨3,[569],0,⟨180984576000,125909414187⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z276 : ¬Viable c569 r276 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r276 2 0x3c3 0x3 [] (by decide +kernel) (closed_nil _)
private def r277 : St := ⟨3,[599],0,⟨9525504000,6976203783⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z277 : ¬Viable c599 r277 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r277 2 0x1e3 0x3 [] (by decide +kernel) (closed_nil _)
private def r278 : St := ⟨3,[617],2,⟨114281662709760,67352871655797⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z278 : ¬Viable c617 r278 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r278 4 0x14e611 0x7 [] (by decide +kernel) (closed_nil _)
private def r279 : St := ⟨3,[743],2,⟨377971998720,268251922761⟩⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem z279 : ¬Viable c743 r279 :=
  FivePairProbe.close FivePairProbe.massPairSound _ r279 5 0xf60703 0x3 [] (by decide +kernel) (closed_nil _)
theorem closed_29 : ¬Viable (fiveCfg [3,29,79,157,313]) (fiveRoot [3,29,79,157,313] [29] 1) := z232
theorem closed_41 : ¬Viable (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) := z233
theorem closed_47 : ¬Viable (fiveCfg [3,47,79,157,313]) (fiveRoot [3,47,79,157,313] [47] 2) := z249
theorem closed_59 : ¬Viable (fiveCfg [3,59,79,157,313]) (fiveRoot [3,59,79,157,313] [59] 1) := z262
theorem closed_83 : ¬Viable (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) := z263
theorem closed_113 : ¬Viable (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) := z264
theorem closed_149 : ¬Viable (fiveCfg [3,79,149,157,313]) (fiveRoot [3,79,149,157,313] [149] 0) := z265
theorem closed_167 : ¬Viable (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) := z266
theorem closed_191 : ¬Viable (fiveCfg [3,79,157,191,313]) (fiveRoot [3,79,157,191,313] [191] 2) := z267
theorem closed_227 : ¬Viable (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) := z268
theorem closed_239 : ¬Viable (fiveCfg [3,79,157,239,313]) (fiveRoot [3,79,157,239,313] [239] 1) := z269
theorem closed_311 : ¬Viable (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) := z270
theorem closed_383 : ¬Viable (fiveCfg [3,79,157,313,383]) (fiveRoot [3,79,157,313,383] [383] 2) := z271
theorem closed_389 : ¬Viable (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) := z272
theorem closed_419 : ¬Viable (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) := z273
theorem closed_443 : ¬Viable (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) := z274
theorem closed_479 : ¬Viable (fiveCfg [3,79,157,313,479]) (fiveRoot [3,79,157,313,479] [479] 1) := z275
theorem closed_569 : ¬Viable (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) := z276
theorem closed_599 : ¬Viable (fiveCfg [3,79,157,313,599]) (fiveRoot [3,79,157,313,599] [599] 0) := z277
theorem closed_617 : ¬Viable (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) := z278
theorem closed_743 : ¬Viable (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) := z279
end FiveLarge.Packed

/-
The path weights, edge estimates and 5-adic budget come from MatriX-'s PR #39114.
The argument below only needs that one supplier of 3 is large. This
proves the uniform supplier bound required by Aryan-Poonacha's PR #39239.
-/
namespace FiveFourSupplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- Exact beta weights for the 5^4 core; uses ancestor B_step, step_ge, one_add_le_B, two_mul_le.
def beta (q : ℕ) : ℚ :=
  if q = 3 then 1520 / 1137 else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem beta_default {p : ℕ}
    (h : ¬ (p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313)) :
    beta p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  push_neg at h
  rcases h with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313⟩
  simp only [beta, h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313, if_false]

set_option maxHeartbeats 2000000 in
theorem beta_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [beta]
  · rw [beta_default h]
    exact ⟨one_add_le_B hp, le_rfl⟩

theorem beta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < beta p :=
  lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)) (beta_bounds hp).1

set_option maxHeartbeats 4000000 in
theorem beta_edge {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hmin3 : 3 ∣ p + 1 → c ≤ 3) (hlarge : 3 ∣ p + 1 → 759 ≤ p)
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hc79 : c ≠ 79) (hc157 : c ≠ 157) (hc313 : c ≠ 313) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  have hB := (beta_bounds hp.two_le).2
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hs : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 1777 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 1021 ∨ c = 199 ∨ c = 397
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_ge (c := 3) (t := 759) (by norm_num) (hlarge hd) hB (by norm_num [beta])
    · by_cases hbig : 24 ≤ p
      · exact step_ge (c := 7) (t := 24) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 14 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 181 ≤ p
      · exact step_ge (c := 13) (t := 181) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 26 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1415 ≤ p
      · exact step_ge (c := 103) (t := 1415) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 206 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 823) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 1646 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 108 ≤ p
      · exact step_ge (c := 31) (t := 108) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 62 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 853 ≤ p
      · exact step_ge (c := 61) (t := 853) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 122 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 9739 ≤ p
      · exact step_ge (c := 487) (t := 9739) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 974 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 2539 ≤ p
      · exact step_ge (c := 127) (t := 2539) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 254 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 1777) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 2 := by omega
        have hpeq : p = 3554 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 49 ≤ p
      · exact step_ge (c := 19) (t := 49) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 38 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 134 ≤ p
      · exact step_ge (c := 37) (t := 134) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 74 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 1459 ≤ p
      · exact step_ge (c := 73) (t := 1459) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 146 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 8167 ≤ p
      · exact step_ge (c := 1021) (t := 8167) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 3 := by omega
        have hpeq : p = 2042 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 696 ≤ p
      · exact step_ge (c := 199) (t := 696) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 398 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
    · by_cases hbig : 5557 ≤ p
      · exact step_ge (c := 397) (t := 5557) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 794 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmin3 (by norm_num); norm_num at hbad)
  · have he : beta c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      apply beta_default
      push_neg at hs ⊢
      rcases hs with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397⟩
      exact ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, hc79, hc157, hc313⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

-- Paste inside namespace FiveFourSupplier, after beta, beta_bounds, beta_pos.
-- Assumes the same opens as the core proof.
private theorem beta_ge_one625 {q : ℕ} (hq : q.Prime) : (1 : ℚ) ≤ beta q := by
  have h : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(beta_bounds hq.two_le).1]

private theorem v5_sum_budget625 {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hT : T ⊆ P) : ∑ q ∈ T, (q + 1).factorization 5 ≤ 4 := by
  have hb := budget5 hP hP5 E hT
  have hn : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn,
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hb
  omega

private theorem beta_smooth625 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ¬ ∃ k : ℕ, q + 1 = 2 ^ k) (h19 : q ≠ 19) (h79 : q ≠ 79) :
    beta q ≤ (251/250 : ℚ) ^ (q+1).factorization 5 := by
  obtain ⟨k,j,hk,hj,he⟩ := zleaf_form (z := 5) (by norm_num) (by norm_num) hq hq2 hl hnm
  have hd : 5 ∣ q + 1 := by
    rw [he]
    exact (pow_dvd_pow 5 hj).mul_left _
  have hv : 1 ≤ (q+1).factorization 5 :=
    (by norm_num : Nat.Prime 5).factorization_pos_of_dvd (by omega) hd
  rcases zleaf_cases hq (fun c hc hc2 hcd => Finset.mem_singleton.mp (hl c hc hc2 hcd)) hd
    with h | h | h | h | h
  · exact (h19 h).elim
  · exact (h79 h).elim
  · subst q
    have hv2 : 2 ≤ (199+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 199 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · subst q
    have hv2 : 2 ≤ (499+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 499 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · have hB : beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (beta_bounds hq.two_le).2
    calc beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := hB
      _ ≤ ((1249 : ℚ) + 1) / ((1249 : ℚ) - 1) := B_anti (by norm_num) h
      _ ≤ (251/250 : ℚ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv

private theorem prod_beta_pow625 (T : Finset ℕ)
    (h : ∀ q ∈ T, 0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5) :
    ∏ q ∈ T, beta q ≤ (251/250 : ℚ)^(∑ q ∈ T, (q+1).factorization 5) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, pow_add]
    exact mul_le_mul (h q (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1)
      (by positivity)

private theorem nonmersenne_budget625 {m : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hLP : L ⊆ P) (h79 : 79 ∈ P)
    (hl : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ L, beta q ≤ beta 79 * beta 19 * (251/250 : ℚ)^2 := by
  classical
  let U := L.erase 79
  have hUL : U ⊆ L := Finset.erase_subset _ _
  have hU79 : 79 ∉ U := Finset.notMem_erase _ _
  have hTP : insert 79 U ⊆ P := Finset.insert_subset_iff.mpr ⟨h79, hUL.trans hLP⟩
  have hLT : L ⊆ insert 79 U := by
    intro q hq
    by_cases he : q = 79
    · subst q; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hq⟩)
  have hpadded : ∏ q ∈ L, beta q ≤ ∏ q ∈ insert 79 U, beta q :=
    Finset.prod_le_prod_of_subset_of_one_le hLT
      (fun q hq => (beta_pos (hP q (hLP hq)).1.two_le).le)
      (fun q hq _ => beta_ge_one625 (hP q (hTP hq)).1)
  have hb := v5_sum_budget625 hP hP5 E hTP
  have h80 : (79+1 : ℕ).factorization 5 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
      (by norm_num : (79+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 79+1)
    have h2 : ¬ 2 ≤ (79+1 : ℕ).factorization 5 := by
      intro h
      have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (79+1 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  rw [Finset.sum_insert hU79, h80] at hb
  have hUbudget : ∑ q ∈ U, (q+1).factorization 5 ≤ 3 := by omega
  have hp79 : (0 : ℚ) ≤ beta 79 := (beta_pos (by norm_num : 2 ≤ 79)).le
  have hp19 : (0 : ℚ) ≤ beta 19 := (beta_pos (by norm_num : 2 ≤ 19)).le
  have halpha19 : (251/250 : ℚ) ≤ beta 19 := by norm_num [beta]
  have hpoint : ∀ q ∈ U, q ≠ 19 →
      0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5 := by
    intro q hq hq19
    have hqL := hUL hq
    have hqP := hP q (hLP hqL)
    exact ⟨(beta_pos hqP.1.two_le).le, beta_smooth625 hqP.1 hqP.2
      (hl q hqL) (hnm q hqL) hq19 (Finset.mem_erase.mp hq).1⟩
  apply hpadded.trans
  rw [Finset.prod_insert hU79, mul_assoc (beta 79) (beta 19)]
  apply mul_le_mul_of_nonneg_left _ hp79
  by_cases h19 : 19 ∈ U
  · let V := U.erase 19
    have hV19 : 19 ∉ V := Finset.notMem_erase _ _
    have hUV : insert 19 V = U := Finset.insert_erase h19
    have h20 : (19+1 : ℕ).factorization 5 = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (19+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 19+1)
      have h2 : ¬ 2 ≤ (19+1 : ℕ).factorization 5 := by
        intro h
        have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
          (by norm_num : (19+1 : ℕ) ≠ 0)).mpr h
        norm_num at hd
      omega
    rw [← hUV, Finset.sum_insert hV19, h20] at hUbudget
    have hVbudget : ∑ q ∈ V, (q+1).factorization 5 ≤ 2 := by omega
    rw [← hUV, Finset.prod_insert hV19]
    apply mul_le_mul_of_nonneg_left _ hp19
    exact (prod_beta_pow625 V (fun q hq =>
      hpoint q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)).trans
      (pow_le_pow_right₀ (by norm_num) hVbudget)
  · calc
      ∏ q ∈ U, beta q ≤ (251/250 : ℚ)^(∑ q ∈ U, (q+1).factorization 5) :=
        prod_beta_pow625 U (fun q hq => hpoint q hq (fun he => h19 (he ▸ hq)))
      _ ≤ (251/250 : ℚ)^3 := pow_le_pow_right₀ (by norm_num) hUbudget
      _ = (251/250 : ℚ) * (251/250)^2 := by ring
      _ ≤ beta 19 * (251/250)^2 := mul_le_mul_of_nonneg_right halpha19 (by positivity)

set_option maxHeartbeats 4000000 in
theorem supplier_le {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) {r : ℕ} (hrP : r ∈ P) (hr3 : 3 ∣ r + 1) : r ≤ 758 := by
  by_contra! hrlarge
  classical
  obtain ⟨S1, _, S3, _, _, _, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have hlarge : ∀ p ∈ P, 3 ∣ p + 1 → 759 ≤ p := by
    intro p hp hp3
    have he := S3 3 (by norm_num) (by norm_num) (by decide) p hp r hrP hp3 hr3
    omega
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      beta c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
    intro p hp c hc hd hmin _
    by_cases hc79 : c = 79
    · subst c
      have he := S3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
      subst p
      norm_num [beta]
    by_cases hc157 : c = 157
    · subst c
      have he := S3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
      subst p
      norm_num [beta]
    by_cases hc313 : c = 313
    · subst c
      exact (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp hd).elim
    exact beta_edge (hP p hp).1 (hP p hp).2 (fun e => h5 (e ▸ hp))
      (hmin 3 Nat.prime_three (by decide) (by decide)) (hlarge p hp)
      (hP c hc).1 (hP c hc).2 hd hc79 hc157 hc313
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK54 (by norm_num) E beta
    (fun p hp => beta_bounds (hP p hp).1.two_le) hstep
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hm := mersenne_bound beta M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le,
      (beta_bounds (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩) (by norm_num [beta])
  have hZP : Z ⊆ P := (Finset.filter_subset _ _).trans hLP
  have hz := nonmersenne_budget625 hP h5 E hZP h79
    (fun q hq => hL q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hprod : ∏ q ∈ L, beta q ≤
      ((beta 3 * beta 7 * beta 31 * beta 127) * (2048 / 2047)) *
      (beta 79 * beta 19 * (251/250)^2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) beta]
    exact mul_le_mul hm hz (Finset.prod_nonneg fun q hq =>
      (beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).le) (by norm_num [beta])
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^a) * (626/625) * ∏ q ∈ L, beta q := by
    norm_num at hmain ⊢
    exact hmain
  have hpower : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have htime : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hpower)
  have hcoefficient := mul_le_mul_of_nonneg_right htime (by norm_num : (0 : ℚ) ≤ 626 / 625)
  have htotal := hmain'.trans
    (mul_le_mul hcoefficient hprod
      (Finset.prod_nonneg fun q hq => (beta_pos (hP q (hLP hq)).1.two_le).le)
      (by positivity))
  norm_num [beta] at htotal

theorem supplier_of_unitaryPerfect_le {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : 20 ≤ padicValNat 2 n)
    (hq : q.Prime) (hqd : q ∣ n) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : 3 ∣ q + 1) :
    q ≤ 758 := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5 : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by simp
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, h.2.ne'⟩⟩, hq5⟩
  exact supplier_le hP h5 E ha hqP hq3

end FiveFourSupplier

namespace FixedSupplierHigh

theorem exists_prime_two_mod_three (x : ℕ) (hx : x % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p % 3 = 2 := by
  revert hx
  induction x using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    by_cases hp2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,hp2⟩
    · have ha : a % 3 = 2 := by
        rw [Nat.mul_mod] at h
        have hv := Nat.mod_lt p (by decide : 0 < 3)
        interval_cases hpr : p % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.trans (dvd_mul_left _ _),hm⟩

theorem large_prime_supplier {a : ℕ} (ha : 0 < a) (hhigh : 8192 ∣ a) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ 3 ∣ p + 1 ∧ 16384 < p := by
  obtain ⟨t, ht⟩ := hhigh
  have he : 2 ^ a = 4 ^ (4096*t) := by
    rw [ht, show 8192*t = 2 * (4096*t) by ring, pow_mul]
    rfl
  have hmod : (4:ℕ)^(4096*t) ≡ 1 [MOD 3] :=
    ((show (4:ℕ) ≡ 1 [MOD 3] by decide).pow (4096*t)).trans (by rw [one_pow])
  change (4:ℕ)^(4096*t) % 3 = 1 at hmod
  have hmod' : ((2:ℕ)^a+1) % 3 = 2 := by omega
  obtain ⟨p,hp,hd,hpmod⟩ := exists_prime_two_mod_three _ hmod'
  have hp2 : p ≠ 2 := by
    intro hp2
    exact (even_two.pow_of_ne_zero ha.ne').add_one.not_two_dvd_nat (hp2 ▸ hd)
  have hd' : p ∣ (2^t)^(2^13) + 1 := by
    rw [← pow_mul, Nat.mul_comm t (2^13)]
    change p ∣ 2 ^ (8192*t) + 1
    rwa [← ht]
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hd'
  have hpos := hp.two_le
  norm_num at hk
  exact ⟨p,hp,hd,by omega,by omega⟩

private theorem twice_dvd {a d : ℕ} (hd : 0 < d) (h : d ∣ a) (hn : a % (2*d) ≠ d) :
    2*d ∣ a := by
  obtain ⟨k,rfl⟩ := h
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · use t
    ring
  · have he : d * (2*t+1) = (2*d)*t + d := by ring
    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : d < 2*d)] at hn
    contradiction

theorem classes {a : ℕ} (hEven : Even a)
    (hR : ∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      a % 2 ^ (r + 1) ≠ 2 ^ r) : a % 4 = 2 ∨ 8192 ∣ a := by
  have he := Nat.even_iff.mp hEven
  by_cases h : a % 4 = 2
  · exact Or.inl h
  right
  have h2 : 4 ∣ a := by omega
  have h3 : 8 ∣ a := twice_dvd (d := 4) (by decide) h2 (hR 2 (by simp))
  have h4 : 16 ∣ a := twice_dvd (d := 8) (by decide) h3 (hR 3 (by simp))
  have h5 : 32 ∣ a := twice_dvd (d := 16) (by decide) h4 (hR 4 (by simp))
  have h6 : 64 ∣ a := twice_dvd (d := 32) (by decide) h5 (hR 5 (by simp))
  have h7 : 128 ∣ a := twice_dvd (d := 64) (by decide) h6 (hR 6 (by simp))
  have h8 : 256 ∣ a := twice_dvd (d := 128) (by decide) h7 (hR 7 (by simp))
  have h9 : 512 ∣ a := twice_dvd (d := 256) (by decide) h8 (hR 8 (by simp))
  have h10 : 1024 ∣ a := twice_dvd (d := 512) (by decide) h9 (hR 9 (by simp))
  have h11 : 2048 ∣ a := twice_dvd (d := 1024) (by decide) h10 (hR 10 (by simp))
  have h12 : 4096 ∣ a := twice_dvd (d := 2048) (by decide) h11 (hR 11 (by simp))
  have h13 : 8192 ∣ a := twice_dvd (d := 4096) (by decide) h12 (hR 12 (by simp))
  exact h13

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem high_impossible {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (hi : 8192 ∣ a) : False := by
  obtain ⟨p,hp,hd,h3,hbig⟩ := large_prime_supplier (by omega : 0 < a) hi
  obtain ⟨_, hforce, _⟩ := facts hP hK54 E
  have hpf := hforce p hp (by omega) (by simpa using (show p ≠ 5 by omega)) hd
  have hbound := FiveFourSupplier.supplier_le hP h5 E ha hpf h3
  omega

end FixedSupplierHigh

namespace FiveBridge
open Finset FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

abbrev Balance (a : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 5 ^ 4) * (∏ p ∈ P, (p+1)) = 2 ^ (a+1) * 5 ^ 4 * ∏ p ∈ P, p

structure Family (P : Finset ℕ) (q : ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  five_out : 5 ∉ P
  supplier : q ∈ P
  seed : 313 ∈ P
  child : ∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p + 1 → c ∈ P
  unique : ∀ {p r c : ℕ}, p ∈ P → r ∈ P → c.Prime → c ≠ 2 → c ≠ 5 →
    c ∣ p+1 → c ∣ r+1 → p=r
  square : ∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 5 → ¬ c*c ∣ p+1
  seed_used : ∀ p ∈ P, ¬ 313 ∣ p+1
  supplier_only : ∀ p ∈ P, 3 ∣ p+1 → p=q
  budget : ¬ 5^4 ∣ ∏ p ∈ P, (p+1)
  weight : (fiveCfg []).lower.val ≤ ∏ p ∈ P, (1+1/(p:ℚ)) ∧
    (∏ p ∈ P, (1+1/(p:ℚ))) < (fiveCfg []).upper.val

set_option maxRecDepth 4096 in
theorem family {a q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P) (hq : q ∈ P) (hq3 : 3 ∣ q+1) (E : Balance a P)
    (ha : 128 ≤ a) (hmod : a % 4 = 2) : Family P q := by
  classical
  obtain ⟨ch, _, un, _, _, sq, seed, used⟩ := facts hP hK54 E
  refine ⟨hP, h5, hq, seed 313 (by norm_num) (by decide) (by decide) (by norm_num),
    fun hp hc h2 h5' hd => ch _ hc h2 (by simpa using h5') _ hp hd,
    fun hp hr hc h2 h5' hd he => un _ hc h2 (by simpa using h5') _ hp _ hr hd he,
    fun hp hc h2 h5' => sq _ hc h2 (by simpa using h5') _ hp,
    used 313 (by norm_num) (by decide) (by decide) (by norm_num),
    fun p hp hd => un 3 (by decide) (by decide) (by decide) p hp q hq hd hq3, ?_, ?_⟩
  · have d : 5 ∣ 2^a+1 := by
      have ht := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2) hmod
      simpa only [Nat.add_comm 1, show (2:ℕ)^2+1=5 by decide] using ht
    intro hpow
    apply kill_v5 hP h5 E d (Finset.Subset.refl P)
    obtain ⟨t, ht⟩ := hpow
    exact ⟨(1+5^4)*t, by rw [ht]; ring⟩
  · have hprod : 0 < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    have hfac : (∏ p ∈ P, (1+1/(p:ℚ))) =
        (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P, (p:ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      field_simp
    have ht : 0 < (2:ℚ)^a + 1 := by positivity
    have hc := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at hc
    rw [pow_succ] at hc
    have eq : (∏ p ∈ P, (1+1/(p:ℚ))) =
        (625/313:ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) := by
      rw [hfac]
      field_simp [hprod.ne', ht.ne']
      norm_num at hc ⊢
      nlinarith only [hc]
    rw [eq]
    have hl : (2:ℚ)^128 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    constructor
    · rw [le_div_iff₀ ht]
      norm_num [fiveCfg, Frac.val] at hl ⊢
      linarith
    · rw [div_lt_iff₀ ht]
      norm_num [fiveCfg, Frac.val]
      <;> linarith

def seedCheck (f s : List ℕ) (b : ℕ) : Bool :=
  decide f.Nodup && decide s.Nodup && f.contains 3 &&
  s.all (fun c => decide (7 ≤ c) && f.contains c) &&
  f.all (fun c => s.contains c || c == 313 || f.any (fun p => decide (c ∣ p+1))) &&
  decide (b ≤ 3 ∧ 5^(3-b) ∣ (f.map (·+1)).prod)

theorem weight_list (f : List ℕ) (good : f.Nodup) (pos : ∀ c ∈ f, 0<c) :
    (((f.map (fun p : ℕ => p+1)).prod : ℕ) : ℚ) / (f.prod:ℚ) = ∏ p ∈ f.toFinset, (1+1/(p:ℚ)) := by
  induction f with
  | nil => simp
  | cons p f ih =>
    obtain ⟨hout, hn⟩ := List.nodup_cons.mp good
    have hp : 0 < p := pos p (by simp)
    have ht : ∀ c ∈ f, 0<c := fun c hc => pos c (by simp [hc])
    have hd : f.prod ≠ 0 := List.prod_ne_zero (fun h => by have := ht 0 h; omega)
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hout), ← ih hn ht]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd' : (f.prod:ℚ) ≠ 0 := by exact_mod_cast hd
    field_simp
    <;> ring

theorem start {P : Finset ℕ} {q b : ℕ} {f s : List ℕ} (fam : Family P q)
    (hcheck : seedCheck f s b = true) (hf : f.toFinset ⊆ P) :
    Viable (fiveCfg f) (fiveRoot f s b) := by
  classical
  simp only [seedCheck, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hn, hs⟩, h3⟩, sub⟩, cover⟩, hb, hd⟩ := hcheck
  let T := P \ f.toFinset
  have memT {p : ℕ} (hp : p ∈ T) := Finset.mem_sdiff.mp hp
  have memF (p : ℕ) (hp : p ∈ f) : p ∈ P := hf (List.mem_toFinset.mpr hp)
  have pos (p : ℕ) (hp : p ∈ f) : 0 < p := (fam.prime p (memF p hp)).1.pos
  have hpw : 0 < f.prod := List.prod_pos pos
  have hmw : 0 < (f.map (·+1)).prod := List.prod_pos (fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; omega)
  have hw : (fiveRoot f s b).w.val * ∏ p ∈ T, (1+1/(p:ℚ)) = ∏ p ∈ P, (1+1/(p:ℚ)) := by
    rw [show (fiveRoot f s b).w.val = _ from weight_list f hn pos, mul_comm]
    exact Finset.prod_sdiff hf
  refine ⟨T, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hmw,hpw⟩, ?_, ?_⟩
  · exact le_rfl
  · intro c hc
    obtain ⟨hge, hcf⟩ := sub c hc
    exact ⟨(fam.prime c (memF c hcf)).1,hge,Or.inr hcf⟩
  · intro p hp
    obtain ⟨hpp,h2⟩ := fam.prime p (memT hp).1
    have h3p : p ≠ 3 := fun e => (memT hp).2 (e ▸ List.mem_toFinset.mpr h3)
    have h5p : p ≠ 5 := fun e => fam.five_out (e ▸ (memT hp).1)
    have hp7 : 7 ≤ p := by
      by_contra! h
      have hp2 := hpp.two_le
      have : p=4 ∨ p=6 := by omega
      rcases this with rfl | rfl <;> norm_num at hpp
    exact ⟨hpp,hp7,by change 3<p; omega⟩
  · intro p hp c hc h2 h5 hdiv
    have hcP := fam.child (memT hp).1 hc h2 h5 hdiv
    by_cases hcf : c ∈ f
    · rcases cover c hcf with (hcs | hseed) | ⟨r,hr,hd'⟩
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hcs)
      · subst c; exact (fam.seed_used p (memT hp).1 hdiv).elim
      · have he := fam.unique (memT hp).1 (memF r hr) hc h2 h5 hdiv hd'
        exact ((memT hp).2 (he ▸ List.mem_toFinset.mpr hr)).elim
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcP, by simpa using hcf⟩)
  · intro p hp r hr c hc h2 h5 d e
    exact fam.unique (memT hp).1 (memT hr).1 hc h2 h5 d e
  · intro p hp c hc h2 h5
    exact fam.square (memT hp).1 hc h2 h5
  · intro p hp
    exact fun h => (memT hp).2 (List.mem_toFinset.mpr h)
  · intro dv
    apply fam.budget
    change 5^(b+1) ∣ ∏ p ∈ P \ f.toFinset, (p+1) at dv
    have de : (f.map (·+1)).prod = ∏ p ∈ f.toFinset, (p+1) := by
      rw [List.prod_toFinset _ hn]
    rw [de] at hd
    have prod := Nat.mul_dvd_mul dv hd
    rw [← pow_add, show b+1+(3-b)=4 by omega, Finset.prod_sdiff hf] at prod
    exact prod
  · rw [hw]; exact fam.weight.1
  · rw [hw]; exact fam.weight.2

end FiveBridge

namespace FiveBridge
open Finset FiveLarge

private theorem case_17 {P : Finset ℕ} (fam : Family P 17) : False := by
  have h17 := fam.supplier
  exact fam.square h17 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_29 {P : Finset ℕ} (fam : Family P 29) : Viable (fiveCfg [3,29,79,157,313]) (fiveRoot [3,29,79,157,313] [29] 1) := by
  have h29 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h29 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h29,h79,h157,h313⟩

private theorem case_41 {P : Finset ℕ} (fam : Family P 41) : Viable (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) := by
  have h41 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h41 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h41 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h41,h79,h157,h313⟩

private theorem case_47 {P : Finset ℕ} (fam : Family P 47) : Viable (fiveCfg [3,47,79,157,313]) (fiveRoot [3,47,79,157,313] [47] 2) := by
  have h47 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h47 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h47,h79,h157,h313⟩

private theorem case_53 {P : Finset ℕ} (fam : Family P 53) : False := by
  have h53 := fam.supplier
  exact fam.square h53 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_59 {P : Finset ℕ} (fam : Family P 59) : Viable (fiveCfg [3,59,79,157,313]) (fiveRoot [3,59,79,157,313] [59] 1) := by
  have h59 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h59 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h59,h79,h157,h313⟩

private theorem case_71 {P : Finset ℕ} (fam : Family P 71) : False := by
  have h71 := fam.supplier
  exact fam.square h71 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_83 {P : Finset ℕ} (fam : Family P 83) : Viable (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) := by
  have h83 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h83 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h83 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h83,h157,h313⟩

private theorem case_89 {P : Finset ℕ} (fam : Family P 89) : False := by
  have h89 := fam.supplier
  exact fam.square h89 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_101 {P : Finset ℕ} (fam : Family P 101) : False := by
  have h101 := fam.supplier
  have h17 : 17 ∈ P := fam.child h101 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 101) (fam.supplier_only 17 h17 (by decide))

private theorem case_107 {P : Finset ℕ} (fam : Family P 107) : False := by
  have h107 := fam.supplier
  exact fam.square h107 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_113 {P : Finset ℕ} (fam : Family P 113) : Viable (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) := by
  have h113 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h113 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h113 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h113,h157,h313⟩

private theorem case_131 {P : Finset ℕ} (fam : Family P 131) : False := by
  have h131 := fam.supplier
  have h11 : 11 ∈ P := fam.child h131 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 131) (fam.supplier_only 11 h11 (by decide))

private theorem case_137 {P : Finset ℕ} (fam : Family P 137) : False := by
  have h137 := fam.supplier
  have h23 : 23 ∈ P := fam.child h137 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 23 ≠ 137) (fam.supplier_only 23 h23 (by decide))

private theorem case_149 {P : Finset ℕ} (fam : Family P 149) : Viable (fiveCfg [3,79,149,157,313]) (fiveRoot [3,79,149,157,313] [149] 0) := by
  have h149 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h149 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h149,h157,h313⟩

private theorem case_167 {P : Finset ℕ} (fam : Family P 167) : Viable (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) := by
  have h167 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h167 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h167 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h157,h167,h313⟩

private theorem case_173 {P : Finset ℕ} (fam : Family P 173) : False := by
  have h173 := fam.supplier
  have h29 : 29 ∈ P := fam.child h173 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 29 ≠ 173) (fam.supplier_only 29 h29 (by decide))

private theorem case_179 {P : Finset ℕ} (fam : Family P 179) : False := by
  have h179 := fam.supplier
  exact fam.square h179 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_191 {P : Finset ℕ} (fam : Family P 191) : Viable (fiveCfg [3,79,157,191,313]) (fiveRoot [3,79,157,191,313] [191] 2) := by
  have h191 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h191 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h191,h313⟩

private theorem case_197 {P : Finset ℕ} (fam : Family P 197) : False := by
  have h197 := fam.supplier
  exact fam.square h197 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_227 {P : Finset ℕ} (fam : Family P 227) : Viable (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) := by
  have h227 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h227 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h227 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h157,h227,h313⟩

private theorem case_233 {P : Finset ℕ} (fam : Family P 233) : False := by
  have h233 := fam.supplier
  exact fam.square h233 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_239 {P : Finset ℕ} (fam : Family P 239) : Viable (fiveCfg [3,79,157,239,313]) (fiveRoot [3,79,157,239,313] [239] 1) := by
  have h239 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h239 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h239,h313⟩

private theorem case_251 {P : Finset ℕ} (fam : Family P 251) : False := by
  have h251 := fam.supplier
  exact fam.square h251 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_257 {P : Finset ℕ} (fam : Family P 257) : False := by
  have h257 := fam.supplier
  have h43 : 43 ∈ P := fam.child h257 (by norm_num) (by decide) (by decide) (by decide)
  have h11 : 11 ∈ P := fam.child h43 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 257) (fam.supplier_only 11 h11 (by decide))

private theorem case_263 {P : Finset ℕ} (fam : Family P 263) : False := by
  have h263 := fam.supplier
  have h11 : 11 ∈ P := fam.child h263 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 263) (fam.supplier_only 11 h11 (by decide))

private theorem case_269 {P : Finset ℕ} (fam : Family P 269) : False := by
  have h269 := fam.supplier
  exact fam.square h269 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_281 {P : Finset ℕ} (fam : Family P 281) : False := by
  have h281 := fam.supplier
  have h47 : 47 ∈ P := fam.child h281 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 47 ≠ 281) (fam.supplier_only 47 h47 (by decide))

private theorem case_293 {P : Finset ℕ} (fam : Family P 293) : False := by
  have h293 := fam.supplier
  exact fam.square h293 (c:=7) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_311 {P : Finset ℕ} (fam : Family P 311) : Viable (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) := by
  have h311 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h311 (by decide) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h311 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h157,h311,h313⟩

private theorem case_317 {P : Finset ℕ} (fam : Family P 317) : False := by
  have h317 := fam.supplier
  have h53 : 53 ∈ P := fam.child h317 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 53 ≠ 317) (fam.supplier_only 53 h53 (by decide))

private theorem case_347 {P : Finset ℕ} (fam : Family P 347) : False := by
  have h347 := fam.supplier
  have h29 : 29 ∈ P := fam.child h347 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 29 ≠ 347) (fam.supplier_only 29 h29 (by decide))

private theorem case_353 {P : Finset ℕ} (fam : Family P 353) : False := by
  have h353 := fam.supplier
  have h59 : 59 ∈ P := fam.child h353 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 59 ≠ 353) (fam.supplier_only 59 h59 (by decide))

private theorem case_359 {P : Finset ℕ} (fam : Family P 359) : False := by
  have h359 := fam.supplier
  exact fam.square h359 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_383 {P : Finset ℕ} (fam : Family P 383) : Viable (fiveCfg [3,79,157,313,383]) (fiveRoot [3,79,157,313,383] [383] 2) := by
  have h383 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h383 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h313,h383⟩

private theorem case_389 {P : Finset ℕ} (fam : Family P 389) : Viable (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) := by
  have h389 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h389 (by decide) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h389 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h157,h313,h389⟩

private theorem case_401 {P : Finset ℕ} (fam : Family P 401) : False := by
  have h401 := fam.supplier
  have h67 : 67 ∈ P := fam.child h401 (by norm_num) (by decide) (by decide) (by decide)
  have h17 : 17 ∈ P := fam.child h67 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 401) (fam.supplier_only 17 h17 (by decide))

private theorem case_419 {P : Finset ℕ} (fam : Family P 419) : Viable (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) := by
  have h419 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h419 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h419 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h157,h313,h419⟩

private theorem case_431 {P : Finset ℕ} (fam : Family P 431) : False := by
  have h431 := fam.supplier
  exact fam.square h431 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_443 {P : Finset ℕ} (fam : Family P 443) : Viable (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) := by
  have h443 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h443 (by decide) (by decide) (by decide) (by decide)
  have h37 : 37 ∈ P := fam.child h443 (by norm_num) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h37 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h37,h79,h157,h313,h443⟩

private theorem case_449 {P : Finset ℕ} (fam : Family P 449) : False := by
  have h449 := fam.supplier
  exact fam.square h449 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_461 {P : Finset ℕ} (fam : Family P 461) : False := by
  have h461 := fam.supplier
  have h11 : 11 ∈ P := fam.child h461 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 461) (fam.supplier_only 11 h11 (by decide))

private theorem case_467 {P : Finset ℕ} (fam : Family P 467) : False := by
  have h467 := fam.supplier
  exact fam.square h467 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_479 {P : Finset ℕ} (fam : Family P 479) : Viable (fiveCfg [3,79,157,313,479]) (fiveRoot [3,79,157,313,479] [479] 1) := by
  have h479 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h479 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h313,h479⟩

private theorem case_491 {P : Finset ℕ} (fam : Family P 491) : False := by
  have h491 := fam.supplier
  have h41 : 41 ∈ P := fam.child h491 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 41 ≠ 491) (fam.supplier_only 41 h41 (by decide))

private theorem case_503 {P : Finset ℕ} (fam : Family P 503) : False := by
  have h503 := fam.supplier
  exact fam.square h503 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_509 {P : Finset ℕ} (fam : Family P 509) : False := by
  have h509 := fam.supplier
  have h17 : 17 ∈ P := fam.child h509 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 509) (fam.supplier_only 17 h17 (by decide))

private theorem case_521 {P : Finset ℕ} (fam : Family P 521) : False := by
  have h521 := fam.supplier
  exact fam.square h521 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_557 {P : Finset ℕ} (fam : Family P 557) : False := by
  have h557 := fam.supplier
  exact fam.square h557 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_563 {P : Finset ℕ} (fam : Family P 563) : False := by
  have h563 := fam.supplier
  have h47 : 47 ∈ P := fam.child h563 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 47 ≠ 563) (fam.supplier_only 47 h47 (by decide))

private theorem case_569 {P : Finset ℕ} (fam : Family P 569) : Viable (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) := by
  have h569 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h569 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h569 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h157,h313,h569⟩

private theorem case_587 {P : Finset ℕ} (fam : Family P 587) : False := by
  have h587 := fam.supplier
  exact fam.square h587 (c:=7) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_593 {P : Finset ℕ} (fam : Family P 593) : False := by
  have h593 := fam.supplier
  exact fam.square h593 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_599 {P : Finset ℕ} (fam : Family P 599) : Viable (fiveCfg [3,79,157,313,599]) (fiveRoot [3,79,157,313,599] [599] 0) := by
  have h599 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h599 (by decide) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h79,h157,h313,h599⟩

private theorem case_617 {P : Finset ℕ} (fam : Family P 617) : Viable (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) := by
  have h617 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h617 (by decide) (by decide) (by decide) (by decide)
  have h103 : 103 ∈ P := fam.child h617 (by norm_num) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h103 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h103,h157,h313,h617⟩

private theorem case_641 {P : Finset ℕ} (fam : Family P 641) : False := by
  have h641 := fam.supplier
  have h107 : 107 ∈ P := fam.child h641 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 107 ≠ 641) (fam.supplier_only 107 h107 (by decide))

private theorem case_647 {P : Finset ℕ} (fam : Family P 647) : False := by
  have h647 := fam.supplier
  exact fam.square h647 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_653 {P : Finset ℕ} (fam : Family P 653) : False := by
  have h653 := fam.supplier
  have h109 : 109 ∈ P := fam.child h653 (by norm_num) (by decide) (by decide) (by decide)
  have h11 : 11 ∈ P := fam.child h109 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 653) (fam.supplier_only 11 h11 (by decide))

private theorem case_659 {P : Finset ℕ} (fam : Family P 659) : False := by
  have h659 := fam.supplier
  have h11 : 11 ∈ P := fam.child h659 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 659) (fam.supplier_only 11 h11 (by decide))

private theorem case_677 {P : Finset ℕ} (fam : Family P 677) : False := by
  have h677 := fam.supplier
  have h113 : 113 ∈ P := fam.child h677 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 113 ≠ 677) (fam.supplier_only 113 h113 (by decide))

private theorem case_683 {P : Finset ℕ} (fam : Family P 683) : False := by
  have h683 := fam.supplier
  exact fam.square h683 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_701 {P : Finset ℕ} (fam : Family P 701) : False := by
  have h701 := fam.supplier
  exact fam.square h701 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_719 {P : Finset ℕ} (fam : Family P 719) : False := by
  have h719 := fam.supplier
  exact fam.square h719 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_743 {P : Finset ℕ} (fam : Family P 743) : Viable (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) := by
  have h743 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h743 (by decide) (by decide) (by decide) (by decide)
  have h31 : 31 ∈ P := fam.child h743 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h31,h79,h157,h313,h743⟩

set_option maxRecDepth 4096 in
private theorem suppliers : ∀ i : Fin 759, i.val.Prime → i.val ≠ 2 → i.val ≠ 5 →
    3 ∣ i.val+1 → i.val ∈ ([11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263,269,281,293,311,317,347,353,359,383,389,401,419,431,443,449,461,467,479,491,503,509,521,557,563,569,587,593,599,617,641,647,653,659,677,683,701,719,743] : List ℕ) := by decide +kernel

theorem supplier_pair_of_family {q : ℕ} {P : Finset ℕ} (fam : Family P q)
    (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h3 : 3 ∣ q+1) (h758 : q ≤ 758) : q=11 ∨ q=23 := by
  by_contra hn
  have hs := suppliers ⟨q,by omega⟩ hq h2 h5 h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hn (Or.inl rfl)
  · exact case_17 fam
  · exact hn (Or.inr rfl)
  · exact FiveLarge.Packed.closed_29 (case_29 fam)
  · exact FiveLarge.Packed.closed_41 (case_41 fam)
  · exact FiveLarge.Packed.closed_47 (case_47 fam)
  · exact case_53 fam
  · exact FiveLarge.Packed.closed_59 (case_59 fam)
  · exact case_71 fam
  · exact FiveLarge.Packed.closed_83 (case_83 fam)
  · exact case_89 fam
  · exact case_101 fam
  · exact case_107 fam
  · exact FiveLarge.Packed.closed_113 (case_113 fam)
  · exact case_131 fam
  · exact case_137 fam
  · exact FiveLarge.Packed.closed_149 (case_149 fam)
  · exact FiveLarge.Packed.closed_167 (case_167 fam)
  · exact case_173 fam
  · exact case_179 fam
  · exact FiveLarge.Packed.closed_191 (case_191 fam)
  · exact case_197 fam
  · exact FiveLarge.Packed.closed_227 (case_227 fam)
  · exact case_233 fam
  · exact FiveLarge.Packed.closed_239 (case_239 fam)
  · exact case_251 fam
  · exact case_257 fam
  · exact case_263 fam
  · exact case_269 fam
  · exact case_281 fam
  · exact case_293 fam
  · exact FiveLarge.Packed.closed_311 (case_311 fam)
  · exact case_317 fam
  · exact case_347 fam
  · exact case_353 fam
  · exact case_359 fam
  · exact FiveLarge.Packed.closed_383 (case_383 fam)
  · exact FiveLarge.Packed.closed_389 (case_389 fam)
  · exact case_401 fam
  · exact FiveLarge.Packed.closed_419 (case_419 fam)
  · exact case_431 fam
  · exact FiveLarge.Packed.closed_443 (case_443 fam)
  · exact case_449 fam
  · exact case_461 fam
  · exact case_467 fam
  · exact FiveLarge.Packed.closed_479 (case_479 fam)
  · exact case_491 fam
  · exact case_503 fam
  · exact case_509 fam
  · exact case_521 fam
  · exact case_557 fam
  · exact case_563 fam
  · exact FiveLarge.Packed.closed_569 (case_569 fam)
  · exact case_587 fam
  · exact case_593 fam
  · exact FiveLarge.Packed.closed_599 (case_599 fam)
  · exact FiveLarge.Packed.closed_617 (case_617 fam)
  · exact case_641 fam
  · exact case_647 fam
  · exact case_653 fam
  · exact case_659 fam
  · exact case_677 fam
  · exact case_683 fam
  · exact case_701 fam
  · exact case_719 fam
  · exact FiveLarge.Packed.closed_743 (case_743 fam)

end FiveBridge

namespace FiveBridge
open Finset FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- Every 625-family number with large 2-adic exponent has only 11 or 23
as a prime supplier of 3. -/
theorem large_supplier_pair {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : n.factorization 5=4)
    (ha : 128 ≤ padicValNat 2 n) (hq : q.Prime) (hqn : q ∣ n)
    (h2 : q ≠ 2) (h5' : q ≠ 5) (h3 : 3 ∣ q+1) : q=11 ∨ q=23 := by
  obtain ⟨hP,h5,E⟩ := setup h hS
  rw [he] at E
  have hEven := five_four_two_adic_even h hS he
  obtain ⟨_,_,_,_,_,_,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,_⟩ :=
    H2_two_adic_classes h (by decide : Nat.Prime 5) le_rfl (by decide) hS
  have k6 := c6 (by decide)
  have k7 := c7 (by decide) (by decide) (by decide)
  have k15 := c15 (by decide)
  have h4 : padicValNat 2 n % 4 = 2 := by
    by_contra hn
    apply FixedSupplierHigh.high_impossible hP h5 E (by omega)
    have ev := Nat.even_iff.mp hEven
    have c : 4 ∣ padicValNat 2 n := by omega
    have split_div {m d : ℕ} (hd : 0 < d) (h : d ∣ m) (hn : m % (2*d) ≠ d) : 2*d ∣ m := by
      obtain ⟨k,rfl⟩ := h
      rcases Nat.even_or_odd' k with ⟨t,rfl|rfl⟩
      · exact ⟨t,by ring⟩
      · have hmul : d*(2*t+1)=(2*d)*t+d := by ring
        rw [hmul,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : d<2*d)] at hn
        contradiction
    have d3 := split_div (d := 4) (by decide) c k6
    have d4 := split_div (d := 8) (by decide) d3 k7
    have d5 := split_div (d := 16) (by decide) d4 c8
    have d6 := split_div (d := 32) (by decide) d5 c9
    have d7 := split_div (d := 64) (by decide) d6 c10
    have d8 := split_div (d := 128) (by decide) d7 c11
    have d9 := split_div (d := 256) (by decide) d8 c12
    have d10 := split_div (d := 512) (by decide) d9 c13
    have d11 := split_div (d := 1024) (by decide) d10 c14
    have d12 := split_div (d := 2048) (by decide) d11 k15
    exact split_div (d := 4096) (by decide) d12 c16
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ)) := by
    simpa only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton] using
      And.intro (And.intro h2 (Nat.mem_primeFactors.mpr ⟨hq,hqn,h.2.ne'⟩)) h5'
  exact supplier_pair_of_family (family hP h5 hqP h3 E ha h4) hq h2 h5' h3
    (FiveFourSupplier.supplier_le hP h5 E (by omega) hqP h3)

end FiveBridge


namespace FiveBridge

/-- An exponent bound in the large 625 family restricted to one prime divisor. -/
def fixedDivisorBound (q : ℕ) : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) → n.factorization 5=4 →
    128 ≤ padicValNat 2 n → q ∣ n → padicValNat 2 n ≤ A

/-- The only outstanding fixed-supplier exponent bounds are at 11 and 23. -/
theorem fixed_supplier_from_11_and_23 : fixedDivisorBound 11 → fixedDivisorBound 23 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ q hq h2 h5 h3
  refine ⟨max A B, ?_⟩
  intro n hn hs he _ ha _ hd
  rcases large_supplier_pair hn hs he ha hq hd h2 h5 h3 with rfl | rfl
  · exact (hA n hn hs he ha hd).trans (le_max_left A B)
  · exact (hB n hn hs he ha hd).trans (le_max_right A B)

end FiveBridge
