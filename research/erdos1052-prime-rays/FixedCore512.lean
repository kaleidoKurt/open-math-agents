import FixedCoreEquivalence

/-! # A 512-divisibility criterion at fixed odd powerful core

This is a four-step extension of ubuwaits's registered fixed-core path
criterion (Erdos1052.erdos_1052.R2.H2.R3). The only path assumption
is well-foundedness of the four multipliers 2, 8, 32 and 128 above 5.
The two remaining uniform bounds count simple Mersenne primes and primes
q in the completion whose shifted odd part is another simple prime and
whose shift q+1 is divisible by 512.

The registered marked set controls small vertices, vertices with
3 dividing their shifted odd part, and their immediate predecessors under
the demand map. Both endpoints of every remaining pure shift are 1 mod 3.
This forces its exponent of 2 to be odd. The reciprocal tail, injectivity,
demand bounds and disjoint-interval argument are ubuwaits's original
lemmas. The completion converse and the earlier three-step criterion
supply the necessary direction of the equivalences below. -/

namespace FixedCore512
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 hiding main
open ArithmeticFunction

/-- Orientation is from a new, larger prime q to its smaller predecessor r. -/
abbrev PrimeStep (q r : ℕ) := r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧
  (q+1=2*r ∨ q+1=8*r ∨ q+1=32*r ∨ q+1=128*r)


/-- Count pure shifts divisible by 512. -/
def LongShiftCount : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 512∣1+q)).card ≤ K

/-- The congruences of both endpoints, established after bounded marking,
force odd exponent independently of any upper bound on the shift. -/
theorem odd_shift {q r j : ℕ} (q₃ : q%3=1) (r₃ : r%3=1) (eq : q+1=2^j*r) :
    Odd j := by
  apply Nat.odd_iff.mpr
  by_contra! h
  have twice : j=2*(j/2) := by omega
  have pow : (2:ℕ)^j ≡ 1 [MOD 3] := by
    calc 2^j = (2^2)^(j/2) := by rw [←pow_mul,←twice]
         _ ≡ 1^(j/2) [MOD 3] := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow _
         _ = 1 := one_pow _
  have together := pow.mul (show r ≡ 1 [MOD 3] from r₃)
  rw [←eq] at together
  change (q+1)%3=1 at together
  omega

private theorem finite_cover (wf : WellFounded PrimeStep) (m : ℕ) :
    ∃ F : Finset ℕ, (∀ p ≤ m, p ∈ F) ∧ ∀ r ∈ F, ∀ q : ℕ,
      r.Prime → 5<r → q.Prime → 5<q → (q+1=2*r ∨ q+1=8*r ∨ q+1=32*r ∨ q+1=128*r) → q∈F := by
  classical
  let R (r q : ℕ) := r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧ (q+1=2*r ∨ q+1=8*r ∨ q+1=32*r ∨ q+1=128*r)
  have finiteFrom (r : ℕ) : {q | Relation.ReflTransGen R r q}.Finite := by
    induction r using wf.induction with
    | h r ih =>
      let next := {q | R r q}
      have hn : next.Finite := (Set.finite_le_nat (128*r)).subset fun q hq => by
        change q≤128*r
        rcases hq.2.2.2.2 with h | h | h | h <;> omega
      apply ((Set.finite_singleton r).union (hn.biUnion fun q hq => ih q hq)).subset
      intro q hq
      rcases hq.cases_head with rfl | ⟨k,hk,hq⟩
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k,hk,hq⟩)
  let reachable := ⋃ r ∈ Set.Iic m, {q | Relation.ReflTransGen R r q}
  have hfin : reachable.Finite := (Set.finite_Iic m).biUnion (fun r _ => finiteFrom r)
  refine ⟨hfin.toFinset, fun r hr => hfin.mem_toFinset.mpr ?_, ?_⟩
  · exact Set.mem_iUnion₂.mpr ⟨r,hr,.refl⟩
  · intro r hr q hrp h5 hqp hq5 hstep
    obtain ⟨k,hk,path⟩ := Set.mem_iUnion₂.mp (hfin.mem_toFinset.mp hr)
    exact hfin.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨k,hk,path.tail ⟨hrp,h5,hqp,hq5,hstep⟩⟩)

private theorem force_mark (wf : WellFounded PrimeStep) (K M : ℕ) (C : ℚ) (hC : 0<C) :
    ∃ L A : ℕ, M ≤ L ∧ ∀ (a : ℕ) (S E : Finset ℕ) (d : ℕ → ℕ),
      E ⊆ S → E.card ≤ K →
      (∀ q ∈ S\E, d q ∈ S ∧ (d q).Prime ∧ 5<d q ∧ q.Prime ∧ 5<q ∧
        (q+1=2*d q ∨ q+1=8*d q ∨ q+1=32*d q ∨ q+1=128*d q)) →
      Set.InjOn d (↑(S\E) : Set ℕ) →
      (∏ q ∈ S, (q:ℚ)/(q+1)) = C*(1+1/(2:ℚ)^a) →
      A < a → ∃ q ∈ E, M<q ∧ q≤L := by
  classical
  obtain ⟨F,hF,closed⟩ := finite_cover wf M
  let Q (s : Finset ℕ) : ℚ := ∏ q ∈ s, (q:ℚ)/(q+1)
  let distance (s : Finset ℕ) : ℚ := if C<Q s then Q s-C else 1
  have hne : F.powerset.Nonempty := ⟨∅,by simp⟩
  let g := F.powerset.inf' hne distance
  have hg : 0<g := (Finset.lt_inf'_iff hne).mpr fun T _ => by
    dsimp only [distance]; split_ifs with h <;> linarith
  obtain ⟨X,hX⟩ := exists_nat_gt (4*((K:ℚ)+1)/g)
  have hXq : 0<(X:ℚ) := lt_trans (by positivity) hX
  have hXn : 0<X := by exact_mod_cast hXq
  obtain ⟨A,hAn⟩ := exists_nat_gt (4*C/g)
  have hA : 4*C/g < (2:ℚ)^A := hAn.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=A)))
  let L := max M (2*X+1)
  refine ⟨L,A,le_max_left ..,?_⟩
  intro a S E d hE hK hr hinj hbal ha
  by_contra! none
  have inside (q : ℕ) (hq : q∈S) (hl : q≤L) : q∈F := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases he : q∈E
      · exact hF q (by by_contra! hx; have := none q he hx; omega)
      · obtain ⟨hd,hp,h5,hqp,hq5,step⟩ := hr q (Finset.mem_sdiff.mpr ⟨hq,he⟩)
        have hlt : d q<q := by rcases step with h | h | h | h <;> omega
        exact closed (d q) (ih _ hlt hd (hlt.le.trans hl)) q hp h5 hqp hq5 step
  let T := S ∩ F
  have hT : T⊆S := Finset.inter_subset_left
  have hTF : T⊆F := Finset.inter_subset_right
  obtain ⟨mono,loss⟩ := inverse_product_gap hT
  change 0 ≤ Q T-Q S at mono
  change Q T-Q S ≤ _ at loss
  change Q S = _ at hbal
  have powpos : (0:ℚ)<2^a := by positivity
  have hCT : C<Q T := by
    rw [hbal] at mono
    nlinarith [div_pos hC powpos,show C*(1+1/(2:ℚ)^a)=C+C/2^a by ring]
  have hdist := Finset.inf'_le distance (Finset.mem_powerset.mpr hTF)
  change g ≤ distance T at hdist
  rw [show distance T=Q T-C by simp [distance,hCT]] at hdist
  have hrest : S\T ⊆ S.filter (fun q => 2*X+1<q) := by
    intro q hq
    obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hq
    refine Finset.mem_filter.mpr ⟨hs,?_⟩
    by_contra! small
    exact ht (Finset.mem_inter.mpr ⟨hs,inside q hs (small.trans (le_max_right ..))⟩)
  have htail : ∑ q ∈ S\T, (1:ℚ)/(q+1) ≤ 2*E.card/X := calc
    _ ≤ ∑ q ∈ S\T, (1:ℚ)/q := Finset.sum_le_sum fun q hq => by
      have hlarge := (Finset.mem_filter.mp (hrest hq)).2
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<q by omega)) (by linarith)
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg hrest (fun q _ _ => by positivity)).trans
      (tail_sum hE (fun q hq => ⟨(hr q hq).1, by
        have h := (hr q hq).2.2.2.2.2
        rcases h with h | h | h | h <;> omega⟩) hinj X hXn)
  have hx := (div_lt_iff₀ hg).mp hX
  have hcap : (2:ℚ)*E.card/X < g/2 := by
    apply (div_lt_iff₀ hXq).mpr
    have hk : (E.card:ℚ)≤K := by exact_mod_cast hK
    nlinarith
  have hpower := (div_lt_iff₀ hg).mp (hA.trans_le (pow_le_pow_right₀ (by norm_num) ha.le))
  have hsmall : C/(2:ℚ)^a < g/2 := by apply (div_lt_iff₀ powpos).mpr; nlinarith
  rw [hbal,show C*(1+1/(2:ℚ)^a)=C+C/2^a by ring] at loss
  linarith

private theorem mark_exceptional {c A B : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hout : ∀ q ∈ S, ¬q ∣ c)
    (balance : (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c * ∏ q ∈ S, q)
    (starts : (S.filter (fun q => ordCompl[2] (1+q)=1)).card ≤ A)
    (large : (S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 512 ∣ 1+q)).card ≤ B) :
    ∃ E : Finset ℕ, E⊆S ∧ E.card ≤ 2*cardFactors c+2*A+B+2*(c.factorization 3+7) ∧
      (∀ q ∈ S\E, let r := ordCompl[2] (1+q)
        r∈S ∧ r.Prime ∧ 5<r ∧ q.Prime ∧ 5<q ∧ (q+1=2*r ∨ q+1=8*r ∨ q+1=32*r ∨ q+1=128*r)) ∧
      Set.InjOn (fun q => ordCompl[2] (1+q)) (↑(S\E) : Set ℕ) := by
  classical
  let d (q : ℕ) := ordCompl[2] (1+q)
  have hd (q : ℕ) (_ : q∈S) : d q ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+q≠0)).ne'
  let N := S.filter (fun q => d q∉S)
  let O := S.filter (fun q => d q∈S ∧ 512∣1+q)
  let small := S.filter (·≤5)
  let third := S.filter (fun q => 3∣d q)
  let Z := small ∪ third
  let parents := S.filter (fun q => d q∈Z)
  let E := N ∪ O ∪ Z ∪ parents
  have hZ : Z⊆S := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have hE : E⊆S := Finset.union_subset (Finset.union_subset
    (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)) hZ) (Finset.filter_subset ..)
  have inj {q r : ℕ} (hq : q∈S) (hr : r∈S) (hm : d q∈S) (he : d q=d r) : q=r :=
    demand_inj hc hp hout hd balance hq hr hm he
  have hsmall : small.card ≤ 6 := by
    have sub : small ⊆ Finset.range 6 :=
      fun q hq => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; omega)
    simpa using Finset.card_le_card sub
  have hthree := demand_budget hc hp hd balance Nat.prime_three
  have hthird : third.card ≤ c.factorization 3+1 := by
    change third.card ≤ _ at hthree
    split_ifs at hthree <;> omega
  have zsize : Z.card ≤ c.factorization 3+7 := by
    have h := Finset.card_union_le small third
    change Z.card ≤ _ at h
    omega
  have hparents : parents.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn d (fun q hq => (Finset.mem_filter.mp hq).2)
    intro q hq r hr he
    exact inj (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1
      (hZ (Finset.mem_filter.mp hq).2) he
  have hN := nonordinary_demands hc hp hd balance
  change N.card ≤ _ at hN
  change (S.filter (fun q => d q=1)).card≤A at starts
  change O.card≤B at large
  have get {q : ℕ} (hq : q∈S\E) : q∈S ∧ d q∈S ∧ q∉Z ∧ d q∉Z ∧ ¬512∣1+q := by
    obtain ⟨hs,he⟩ := Finset.mem_sdiff.mp hq
    have he' : q∉N ∧ q∉O ∧ q∉Z ∧ q∉parents := by
      simpa only [E, Finset.mem_union, not_or, and_assoc] using he
    have hm : d q∈S := by by_contra h; exact he'.1 (Finset.mem_filter.mpr ⟨hs,h⟩)
    exact ⟨hs,hm,he'.2.2.1,fun h => he'.2.2.2 (Finset.mem_filter.mpr ⟨hs,h⟩),
      fun h => he'.2.1 (Finset.mem_filter.mpr ⟨hs,hm,h⟩)⟩
  have modthree {q : ℕ} (hq : q∈S) (hz : q∉Z) : 5<q ∧ q%3=1 := by
    have h5 : 5<q := by
      by_contra! h
      exact hz (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,h⟩))
    have h1 : ¬3 ∣ 1+q := fun h => hz (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hq,Nat.dvd_ordCompl_of_dvd_not_dvd h (by decide : ¬2 ∣ 3)⟩))
    have h0 : ¬3 ∣ q := fun h => by
      have he := ((hp q hq).dvd_iff_eq (by decide : 3≠1)).mp h
      omega
    exact ⟨h5,by omega⟩
  refine ⟨E,hE,?_,?_,?_⟩
  · have h1 := Finset.card_union_le N O
    have h2 := Finset.card_union_le (N∪O) Z
    have h3 := Finset.card_union_le (N∪O∪Z) parents
    change E.card ≤ _ at h3
    omega
  · intro q hq
    obtain ⟨hs,hm,hz,hrz,high⟩ := get hq
    obtain ⟨hq5,h3⟩ := modthree hs hz
    obtain ⟨hr5,hr3⟩ := modthree hm hrz
    refine ⟨hm,hp _ hm,hr5,hp q hs,hq5,?_⟩
    change q+1=2*d q ∨ q+1=8*d q ∨ q+1=32*d q ∨ q+1=128*d q
    let j := (1+q).factorization 2
    have hv : 2^j*d q = 1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
    have jpos : 0<j := Nat.prime_two.factorization_pos_of_dvd (by omega) (by
      rcases (hp q hs).eq_two_or_odd with h | h <;> omega)
    have odd := Nat.odd_iff.mp (odd_shift h3 hr3 (by simpa [Nat.add_comm] using hv.symm))
    have jsmall : j<9 := by
      by_contra! h
      apply high
      exact (Nat.pow_dvd_pow 2 h).trans (Nat.ordProj_dvd (1+q) 2)
    interval_cases j <;> norm_num at hv <;> omega
  · intro q hq r hr he
    exact inj (get hq).1 (get hr).1 (get hq).2.1 he

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private theorem inverse_balance {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, (q:ℚ)/(q+1)) =
      ((∏ p ∈ c.primeFactors, (1+p^c.factorization p) : ℕ):ℚ)/(2*c)*(1+1/(2:ℚ)^a) := by
  let σ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hcq : (0:ℚ)<c := by exact_mod_cast hc.pos
  have hq : (∏ q ∈ S, ((q:ℚ)+1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  rw [sigma_power_two_times ha hc hc.pos.ne'] at hbal
  change (2^a+1)*σ*(∏ q ∈ S, (1+q))=2*(2^a*c)*(∏ q ∈ S, q) at hbal
  have hv : ((2:ℚ)^a+1)*(σ:ℚ)*(∏ q ∈ S, ((q:ℚ)+1)) =
      2*(2^a*(c:ℚ))*(∏ q ∈ S, (q:ℚ)) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      Nat.cast_prod,add_comm (1:ℚ)] using congrArg (Nat.cast : ℕ → ℚ) hbal
  rw [Finset.prod_div_distrib]
  change _ = (σ:ℚ)/(2*c)*(1+1/(2:ℚ)^a)
  field_simp
  nlinarith

private theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm

theorem exponent_finiteness (wf : WellFounded PrimeStep) :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 → LongShiftCount → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  classical
  intro h₁ h₂ c hc powerful
  obtain ⟨A,starts⟩ := h₁ c hc powerful
  obtain ⟨B,large⟩ := h₂ c hc powerful
  let K := 2*ArithmeticFunction.cardFactors c+2*A+B+2*(c.factorization 3+7)
  let σ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let C : ℚ := σ/(2*c : ℚ)
  have hcq : (0:ℚ)<c := by exact_mod_cast hc.pos
  have hσ : 0<σ := Finset.prod_pos fun p _ => by omega
  have hC : 0<C := by dsimp [C]; positivity
  let d (q : ℕ) := ordCompl[2] (1+q)
  let P (a : ℕ) (E : Finset ℕ) := E.card≤K ∧ ∃ S : Finset ℕ, E⊆S ∧
    (∀ q ∈ S\E, d q∈S ∧ (d q).Prime ∧ 5<d q ∧ q.Prime ∧ 5<q ∧
      (q+1=2*d q ∨ q+1=8*d q ∨ q+1=32*d q ∨ q+1=128*d q)) ∧ Set.InjOn d (↑(S\E) : Set ℕ) ∧
    (∏ q ∈ S, (q:ℚ)/(q+1))=C*(1+1/(2:ℚ)^a)
  have fin := finite_of_mark_intervals (K:=K) P (fun _ _ h => h.1) (by
    intro M
    obtain ⟨L,W,hML,h⟩ := force_mark wf K M C hC
    refine ⟨L,W,hML,?_⟩
    rintro a E ⟨hk,S,hes,reg,inj,bal⟩ ha
    exact h a S E d hes hk reg inj bal ha)
  apply fin.subset
  rintro a ⟨ha,S,hs,hsub,hp,bal⟩
  have sa := starts a S ha hs hsub hp bal
  have sb := large a S ha hs hsub hp bal
  have hd := odd_demands_divide bal
  obtain ⟨E,hE,hK,hreg,hinj⟩ := mark_exceptional hc.pos.ne' (fun q hq => (hp q hq).1)
    (fun q hq h => (hp q hq).2 (dvd_mul_of_dvd_right h _)) hd sa sb
  exact ⟨E,hK,S,hE,hreg,hinj,inverse_balance (by omega) hc bal⟩

/-- The former exceptional class contains the whole 512-divisible class.
A shifted odd part belonging to S is prime, so it cannot be divisible by 4. -/
private theorem long_of_previous (bound : FixedCore128.LongShiftCount) : LongShiftCount := by
  intro c odd powerful
  obtain ⟨B,upper⟩ := bound c odd powerful
  refine ⟨B,?_⟩
  intro a S
  dsimp only
  intro ha four sub primes balance
  apply (Finset.card_le_card ?_).trans (upper a S ha four sub primes balance)
  intro q hq
  obtain ⟨qs,member,big⟩ := Finset.mem_filter.mp hq
  apply Finset.mem_filter.mpr
  refine ⟨qs,member,(by decide : 32∣512).trans big,?_⟩
  intro eq
  have fourDiv : 4∣ordCompl[2] (1+q) := by omega
  have twoDiv := (by decide : 2∣4).trans fourDiv
  have := ((primes _ member).1.dvd_iff_eq (by decide : 2≠1)).mp twoDiv
  omega

theorem fixed_core_iff (wf : WellFounded PrimeStep) :
    OMA.R_Erdos1052_erdos_1052_R2.H2 ↔
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ LongShiftCount := by
  constructor
  · intro finite
    obtain ⟨starts,long⟩ := FixedCoreEquivalence.fixed_core_iff.mp finite
    exact ⟨starts,long_of_previous long⟩
  · exact fun ⟨starts,long⟩ => exponent_finiteness wf starts long

theorem root_iff (wf : WellFounded PrimeStep) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    OMA.R_Erdos1052_erdos_1052_R2.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ∧ LongShiftCount := by
  constructor
  · intro finite
    obtain ⟨core,starts,long⟩ := FixedCoreEquivalence.root_iff.mp finite
    exact ⟨core,starts,long_of_previous long⟩
  · rintro ⟨core,counts⟩
    exact OMA.R_Erdos1052_erdos_1052_R2.main core ((fixed_core_iff wf).mpr counts)

end FixedCore512
