import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! A weighted supplier form of ubuwaits's registered Mersenne-terminal bound.
Additivity counts simultaneous demands at a supplier. The fixed term records
the unitary divisor sum of the odd core, using adammcarter's product formula. -/
namespace MersenneSupplyCount

def terminal (p : ℕ) : Prop := 3<p ∧ ordCompl[2] (1+p)=1
instance (p : ℕ) : Decidable (terminal p) := by unfold terminal; infer_instance

/-- Number of prime factors of the argument, with multiplicity, that are Mersenne primes above 3. -/
def weight (n : ℕ) := n.primeFactorsList.countP (fun p => decide (terminal p))

def sigma (n : ℕ) := ∏p∈n.primeFactors,(1+p^n.factorization p)

private theorem mul_weight {x y : ℕ} (hx : x≠0) (hy : y≠0) :
    weight (x*y)=weight x+weight y := by
  unfold weight
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,List.countP_eq_length_filter]
  rw [((Nat.perm_primeFactorsList_mul hx hy).filter _).length_eq,List.filter_append,List.length_append]

private theorem prod_weight (S : Finset ℕ) (f : ℕ→ℕ) (pos : ∀q∈S,0<f q) :
    weight (∏q∈S,f q)=∑q∈S,weight (f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weight]
  | @insert p s out ih =>
    rw [Finset.prod_insert out,Finset.sum_insert out,mul_weight (pos p (by simp)).ne'
      (Finset.prod_pos (fun q hq => pos q (Finset.mem_insert_of_mem hq))).ne',
      ih (fun q hq => pos q (Finset.mem_insert_of_mem hq))]

theorem no_binary_seed {p a : ℕ} (prime : p.Prime) (mod8 : p%8=7) : ¬p∣2^a+1 := by
  let : Fact p.Prime := ⟨prime⟩
  have sq := ((ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inr mod8)).pow a
  intro d
  have h := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr d
  push_cast at h
  have neg : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left h
  rw [neg] at sq
  exact (ZMod.exists_sq_eq_neg_one_iff.mp sq) (by omega)

private theorem mod8_of_terminal {p : ℕ} (h : terminal p) : p%8=7 := by
  have pow := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  rw [h.2,mul_one] at pow
  change 2^((1+p).factorization 2)=1+p at pow
  let k := (1+p).factorization 2
  change 2^k=1+p at pow
  have k3 : 3 ≤ k := by
    by_contra! low
    have large := h.1
    interval_cases k <;> norm_num at pow <;> omega
  have dvd := Nat.pow_dvd_pow 2 k3
  rw [pow] at dvd
  change 8∣1+p at dvd
  omega

private theorem bin_weight (a : ℕ) : weight (2^a+1)=0 := by
  apply List.countP_eq_zero.mpr
  intro p mem
  simp only [decide_eq_true_eq]
  intro term
  exact no_binary_seed (Nat.prime_of_mem_primeFactorsList mem) (mod8_of_terminal term)
    (Nat.dvd_of_mem_primeFactorsList mem)

/-- A power of two contains no shifted Mersenne-prime demand. -/
theorem weight_two_pow (a : ℕ) : weight (2^a)=0 := by
  rw [weight,Nat.prime_two.primeFactorsList_pow,List.countP_replicate]
  simp [terminal]

-- The core separation is the registered lemma (private in its original module).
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

/-- The shift count differs from the Mersenne-terminal count by a constant depending only on c. -/
theorem balance_identity {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hp : ∀q∈S,q.Prime)
    (bal : sigma (2^a*c)*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q)) :
    (S.filter terminal).card + weight c = weight (sigma c) + ∑q∈S,weight (1+q) := by
  classical
  have split : sigma (2^a*c)=(2^a+1)*sigma c := sigma_power_two_times ha hc hc.pos.ne'
  have spos : 0<sigma c := Finset.prod_pos (fun p _ => by have := Nat.zero_le (p^c.factorization p);omega)
  have den : 0<∏q∈S,q := Finset.prod_pos (fun q h => (hp q h).pos)
  have num : 0<∏q∈S,(1+q) := Finset.prod_pos (fun _ _ => by omega)
  have h := congrArg weight bal
  rw [split,mul_weight (Nat.mul_pos (by positivity) spos).ne' num.ne',
    mul_weight (by positivity) spos.ne',bin_weight,zero_add,
    mul_weight (by have := hc.pos;positivity) den.ne',mul_weight (by decide) (by have := hc.pos;positivity),
    mul_weight (by positivity) hc.pos.ne',weight_two_pow,
    show weight 2=0 by simpa using weight_two_pow 1,zero_add,zero_add] at h
  rw [prod_weight S _ (fun _ _ => by omega),prod_weight S _ (fun q hq => (hp q hq).pos)] at h
  have terms : (∑q∈S,weight q)=(S.filter terminal).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro q hq
    rw [weight,Nat.primeFactorsList_prime (hp q hq)]
    by_cases t : terminal q <;> simp [t]
  rw [terms] at h
  omega

/-- The aggregate depends on the factorization of each successor q+1, independently
of which Mersenne prime factors are listed in S. -/
def SupplierBound : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := sigma b
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏p∈S,(1+p))=(2*b)*(∏p∈S,p) →
      (∑q∈S,weight (1+q)) ≤ K

/-- The original registered condition includes 3, the sole omitted terminal. -/
theorem registered_iff : OMA.R_Erdos1052_erdos_1052_R2_H2_R3.H1 ↔ SupplierBound := by
  classical
  constructor
  · intro given c hc power
    obtain ⟨K,bound⟩ := given c hc power
    refine ⟨K+weight c,?_⟩
    intro a S
    dsimp only
    intro ha card sub pr bal
    have h := balance_identity (by omega : 0<a) hc (fun q hq => (pr q hq).1) bal
    have old := bound a S ha card sub pr bal
    have le : (S.filter terminal).card ≤ (S.filter (fun q => ordCompl[2] (1+q)=1)).card :=
      Finset.card_le_card (fun q hq => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2.2⟩)
    omega
  · intro given c hc power
    obtain ⟨K,bound⟩ := given c hc power
    refine ⟨K+weight (sigma c)+1,?_⟩
    intro a S
    dsimp only
    intro ha card sub pr bal
    have h := balance_identity (by omega : 0<a) hc (fun q hq => (pr q hq).1) bal
    have old := bound a S ha card sub pr bal
    have incl : S.filter (fun q => ordCompl[2] (1+q)=1) ⊆ insert 3 (S.filter terminal) := by
      intro q hq
      obtain ⟨qs,shift⟩ := Finset.mem_filter.mp hq
      have lo := (Finset.mem_Icc.mp (sub qs)).1
      by_cases three : q=3
      · simp [three]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨qs,by exact ⟨by omega,shift⟩⟩)
    have le := (Finset.card_le_card incl).trans (Finset.card_insert_le 3 (S.filter terminal))
    omega

/-- A binary root may supply two Mersenne terminals in one shift. -/
theorem collision : Nat.Prime 433 ∧ 433∣2^36+1 ∧ 433+1=2*7*31 ∧
    terminal 7 ∧ terminal 31 ∧ weight (1+433)=2 := by decide +kernel

#print axioms registered_iff
#print axioms balance_identity
#print axioms collision
end MersenneSupplyCount
