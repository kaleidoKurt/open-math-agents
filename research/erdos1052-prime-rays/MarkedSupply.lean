import MersenneSupplyCount

/-! # Balance of any marked family of primes that are 7 modulo 8

Each occurrence of a marked prime on the left comes from the odd core's
unitary divisor sum or a simple prime's successor. The binary seed supplies
none, by the quadratic-residue exclusion in MersenneSupplyCount. -/
namespace MarkedSupply

variable (f : ℕ → Prop) [DecidablePred f]

/-- Number of prime factors satisfying f, counted with multiplicity. -/
def weight (n : ℕ) := n.primeFactorsList.countP fun p => decide (f p)

private theorem mul_weight {x y : ℕ} (hx : x≠0) (hy : y≠0) :
    weight f (x*y)=weight f x+weight f y := by
  unfold weight
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,List.countP_eq_length_filter]
  rw [((Nat.perm_primeFactorsList_mul hx hy).filter _).length_eq,List.filter_append,List.length_append]

theorem prod_weight (S : Finset ℕ) (g : ℕ→ℕ) (pos : ∀q∈S,0<g q) :
    weight f (∏q∈S,g q)=∑q∈S,weight f (g q) := by
  induction S using Finset.induction_on with
  | empty => simp [weight]
  | @insert p s out ih =>
    rw [Finset.prod_insert out,Finset.sum_insert out,mul_weight f (pos p (by simp)).ne'
      (Finset.prod_pos (fun q hq => pos q (Finset.mem_insert_of_mem hq))).ne',
      ih (fun q hq => pos q (Finset.mem_insert_of_mem hq))]

-- Core factorization from ubuwaits’s registered R2.H2.R3, private there.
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

/-- The number of marked simple primes equals the total marked demand of the
core and shifts, adjusted by the marked factors already present in the core. -/
theorem balance_identity (mark : ∀ p, p.Prime → f p → p%8=7)
    {a c : ℕ} {S : Finset ℕ} (ha : 0<a) (hc : Odd c) (hp : ∀q∈S,q.Prime)
    (bal : MersenneSupplyCount.sigma (2^a*c)*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q)) :
    (S.filter f).card + weight f c =
      weight f (MersenneSupplyCount.sigma c) + ∑q∈S,weight f (1+q) := by
  have bin : weight f (2^a+1)=0 := by
    apply List.countP_eq_zero.mpr
    intro p mem
    simp only [decide_eq_true_eq]
    intro yes
    have prime := Nat.prime_of_mem_primeFactorsList mem
    exact MersenneSupplyCount.no_binary_seed prime (mark p prime yes) (Nat.dvd_of_mem_primeFactorsList mem)
  have no2 : ¬ f 2 := fun h => (by decide : ¬2%8=7) (mark 2 Nat.prime_two h)
  have twoPow (k : ℕ) : weight f (2^k)=0 := by
    rw [weight,Nat.prime_two.primeFactorsList_pow,List.countP_replicate]
    simp [no2]
  have split : MersenneSupplyCount.sigma (2^a*c)=(2^a+1)*MersenneSupplyCount.sigma c :=
    sigma_power_two_times ha hc hc.pos.ne'
  have spos : 0<MersenneSupplyCount.sigma c :=
    Finset.prod_pos (fun p _ => by have := Nat.zero_le (p^c.factorization p);omega)
  have den : 0<∏q∈S,q := Finset.prod_pos (fun q h => (hp q h).pos)
  have num : 0<∏q∈S,(1+q) := Finset.prod_pos (fun _ _ => by omega)
  have h := congrArg (weight f) bal
  rw [split,mul_weight f (Nat.mul_pos (by positivity) spos).ne' num.ne',
    mul_weight f (by positivity) spos.ne',bin,zero_add,
    mul_weight f (by have := hc.pos;positivity) den.ne',mul_weight f (by decide) (by have := hc.pos;positivity),
    mul_weight f (by positivity) hc.pos.ne',twoPow,
    show weight f 2=0 by simpa using twoPow 1,zero_add,zero_add] at h
  rw [prod_weight f S _ (fun _ _ => by omega),prod_weight f S _ (fun q hq => (hp q hq).pos)] at h
  have terms : (∑q∈S,weight f q)=(S.filter f).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro q hq
    rw [weight,Nat.primeFactorsList_prime (hp q hq)]
    by_cases t : f q <;> simp [t]
  rw [terms] at h
  omega

#print axioms balance_identity
#print axioms prod_weight
end MarkedSupply
