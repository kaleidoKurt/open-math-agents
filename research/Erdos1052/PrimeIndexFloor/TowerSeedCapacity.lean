import TowerSeedResidues

/-! After cancelling every binary divisor, each odd prime other than 3
has at most one occurrence across all successors. This also limits the
greatest common divisor of two binary-prime successors. -/
namespace OMA.ElevenSeedClasses
open Finset ElevenUnitaryWitness

theorem source_balance {q : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (bal : Balance (8*q) T) :
    2^21*(∏p∈T,(p+1))=2^(8*q+1)*(3^5*19)*(∏p∈T \ seeds (8*q) T,p) := by
  let Q:=seeds (8*q) T
  have seed:=seed_form pr large sup bal
  rw [show (256:ℕ)^q=(2:ℕ)^(8*q) by rw [pow_mul];rfl] at seed
  have sub : Q⊆T := filter_subset _ _
  have whole : (∏p∈T,p)=(∏p∈T \ Q,p)*(∏p∈Q,p) := (prod_sdiff (f:=id) sub).symm
  have pos : 0<257*(∏p∈Q,p) := Nat.mul_pos (by decide)
    (prod_pos (fun p hp=>(sup p (sub hp)).1.pos))
  apply Nat.eq_of_mul_eq_mul_left pos
  change (2^(8*q)+1)*2^21*(∏p∈T,(p+1))=2^(8*q+1)*(3^5*257*19)*(∏p∈T,p) at bal
  rw [seed,whole] at bal
  change (257*(∏p∈Q,p))*(2^21*(∏p∈T,(p+1)))=
    (257*(∏p∈Q,p))*(2^(8*q+1)*(3^5*19)*(∏p∈T \ Q,p))
  change (257*(∏p∈Q,p))*2^21*(∏p∈T,(p+1))=
    2^(8*q+1)*(3^5*257*19)*((∏p∈T \ Q,p)*(∏p∈Q,p)) at bal
  nlinarith only [bal]

theorem odd_slots {q r : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (bal : Balance (8*q) T) (rp : r.Prime) (odd : r≠2) :
    (∑p∈T,(p+1).factorization r)=(if r=3 then 5 else 0)+(if r=19 then 1 else 0)+
      (if r∈T \ seeds (8*q) T then 1 else 0) := by
  let U:=T \ seeds (8*q) T
  have orig:=source_balance pr large sup bal
  have ind : (∏p∈U,p).factorization r=if r∈U then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p (h:p∈U)=>(sup p (mem_sdiff.mp h).1).1.ne_zero)]
    calc (∑p∈U,p.factorization r) = ∑p∈U,if p=r then 1 else 0 := by
           apply sum_congr rfl
           intro p hp
           rw [(sup p (mem_sdiff.mp hp).1).1.factorization,Finsupp.single_apply]
         _ = _ := by simp
  have powers (t : ℕ) : (2^t).factorization r=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h=>odd
      ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h)))
  have coeff : (3^5*19:ℕ).factorization r=(if r=3 then 5 else 0)+(if r=19 then 1 else 0) := by
    rw [Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply,
      Nat.prime_three.factorization_pow,(by decide : Nat.Prime 19).factorization,
      Finsupp.single_apply,Finsupp.single_apply]
    simp only [eq_comm]
  change 2^21*(∏p∈T,(p+1))=2^(8*q+1)*(3^5*19)*(∏p∈U,p) at orig
  have val:=congrArg (fun n : ℕ=>n.factorization r) orig
  rw [Nat.factorization_mul (by decide) (prod_ne_zero_iff.mpr (fun p _=>show p+1≠0 by omega)),
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr (fun p (h:p∈U)=>(sup p (mem_sdiff.mp h).1).1.ne_zero)),
      Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
      powers,powers,ind,coeff,Nat.factorization_prod_apply (fun p _=>show p+1≠0 by omega)] at val
  simpa only [zero_add] using val

theorem seed_successor_gcd {q u v : ℕ} {T : Finset ℕ} (pr : q.Prime) (large : 53≤q)
    (sup : Support T) (bal : Balance (8*q) T) (hu : u∈seeds (8*q) T)
    (hv : v∈seeds (8*q) T) (ne : u≠v) : Nat.gcd (u+1) (v+1)∣18 := by
  have mu:=(mem_filter.mp hu).1
  have mv:=(mem_filter.mp hv).1
  have sub : ({u,v}:Finset ℕ)⊆T := by simp [insert_subset_iff,mu,mv]
  apply (Nat.factorization_prime_le_iff_dvd (by simp) (by decide)).mp
  intro r rp
  rw [Nat.factorization_gcd (by omega) (by omega),Finsupp.inf_apply]
  change min ((u+1).factorization r) ((v+1).factorization r)≤(18:ℕ).factorization r
  by_cases two : r=2
  · subst r
    have four : 4∣u-1 := dvd_trans (by exact (by decide : 4∣32).mul_right q) (seed_order pr large sup hu)
    have positive:=(sup u mu).1.two_le
    have excluded : ¬4∣u+1 := by omega
    have small : (u+1).factorization 2<2 := by
      by_contra! h
      exact excluded ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+1≠0)).mpr h)
    rw [show (18:ℕ).factorization 2=1 by decide +kernel]
    exact (min_le_left _ _).trans (Nat.le_of_lt_succ small)
  have h:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ=>(p+1).factorization r) sub
      (fun _ _ _=>Nat.zero_le _)
  simp only [sum_insert (by simpa using ne : u∉({v}:Finset ℕ)),sum_singleton] at h
  rw [odd_slots pr large sup bal rp two] at h
  have outside (x : ℕ) (hx : x∈ElevenTowerMass.exclusions) : x∉T \ seeds (8*q) T :=
    fun hxT=>(sup x (mem_sdiff.mp hxT).1).2.2 hx
  by_cases three : r=3
  · subst r
    simp [outside 3 (by decide)] at h
    have k : (18:ℕ).factorization 3=2 := by decide +kernel
    rw [k];omega
  by_cases nineteen : r=19
  · subst r
    simp [outside 19 (by decide)] at h
    omega
  · simp only [if_neg three,if_neg nineteen] at h
    split at h <;> omega
end OMA.ElevenSeedClasses
#print axioms OMA.ElevenSeedClasses.seed_product_mod
#print axioms OMA.ElevenSeedClasses.distinct_binary_primes
#print axioms OMA.ElevenSeedClasses.source_balance
#print axioms OMA.ElevenSeedClasses.odd_slots
#print axioms OMA.ElevenSeedClasses.seed_successor_gcd
