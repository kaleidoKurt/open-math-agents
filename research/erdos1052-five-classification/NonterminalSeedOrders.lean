import Mathlib

/-! For positive odd h with squarefree (25^h+1)/2, the orders of -25 at the
nonterminal prime divisors have least common multiple h. Every prime-power
divisor of h is the exact order of one such prime. For composite d dividing
h the same holds whenever d is at least four and its distinct prime factors
have reciprocal sum at most one half. See NonterminalOrders.lcm_orders,
prime_power_root and primitive_root below. The unitary-perfect branch of
Erdős 1052 supplies the squarefreeness assumption via its prime balance.
The balance was formalized by adammcarter and MacChan1203 and specialized
in https://github.com/lefttosolve2/open-math-agents/pull/54746.
Pinned Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. -/

/-! The product of distinct terminal prime roots of the odd seed divides a smaller
binary Mersenne number. The exponent bound for their complementary roots follows
from squarefreeness of the odd part of the seed. -/

namespace OddSeedLeaves

open scoped Classical

private theorem even_cost {p v : ℕ} (prime : p.Prime) (leaf : p+1=2*5^v) :
    Even v := by
  rcases Nat.even_or_odd v with h | ⟨k,h⟩
  · exact h
  have hmod : (2:ZMod 3)*5^v=1 := by
    rw [h,pow_succ,pow_mul]
    rw [show (5:ZMod 3)^2=1 by decide,one_pow]
    decide
  have eq := congrArg (fun a : ℕ => (a:ZMod 3)) leaf
  push_cast at eq
  rw [hmod] at eq
  have zero : (p:ZMod 3)=0 := by linear_combination eq
  have dvd := (ZMod.natCast_eq_zero_iff p 3).mp zero
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp dvd
  have ten : 5 ≤ 5^v := by
    calc 5 = 5^1 := by simp
         _ ≤ 5^v := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem leaf_dvd {p h v : ℕ} (prime : p.Prime) (root : p ∣ 25^h+1)
    (leaf : p+1=2*5^v) : p ∣ 4^h-1 := by
  obtain ⟨k,hk⟩ := even_cost prime leaf
  have lk : p+1=2*25^k := by
    rw [leaf,hk,←two_mul,pow_mul]
    rfl
  have eq := congrArg (fun a : ℕ => (a:ZMod p)) lk
  push_cast at eq
  have u : (2:ZMod p)*25^k=1 := by simpa using eq.symm
  have z := (ZMod.natCast_eq_zero_iff (25^h+1) p).mpr root
  push_cast at z
  have neg : (25:ZMod p)^h= -1 := by linear_combination z
  have one : (2:ZMod p)^h * (-1:ZMod p)^k = 1 := by
    rw [←neg, ← pow_mul, Nat.mul_comm h k, pow_mul, ←mul_pow, u, one_pow]
  have sq := congrArg (fun t : ZMod p => t^2) one
  have sign : ((-1:ZMod p)^k)^2=1 := by
    rw [←pow_mul, Nat.mul_comm k 2, pow_mul]
    simp
  change ((2:ZMod p)^h * (-1:ZMod p)^k)^2 = 1^2 at sq
  rw [mul_pow, sign, mul_one,one_pow, ←pow_mul,Nat.mul_comm h 2,pow_mul] at sq
  have four : (4:ZMod p)^h=1 := by convert sq using 2; norm_num
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (4:ℕ)^h)), Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, four, sub_self]

/-- Distinct roots use disjoint prime factors of the same number. -/
theorem leaves_dvd {h : ℕ} (positive : 0<h) (L : Finset ℕ)
    (roots : ∀ p∈L, p.Prime ∧ p ∣ 25^h+1 ∧ ∃ v : ℕ, p+1=2*5^v) :
    (∏ p∈L,p) ∣ 4^h-1 := by
  have pos : 1 < 4^h := by
    calc 1 < 4^1 := by decide
         _ ≤ 4^h := Nat.pow_le_pow_right (by decide) positive
  have sub : L ⊆ (4^h-1).primeFactors := by
    intro p hp
    obtain ⟨pp,root,v,leaf⟩ := roots p hp
    exact Nat.mem_primeFactors.mpr ⟨pp, leaf_dvd pp root leaf, by omega⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd _)

/-- If the odd part of the seed is squarefree, one root other than 13
has a successor containing an ordinary odd prime. -/
theorem other_root {h : ℕ} (large : 2 ≤ h) (square : Squarefree ((25^h+1)/2)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (25^h+1)/2 ∧ p ≠ 13 ∧ ¬ ∃ v : ℕ, p+1=2*5^v := by
  let n := (25^h+1)/2
  let L := n.primeFactors.erase 13
  have twice : 2 ∣ 25^h+1 := by
    obtain ⟨k,hk⟩ := (show Odd (25:ℕ) by decide).pow (n:=h)
    exact ⟨k+1, by omega⟩
  have eq : 2*n=25^h+1 := Nat.mul_div_cancel' twice
  by_contra! all
  have total : (∏ p∈L,p) ∣ 4^h-1 := by
    apply leaves_dvd (by omega)
    intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp mem
    exact ⟨pp, pn.trans (by rw [←eq]; exact dvd_mul_left _ _), all p pp pn ne⟩
  have positive : 1 < 4^h := by
    calc 1 < 4^1 := by decide
         _ ≤ 4^h := Nat.pow_le_pow_right (by decide) (by omega)
  have bound := Nat.le_of_dvd (by omega : 0<4^h-1) total
  have prodN : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree square
  have nbound : n ≤ 13*(∏ p∈L,p) := by
    by_cases hit : 13 ∈ n.primeFactors
    · have p := Finset.mul_prod_erase n.primeFactors (fun p : ℕ => p) hit
      dsimp [L]
      omega
    · dsimp [L]
      rw [Finset.erase_eq_of_notMem hit,prodN]
      omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le large
  have scale : 26 * 4^h < 25^h := by
    rw [ht, pow_add, pow_add]
    have comp := Nat.pow_le_pow_left (by decide : 4 ≤ 25) t
    have positive : 0 < (25:ℕ)^t := by positivity
    norm_num
    omega
  omega

theorem root_mod_four {p h : ℕ} (prime : p.Prime) (root : p ∣ (25^h+1)/2) :
    p % 4 = 1 := by
  have m : 25^h % 4 = 1 := by
    rw [Nat.pow_mod,show 25%4=1 by decide,one_pow]
    decide
  have nod : p ≠ 2 := by rintro rfl; omega
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two nod)
  have evenSeed : 2 ∣ 25^h+1 := by omega
  have divides := root.trans (Nat.div_dvd_of_dvd evenSeed)
  have z := (ZMod.natCast_eq_zero_iff (25^h+1) p).mpr divides
  push_cast at z
  have square : ((5:ZMod p)^h)^2= -1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    rw [show (5:ZMod p)^2=25 by norm_num]
    linear_combination z
  let _ : Fact p.Prime := ⟨prime⟩
  have neq := ZMod.mod_four_ne_three_of_sq_eq_neg_one square
  omega

private theorem child_of_nonterminal {p : ℕ} (mod4 : p%4=1)
    (nonterminal : ¬ ∃ v : ℕ, p+1=2*5^v) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p+1 := by
  let m := (p+1)/2
  have eq : p+1=2*m := by dsimp [m]; omega
  have pos : m ≠ 0 := by omega
  by_contra! all
  have each (r : ℕ) (member : r ∈ m.primeFactors) : r=5 := by
    obtain ⟨prime, rm, _⟩ := Nat.mem_primeFactors.mp member
    have r2 : r ≠ 2 := by rintro rfl; dsimp [m] at rm; omega
    by_contra r5
    exact all r prime r2 r5 (rm.trans (by rw [eq]; exact dvd_mul_left _ _))
  have pr := Nat.prod_primeFactors_pow_factorization pos
  have pow : m=5^m.factorization 5 := by
    by_cases hm : 5 ∈ m.primeFactors
    · have same : m.primeFactors = {5} := by
        ext r
        rw [Finset.mem_singleton]
        exact ⟨each r, fun h => h ▸ hm⟩
      simpa [same] using pr
    · have empty : m.primeFactors = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        exact hm (each r hr ▸ hr)
      have one : m=1 := by simpa [empty] using pr
      simp [one]
  exact nonterminal ⟨m.factorization 5,eq.trans (congrArg (2*·) pow)⟩

theorem other_root_has_child {h : ℕ} (large : 2 ≤ h) (square : Squarefree ((25^h+1)/2)) :
    ∃ p r : ℕ, p.Prime ∧ p ∣ (25^h+1)/2 ∧ p ≠ 13 ∧
      r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p+1 := by
  obtain ⟨p,pp,dp,diff,other⟩ := other_root large square
  obtain ⟨r,edge⟩ := child_of_nonterminal (root_mod_four pp dp) other
  exact ⟨p,r,pp,dp,diff,edge⟩

/-- The primes with an ordinary successor carry exponentially growing product,
even though the terminal roots can vary freely. -/
theorem root_product {h : ℕ} (positive : 0<h) (square : Squarefree ((25^h+1)/2)) :
    6^h < 2 * ∏ p ∈ ((25^h+1)/2).primeFactors.filter
      (fun p => ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠5 ∧ r ∣ p+1), p := by
  classical
  let n := (25^h+1)/2
  let R := n.primeFactors.filter (fun p => ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠5 ∧ r ∣ p+1)
  let L := n.primeFactors \ R
  have twice : 2 ∣ 25^h+1 := by
    obtain ⟨k,e⟩ := (show Odd (25:ℕ) by decide).pow (n:=h)
    exact ⟨k+1,by omega⟩
  have parts : (∏p∈L,p)*(∏p∈R,p)=n := by
    have sub : R⊆n.primeFactors := Finset.filter_subset _ _
    exact (Finset.prod_sdiff sub (f:=fun p => p)).trans (Nat.prod_primeFactors_of_squarefree square)
  have leaves := leaves_dvd positive L (by
    intro p pm
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp pm
    obtain ⟨pp,root,_⟩ := Nat.mem_primeFactors.mp mem
    refine ⟨pp,root.trans (Nat.div_dvd_of_dvd twice),?_⟩
    by_contra notLeaf
    exact no (Finset.mem_filter.mpr ⟨mem,child_of_nonterminal (root_mod_four pp root) notLeaf⟩))
  have bound : (∏p∈L,p) ≤ 4^h := by
    have pow4 : 1 < 4^h :=
      (by decide : 1 < 4^1).trans_le (Nat.pow_le_pow_right (by decide) positive)
    exact (Nat.le_of_dvd (by omega : 0<4^h-1) leaves).trans (Nat.sub_le _ _)
  have eq : 2*n = 25^h+1 := Nat.mul_div_cancel' twice
  change 6^h < 2*(∏p∈R,p)
  by_contra! small
  have z := Nat.mul_le_mul bound small
  rw [←Nat.mul_pow,show (4:ℕ)*6=24 by decide] at z
  have z' : 2*n ≤ 24^h := by
    rw [←parts]
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using z
  have last := Nat.pow_le_pow_left (by decide : 24 ≤ 25) h
  omega

end OddSeedLeaves

#print axioms OddSeedLeaves.leaves_dvd
#print axioms OddSeedLeaves.other_root_has_child
#print axioms OddSeedLeaves.root_product


/-! The roots with at least one ordinary successor already determine an odd
five-seed index exactly. This uses the nonterminal product estimate and
squarefreeness, and does not require primitive-divisor conjectures. -/
namespace NonterminalOrders

open scoped Classical

private def core (t : ℕ) := (25^t+1)/2

noncomputable def roots (t : ℕ) := ((25^t+1)/2).primeFactors.filter
  (fun p => ∃r : ℕ, r.Prime ∧ r≠2 ∧ r≠5 ∧ r∣p+1)

private theorem twice (t : ℕ) : 2*core t=25^t+1 := by
  have parity := Nat.odd_iff.mp ((by decide : Odd (25:ℕ)).pow (n:=t))
  dsimp [core]
  omega

private theorem positive (t : ℕ) : 0<core t := by
  have p := twice t
  have : 0<(25:ℕ)^t := by positivity
  omega

private theorem odd_divisor {d t : ℕ} (odd : Odd t) (divs : d∣t) : Odd d := by
  obtain ⟨k,eq⟩ := divs
  exact (Nat.odd_mul.mp (eq ▸ odd : Odd (d*k))).1

private theorem core_dvd {d t : ℕ} (odd : Odd t) (divs : d∣t) : core d∣core t := by
  have lift : 25^d+1∣25^t+1 := by
    obtain ⟨k,eq⟩ := divs
    have ko := (Nat.odd_mul.mp (eq ▸ odd : Odd (d*k))).2
    simpa [eq,pow_mul] using ko.nat_add_dvd_pow_add_pow ((25:ℕ)^d) 1
  obtain ⟨k,h⟩ := lift
  rw [←twice,←twice,Nat.mul_assoc] at h
  exact ⟨k,by omega⟩

private theorem roots_mono {d t : ℕ} (odd : Odd t) (divs : d∣t) : roots d⊆roots t :=
  Finset.filter_subset_filter _ (Nat.primeFactors_mono (core_dvd odd divs) (positive t).ne')

/-- A proper odd-index extension always acquires a new nonterminal root. -/
theorem roots_strict {d t : ℕ} (odd : Odd t) (divs : d∣t) (less : d<t)
    (sq : Squarefree ((25^t+1)/2)) : roots d ⊂ roots t := by
  classical
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨roots_mono odd divs,?_⟩
  intro same
  have dp := Nat.odd_iff.mp (odd_divisor odd divs)
  have tp := Nat.odd_iff.mp odd
  obtain ⟨k,eq⟩ := divs
  have ko := Nat.odd_iff.mp ((Nat.odd_mul.mp (eq ▸ odd : Odd (d*k))).2)
  have k1 : k≠1 := by rintro rfl; simp_all
  have step : 3*d≤t := by rw [eq,Nat.mul_comm 3]; exact Nat.mul_le_mul_left d (by omega)
  have grow := Nat.pow_lt_pow_left (by decide : (25:ℕ)<216) (by omega : d≠0)
  have compare := Nat.pow_le_pow_right (by decide : 0<(6:ℕ)) step
  rw [pow_mul,show (6:ℕ)^3=216 by decide] at compare
  have mass := OddSeedLeaves.root_product (by omega : 0<t) sq
  change 6^t<2*∏p∈roots t,p at mass
  rw [←same] at mass
  have sub : roots d⊆(core d).primeFactors := Finset.filter_subset _ _
  have product := (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd (core d))
  have cap := Nat.le_of_dvd (positive d) product
  change (∏p∈roots d,p)≤core d at cap
  have eqd := twice d
  omega

private theorem order_iff {p t : ℕ} (odd : Odd t) :
    orderOf (-25 : ZMod p)∣t ↔ p∣25^t+1 := by
  rw [orderOf_dvd_iff_pow_eq_one,odd.neg_pow,←ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

private theorem root_iff {p t : ℕ} (pp : p.Prime) (p2 : p≠2) :
    p∣core t ↔ p∣25^t+1 := by
  rw [←twice]
  exact ⟨fun d => dvd_mul_of_dvd_right d 2,fun d => (pp.dvd_mul.mp d).resolve_left
    (fun v => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp v))⟩

noncomputable def rank (p : ℕ) : ℕ := orderOf (-25 : ZMod p)

/-- All multiplicities of the exponent can be recovered from just the
orders of its nonterminal roots. -/
theorem lcm_orders {h : ℕ} (odd : Odd h) (sq : Squarefree ((25^h+1)/2)) :
    (roots h).lcm rank=h := by
  classical
  let d := (roots h).lcm rank
  have hd : d∣h := by
    apply Finset.lcm_dvd
    intro p mem
    obtain ⟨pm,_⟩ := Finset.mem_filter.mp mem
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp pm
    have four := OddSeedLeaves.root_mod_four pp pd
    exact (order_iff odd).mpr ((root_iff pp (by omega)).mp pd)
  have oddD := odd_divisor odd hd
  have pos := Nat.odd_iff.mp odd
  have bound := Nat.le_of_dvd (by omega : 0<h) hd
  change d=h
  by_contra ne
  have strict := roots_strict odd hd (by omega) sq
  apply strict.not_ge
  intro p mem
  obtain ⟨pm,child⟩ := Finset.mem_filter.mp mem
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp pm
  have four := OddSeedLeaves.root_mod_four pp pd
  have order : rank p∣d := Finset.dvd_lcm mem
  have sub := (root_iff pp (by omega : p≠2)).mpr ((order_iff oddD).mp order)
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,sub,(positive d).ne'⟩,child⟩

/-- Among odd indices, these filtered sets detect divisibility exactly. -/
theorem cover_iff {h k : ℕ} (ho : Odd h) (ko : Odd k) (sq : Squarefree ((25^h+1)/2)) :
    roots h⊆roots k ↔ h∣k := by
  refine ⟨?_,roots_mono ko⟩
  intro cover
  rw [←lcm_orders ho sq]
  apply Finset.lcm_dvd
  intro p pm
  obtain ⟨root,_⟩ := Finset.mem_filter.mp (cover pm)
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp root
  have four := OddSeedLeaves.root_mod_four pp pd
  exact (order_iff ko).mpr ((root_iff pp (by omega)).mp pd)

/-- Every prime-power divisor of the index has a nonterminal root of
precisely that order, also present in the full seed. -/
theorem prime_power_root {h q j : ℕ} (ho : Odd h) (sq : Squarefree ((25^h+1)/2))
    (qp : q.Prime) (pd : q^(j+1)∣h) :
    ∃p∈roots h, p∈roots (q^(j+1)) ∧ rank p=q^(j+1) := by
  let d:=q^j
  let t:=q^(j+1)
  have step : d∣t := pow_dvd_pow q (Nat.le_succ j)
  have smaller : d<t := Nat.pow_lt_pow_right qp.one_lt (Nat.lt_succ_self j)
  have oddT := odd_divisor ho pd
  have od := odd_divisor oddT step
  have nested := roots_mono oddT step
  have strict := roots_strict oddT step smaller (sq.squarefree_of_dvd (core_dvd ho pd))
  obtain ⟨p,atTop,absent⟩ := (Finset.ssubset_iff_of_subset nested).mp strict
  obtain ⟨pm,child⟩ := Finset.mem_filter.mp atTop
  obtain ⟨pp,divides,_⟩ := Nat.mem_primeFactors.mp pm
  have four := OddSeedLeaves.root_mod_four pp divides
  have noTwo : p≠2 := by omega
  have top : rank p∣t := (order_iff oddT).mpr ((root_iff pp noTwo).mp divides)
  have missing : ¬rank p∣d := by
    intro small
    exact absent (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pp,(root_iff pp noTwo).mpr ((order_iff od).mp small),(positive d).ne'⟩,child⟩)
  obtain ⟨i,ile,eq⟩ := (Nat.dvd_prime_pow qp).mp top
  have high : ¬i≤j := fun le => missing (eq ▸ pow_dvd_pow q le)
  have precise : i=j+1 := by omega
  exact ⟨p,roots_mono ho pd atTop,atTop,precise ▸ eq⟩

private theorem proper_divisor {u d : ℕ} (pos : 0<d) (du : u∣d) (ne : u≠d) :
    ∃q∈d.primeFactors, u∣d/q := by
  obtain ⟨k,eq⟩ := du
  have k1 : k≠1 := by rintro rfl; simp_all
  let q:=k.minFac
  have qp : q.Prime := Nat.minFac_prime k1
  obtain ⟨z,kz⟩ := Nat.minFac_dvd k
  have factor : d=q*(u*z) := by rw [eq,kz]; ring
  have qd : q∣d := ⟨u*z,factor⟩
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,qd,pos.ne'⟩,⟨z,by rw [factor,Nat.mul_div_cancel_left _ qp.pos]⟩⟩

/-- When the sum of the reciprocals of the distinct prime factors is at
most one half, even a composite index has a nonterminal root of full order. -/
theorem primitive_root {d : ℕ} (odd : Odd d) (large : 4≤d) (sq : Squarefree ((25^d+1)/2))
    (budget : 2*(∑q∈d.primeFactors,d/q)≤d) : ∃p∈roots d, rank p=d := by
  classical
  let s:=∑q∈d.primeFactors,d/q
  let lower:=∏q∈d.primeFactors,core (d/q)
  have lowerPos : 0<lower := Finset.prod_pos (fun q _ => positive (d/q))
  by_contra! missing
  have included : roots d⊆lower.primeFactors := by
    intro p mem
    obtain ⟨pm,_⟩ := Finset.mem_filter.mp mem
    obtain ⟨pp,divides,_⟩ := Nat.mem_primeFactors.mp pm
    have four := OddSeedLeaves.root_mod_four pp divides
    have n2 : p≠2 := by omega
    have ud : rank p∣d := (order_iff odd).mpr ((root_iff pp n2).mp divides)
    obtain ⟨q,qm,uSmall⟩ := proper_divisor (by omega : 0<d) ud (missing p mem)
    have qd := (Nat.mem_primeFactors.mp qm).2.1
    have smallOdd := odd_divisor odd (Nat.div_dvd_of_dvd qd)
    have pd := (root_iff pp n2).mpr ((order_iff smallOdd).mp uSmall)
    exact Nat.mem_primeFactors.mpr ⟨pp,pd.trans (Finset.dvd_prod_of_mem (fun k : ℕ => core (d/k)) qm),lowerPos.ne'⟩
  have prod := (Finset.prod_dvd_prod_of_subset _ _ _ included).trans (Nat.prod_primeFactors_dvd lower)
  have cap := Nat.le_of_dvd lowerPos prod
  have scale : lower≤25^s := by
    dsimp [lower,s]
    rw [←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod'
    intro q _
    have t := twice (d/q)
    have : 0<(25:ℕ)^(d/q) := by positivity
    omega
  have exp : (25:ℕ)^s≤5^d := by
    rw [show (25:ℕ)=5^2 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) budget
  have gap : 2*5^d≤6^d := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le large
    rw [hk,pow_add,pow_add]
    have le := Nat.pow_le_pow_left (by decide : 5≤6) k
    norm_num
    omega
  have mass := OddSeedLeaves.root_product (by omega : 0<d) sq
  change 6^d<2*∏p∈roots d,p at mass
  omega

/-- Each factor of the exponent, including its repetitions, adds a new
root along a divisor chain, starting with 13 at index one. -/
theorem count_factors {h : ℕ} (odd : Odd h) (sq : Squarefree ((25^h+1)/2)) :
    h.primeFactorsList.length+1≤(roots h).card := by
  classical
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases one : h=1
    · subst h
      have mem : 13∈roots 1 := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨by decide,by decide,by decide⟩,⟨7,by decide,by decide,by decide,by decide⟩⟩
      simpa using (Finset.card_pos.mpr ⟨13,mem⟩ : 0<(roots 1).card)
    have pos := Nat.odd_iff.mp odd
    let q := h.minFac
    let d := h/q
    have qp : q.Prime := Nat.minFac_prime one
    have eq : q*d=h := Nat.mul_div_cancel' (Nat.minFac_dvd h)
    have small : d<h := Nat.div_lt_self (by omega) qp.one_lt
    have dd : d∣h := eq ▸ dvd_mul_left d q
    have od := odd_divisor odd dd
    have earlier := ih d small od (sq.squarefree_of_dvd (core_dvd odd dd))
    have more := Finset.card_lt_card (roots_strict odd dd small sq)
    have dp := Nat.odd_iff.mp od
    have size := (Nat.perm_primeFactorsList_mul qp.ne_zero (by omega : d≠0)).length_eq
    rw [eq,Nat.primeFactorsList_prime qp,List.length_append,List.length_singleton] at size
    omega

end NonterminalOrders

#print axioms NonterminalOrders.roots_strict
#print axioms NonterminalOrders.lcm_orders
#print axioms NonterminalOrders.cover_iff
#print axioms NonterminalOrders.prime_power_root
#print axioms NonterminalOrders.primitive_root
#print axioms NonterminalOrders.count_factors
