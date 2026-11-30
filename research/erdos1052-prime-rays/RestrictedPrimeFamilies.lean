import ThreeFreeSizeBounds
import OddCoreOmegaExact

/-! Unitary perfect numbers with restricted odd prime divisors.

For every fixed c, finitely many restricted solutions have the form 2^a*c*b
with b squarefree. Without fixing c, the sole solution is six if all primes
nineteen modulo twenty-four are at most 1626 and no odd prime two modulo
three divides the number. At binary exponents through 59, any solution
besides six has an odd prime two modulo three at most 1000.

This proof uses the published ThreeFreeSizeBounds.lean and OddCoreOmegaExact.lean
in this directory. They import @adammcarter's unitary product, @ubuwaits's
decomposition and @Cameron-Lyons's Euler formula and two-adic balance.
The factor of 2^343+1 is from the Cunningham Project, Table 2+, entry 343.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
Its divisibility and residue are checked by Lean. -/

/- Contributors: @kaleidoKurt. The fixed-core multiplicity bound is from our
earlier OddCoreOmegaExact.lean building on @ubuwaits's odd-exponent bounds.
The unitary product is from @adammcarter's registered R1. -/
namespace FixedCoreLogSuccessor
def excess (n c : ℕ) : Prop := 0<c ∧ ∀q∈n.primeFactors,q≠2 →
  n.factorization q≤c.factorization q+1

theorem of_squarefree {n a b c : ℕ} (np : 0<n) (eq : n=2^a*c*b)
    (sq : Squarefree b) : excess n c := by
  have product : 0<2^a*c*b:=eq ▸ np
  have cp:=Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right product)
  have bp:=Nat.pos_of_mul_pos_left product
  refine ⟨cp,?_⟩
  intro q m odd
  have pp:=Nat.prime_of_mem_primeFactors m
  have away : ¬q∣2^a:=fun d=>odd ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow d))
  have val : (2^a).factorization q=0:=Nat.factorization_eq_zero_of_not_dvd away
  rw [eq,Nat.factorization_mul (Nat.mul_ne_zero (by positivity) cp.ne') bp.ne',
    Nat.factorization_mul (by positivity) cp.ne',Finsupp.add_apply,Finsupp.add_apply,val,zero_add]
  exact Nat.add_le_add_left (sq.natFactorization_le_one q) _

end FixedCoreLogSuccessor

namespace FermatCoreScale
open OMA.R_Erdos1052_erdos_1052_R1 (prod_primeFactors_pow_self)
theorem odd_witness {x : ℕ} (value : x%3=2) :
    ∃p∈x.primeFactors,p%3=2 ∧ Odd (x.factorization p) := by
  by_contra! no
  have xp : 0<x:=by omega
  have each (p : ℕ) (m : p∈x.primeFactors) : p^(x.factorization p) ≡ 1 [MOD 3] := by
    have d:=Nat.dvd_of_mem_primeFactors m
    have nonzero : p%3≠0:=fun h=>by
      have three : 3∣x:=dvd_trans (Nat.dvd_of_mod_eq_zero h) d
      omega
    by_cases one : p%3=1
    · have eq : p ≡ 1 [MOD 3]:=one
      simpa only [one_pow] using eq.pow (x.factorization p)
    · have two : p%3=2:=by omega
      have even : Even (x.factorization p):=Nat.not_odd_iff_even.mp (no p m two)
      obtain ⟨k,eq⟩:=even
      have square : p^2 ≡ 1 [MOD 3]:=by
        change p^2%3=1
        rw [pow_two,Nat.mul_mod,two]
      rw [show x.factorization p=2*k by omega,pow_mul]
      simpa only [one_pow] using square.pow k
  have result:=Nat.ModEq.prod_one each
  rw [prod_primeFactors_pow_self xp.ne'] at result
  change x%3=1 at result
  omega

end FermatCoreScale

/- Suppose that the odd prime divisors of a unitary perfect number
are all three or one modulo three. Each prime other than three in the
binary exponent must divide the totient of the repeated odd part.
The witness comes from the three-modulo-four quotient (2^r+1)/3. -/
namespace NoTwoModuloThree
open Finset OneSuccessor FixedCoreLogSuccessor
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

def Restricted (n : ℕ) : Prop := ∀p∈n.primeFactors,p≠2 → p%3≠2

theorem exponent_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n) :
    Odd (n.factorization 2) := by
  by_contra no
  obtain ⟨k,ek⟩:=Nat.not_odd_iff_even.mp no
  have a:=CensusFamilies.exponent_pos hn
  have eq : n.factorization 2=2*k:=by omega
  have one : (2:ℕ)^(n.factorization 2) ≡ 1 [MOD 3]:=by
    rw [eq,pow_mul]
    simpa only [one_pow] using (show (2:ℕ)^2≡1 [MOD 3] by decide).pow k
  change 2^(n.factorization 2)%3=1 at one
  have val : (2^(n.factorization 2)+1)%3=2:=by omega
  obtain ⟨p,m,v,_⟩:=FermatCoreScale.odd_witness val
  have dv:=Nat.dvd_of_mem_primeFactors m
  have np : p≠2:=by rintro rfl;exact (even_two.pow_of_ne_zero a.ne').add_one.not_two_dvd_nat dv
  exact restr p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors m,
    dv.trans (seed_dvd_number hn a),hn.2.ne'⟩) np v

private theorem four_witness {A : ℕ} (res : A%4=3) : ∃q∈A.primeFactors,q%4=3 := by
  by_contra! no
  have pos : 0<A:=by omega
  have each (q : ℕ) (m : q∈A.primeFactors) : q^A.factorization q ≡ 1 [MOD 4] := by
    have dv:=Nat.dvd_of_mem_primeFactors m
    have np : q≠2:=by rintro rfl;omega
    have od:=Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors m).odd_of_ne_two np)
    have not3:=no q m
    have rq : q≡1 [MOD 4]:=by change q%4=1;omega
    simpa only [one_pow] using rq.pow (A.factorization q)
  have total:=Nat.ModEq.prod_one each
  rw [prod_primeFactors_pow_self pos.ne'] at total
  change A%4=1 at total
  omega

theorem odd_seed_at {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 2)) (div : r∣n.factorization 2) : 2^r+1∣n := by
  obtain ⟨v,eq⟩:=div
  have ov:=(Nat.odd_mul.mp (eq ▸ odd : Odd (r*v))).2
  apply dvd_trans _ (seed_dvd_number hn (CensusFamilies.exponent_pos hn))
  simpa only [seed,eq,pow_mul,one_pow] using ov.nat_add_dvd_pow_add_pow (2^r) 1

theorem odd_divisor_residue {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (odd : Odd t) (dv : t∣2*n) : t%3≠2 := by
  intro bad
  obtain ⟨p,m,pr,_⟩:=FermatCoreScale.odd_witness bad
  have pp:=Nat.prime_of_mem_primeFactors m
  have part:=Nat.dvd_of_mem_primeFactors m
  have p2 : p≠2:=by rintro rfl;exact odd.not_two_dvd_nat part
  have inN:=(pp.dvd_mul.mp (part.trans dv)).resolve_left
    (fun e=>p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp e))
  exact restr p (Nat.mem_primeFactors.mpr ⟨pp,inN,hn.2.ne'⟩) p2 pr

theorem even_at_nineteen {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (qm : q∈n.primeFactors) (res : q%24=19) : Even (n.factorization q) := by
  by_contra no
  have eo:=Nat.not_even_iff_odd.mp no
  have sh : q+1∣1+q^(n.factorization q):=by
    rw [Nat.add_comm 1]
    simpa only [one_pow] using eo.nat_add_dvd_pow_add_pow q 1
  have term:=(Finset.dvd_prod_of_mem (fun x:ℕ=>1+x^n.factorization x) qm).trans
    (dvd_of_eq (prod_eq_two_mul hn))
  let t:=(q+1)/4
  have odd : Odd t:=Nat.odd_iff.mpr (by dsimp [t];omega)
  have part : t∣q+1:=⟨4,by dsimp [t];omega⟩
  exact odd_divisor_residue hn restr odd ((part.trans sh).trans term) (by dsimp [t];omega)

theorem repeated_at {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (rp : r.Prime) (r3 : r≠3) (div : r∣n.factorization 2) :
    ∃q∈n.primeFactors,q%8=3 ∧ q%3=1 ∧ 2≤n.factorization q ∧
      orderOf (-2:ZMod q)=r ∧ r∣q-1 := by
  have odd:=exponent_odd hn restr
  have r2 : r≠2:=by rintro rfl;exact odd.not_two_dvd_nat div
  have ro:=rp.odd_of_ne_two r2
  have inNumber:=odd_seed_at hn odd div
  have three : 3∣2^r+1:=by simpa only [one_pow] using ro.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨A,bal⟩:=three
  have four : 4∣2^r:=pow_dvd_pow 2 rp.two_le
  have res : A%4=3:=by omega
  obtain ⟨q,m,q4⟩:=four_witness res
  have qp:=Nat.prime_of_mem_primeFactors m
  have part:=Nat.dvd_of_mem_primeFactors m
  have seedQ : q∣2^r+1:=bal ▸ dvd_mul_of_dvd_right part _
  have qm:=Nat.mem_primeFactors.mpr ⟨qp,seedQ.trans inNumber,hn.2.ne'⟩
  have q2 : q≠2:=by omega
  have q8 : q%8=3:=by have :=OneSuccessor.residue qp seedQ;omega
  have q3 : q≠3:=by
    rintro rfl
    let : Fact (Nat.Prime 3):=⟨Nat.prime_three⟩
    have rfree : ¬3∣r:=fun h=>r3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp h).symm
    have v:=padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) ro
    rw [one_pow,show (2:ℕ)+1=3 by decide,padicValNat_self,padicValNat.eq_zero_of_not_dvd rfree,add_zero] at v
    have twice : 3^2∣2^r+1:=bal ▸ Nat.mul_dvd_mul (dvd_refl 3) part
    have le:=(Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp twice
    rw [Nat.factorization_def _ Nat.prime_three] at le
    change 2≤padicValNat 3 (2^r+1) at le
    rw [v] at le
    omega
  have qmod : q%3=1:=by
    have nz : q%3≠0:=fun z=>q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp
      (Nat.dvd_of_mod_eq_zero z)).symm
    have no:=restr q qm q2
    omega
  have pair : 2≤n.factorization q:=by
    have ep:=qp.factorization_pos_of_dvd hn.2.ne' (seedQ.trans inNumber)
    obtain ⟨j,ej⟩:=even_at_nineteen hn restr qm (by omega)
    omega
  let : Fact q.Prime:=⟨qp⟩
  have root:=(ZMod.natCast_eq_zero_iff _ _).mpr seedQ
  push_cast at root
  have one : (-2:ZMod q)^r=1:=by rw [ro.neg_pow];linear_combination -root
  have full : orderOf (-2:ZMod q)=r:=by
    apply ((Nat.dvd_prime rp).mp (orderOf_dvd_of_pow_eq_one one)).resolve_left
    intro small
    have eq:=orderOf_eq_one_iff.mp small
    have dq : q∣3:=(ZMod.natCast_eq_zero_iff 3 q).mp (by linear_combination -eq)
    exact q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp dq)
  have nz : (-2:ZMod q)≠0:=fun z=>q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 q).mp (neg_eq_zero.mp z)))
  exact ⟨q,qm,q8,qmod,pair,full,full ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

theorem prime_totient {n c r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (core : excess n c) (rp : r.Prime) (div : r∣n.factorization 2) : r=3 ∨ r∣c.totient := by
  by_cases r3 : r=3
  · exact Or.inl r3
  obtain ⟨q,m,qr,_,twice,_,rank⟩:=repeated_at hn restr rp r3 div
  have qe:=core.2 q m (by omega)
  have dv : q∣c:=Nat.dvd_of_factorization_pos (by omega)
  have tot:=Nat.totient_dvd_of_dvd dv
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors m)] at tot
  exact Or.inr (rank.trans tot)

private theorem quotient_residue (k : ℕ) : ∃A : ℕ,
    2^(2*k+1)+1=3*A ∧ A%3=(2*k+1)%3 := by
  induction k with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨A,bal,res⟩:=ih
    have ap : 0<A:=by omega
    refine ⟨4*A-1,?_,by omega⟩
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
    omega

/-- The exponent itself has no divisor that is two modulo three. -/
theorem divisor_residue {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (dvd : d∣n.factorization 2) : d%3≠2 := by
  have odd:=exponent_odd hn restr
  have whole : Odd (d*(n.factorization 2/d)):=by rw [Nat.mul_div_cancel' dvd];exact odd
  obtain ⟨k,repr⟩:=(Nat.odd_mul.mp whole).1
  obtain ⟨A,eq,res⟩:=quotient_residue k
  rw [←repr] at eq res
  intro bad
  obtain ⟨p,m,pr,_⟩:=FermatCoreScale.odd_witness (res.trans bad)
  have dv:=(Nat.dvd_of_mem_primeFactors m).trans (show A∣2^d+1 from eq ▸ dvd_mul_left A 3)
  have dpos : 0<d:=by omega
  have p2 : p≠2:=by rintro rfl;exact (even_two.pow_of_ne_zero dpos.ne').add_one.not_two_dvd_nat dv
  exact restr p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors m,
    dv.trans (odd_seed_at hn odd dvd),hn.2.ne'⟩) p2 pr

theorem three_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n) :
    n.factorization 3=1+(n.factorization 2).factorization 3 := by
  let a:=n.factorization 2
  let S:=n.primeFactors.erase 2
  have odd:=exponent_odd hn restr
  let : Fact (Nat.Prime 3):=⟨Nat.prime_three⟩
  have v:=padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3) (by decide) (by decide) odd
  rw [one_pow,show (2:ℕ)+1=3 by decide,padicValNat_self] at v
  have no (p : ℕ) (m : p∈S) : ¬3∣1+p^n.factorization p:=by
    obtain ⟨p2,pm⟩:=mem_erase.mp m
    have out:=restr p pm p2
    by_cases zero : p%3=0
    · have ep:=(Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
      have pd:=(Nat.dvd_of_mod_eq_zero zero).trans (dvd_pow_self p ep.ne')
      omega
    · have mod : p≡1 [MOD 3]:=by change p%3=1;omega
      have val:=mod.pow (n.factorization p)
      change p^n.factorization p%3=1^n.factorization p%3 at val
      rw [one_pow] at val
      omega
  have tail : ¬3∣∏p∈S,(1+p^n.factorization p):=
    Nat.prime_three.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr
      (fun p m=>Nat.prime_three.coprime_iff_not_dvd.mpr (no p m)))
  have two:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (CensusFamilies.exponent_pos hn).ne',hn.2.ne'⟩
  have split:=(Finset.mul_prod_erase n.primeFactors (fun p=>1+p^n.factorization p) two).trans (prod_eq_two_mul hn)
  change (1+2^a)*(∏p∈S,(1+p^n.factorization p))=2*n at split
  have fac:=congrArg (fun x:ℕ=>x.factorization 3) split
  have nz : (∏p∈S,(1+p^n.factorization p))≠0:=Finset.prod_ne_zero_iff.mpr (fun p _=>by positivity)
  simp only [Nat.factorization_mul (by positivity : 1+2^a≠0) nz,Nat.factorization_mul (by decide : 2≠0) hn.2.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd tail,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),add_zero,zero_add] at fac
  rw [←fac,Nat.add_comm 1,Nat.factorization_def _ Nat.prime_three,Nat.factorization_def a Nat.prime_three]
  exact v

theorem exponent_three_odd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n) :
    Odd (n.factorization 3) := by
  let e:=n.factorization 3
  have pos : 0<e:=by have :=three_balance hn restr;dsimp [e];omega
  have m:=Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos pos.ne',hn.2.ne'⟩
  by_contra no
  obtain ⟨k,ek⟩:=Nat.not_odd_iff_even.mp no
  have p4 : 3^e≡1 [MOD 4]:=by
    change (3:ℕ)^n.factorization 3≡1 [MOD 4]
    rw [ek,←two_mul,pow_mul]
    simpa only [one_pow] using (show (3:ℕ)^2≡1 [MOD 4] by decide).pow k
  have three : 3∣3^e:=dvd_pow_self 3 pos.ne'
  have shift:=(Finset.dvd_prod_of_mem (fun p:ℕ=>1+p^n.factorization p) m).trans
    (dvd_of_eq (prod_eq_two_mul hn))
  change 1+3^e∣2*n at shift
  let t:=(1+3^e)/2
  change 3^e%4=1 at p4
  have odd : Odd t:=Nat.odd_iff.mpr (by dsimp only [t];omega)
  have dv : t∣1+3^e:=⟨2,by dsimp only [t];omega⟩
  exact odd_divisor_residue hn restr odd (dv.trans shift) (by dsimp only [t];omega)

/-- Every prime of the binary exponent, including three, has a repeated
prime witness equal to nineteen modulo twenty-four. -/
theorem prime_witness {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (rp : r.Prime) (div : r∣n.factorization 2) : ∃q∈n.primeFactors,
    q%24=19 ∧ Even (n.factorization q) ∧ 2≤n.factorization q ∧ r∣q-1 := by
  by_cases r3 : r=3
  · subst r
    have ep:=Nat.prime_three.factorization_pos_of_dvd (CensusFamilies.exponent_pos hn).ne' div
    have eq:=three_balance hn restr
    obtain ⟨j,ej⟩:=exponent_three_odd hn restr
    have twice : 2≤(n.factorization 2).factorization 3:=by omega
    have nine:=(Nat.prime_three.pow_dvd_iff_le_factorization (CensusFamilies.exponent_pos hn).ne').mpr twice
    have inN:=(show 19∣2^9+1 by decide).trans (odd_seed_at hn (exponent_odd hn restr) nine)
    have prime : Nat.Prime 19:=by decide
    have m:=Nat.mem_primeFactors.mpr ⟨prime,inN,hn.2.ne'⟩
    have even:=even_at_nineteen hn restr m (by decide)
    have ne:=prime.factorization_pos_of_dvd hn.2.ne' inN
    exact ⟨19,m,by decide,even,by obtain ⟨i,hi⟩:=even;omega,by decide⟩
  · obtain ⟨q,m,q8,q3,twice,_,rank⟩:=repeated_at hn restr rp r3 div
    have res : q%24=19:=by omega
    exact ⟨q,m,res,even_at_nineteen hn restr m res,twice,rank⟩

theorem all_prime_totient {n c r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (cap : excess n c) (rp : r.Prime) (div : r∣n.factorization 2) : r∣c.totient := by
  obtain ⟨q,m,res,_,twice,rank⟩:=prime_witness hn restr rp div
  have qe:=cap.2 q m (by omega)
  have dv : q∣c:=Nat.dvd_of_factorization_pos (by omega)
  have tot:=Nat.totient_dvd_of_dvd dv
  rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors m)] at tot
  exact rank.trans tot

end NoTwoModuloThree

/- Finiteness at any fixed repeated odd part for unitary perfect numbers
with no odd prime divisor two modulo three. The bound combines our
individual prime-size estimate with our published multiplicity estimate
for odd binary exponents, which builds on @ubuwaits's factor balances. -/
namespace RestrictedCoreFiniteness
open NoTwoModuloThree FixedCoreLogSuccessor
open Erdos1052.CoreBounds (core)
open OMA.R_Erdos1052_erdos_1052_R1 (finite_card_primeFactors card_primeFactors_le)
open OMA.R_Erdos1052_erdos_1052_R2 (ppart_ne_zero factorization_ppart)

private theorem repeated_dvd {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (cap : excess n c) :
    core n∣c*c := by
  let S:=n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)
  have sub : S⊆n.primeFactors:=Finset.filter_subset .. 
  apply (Nat.factorization_le_iff_dvd (ppart_ne_zero sub) (Nat.mul_ne_zero cap.1.ne' cap.1.ne')).mp
  intro p
  rw [factorization_ppart sub,Nat.factorization_mul cap.1.ne' cap.1.ne',Finsupp.add_apply]
  split
  next m =>
    obtain ⟨member,p2,notOne⟩:=Finset.mem_filter.mp m
    have ep:=(Nat.prime_of_mem_primeFactors member).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors member)
    have eq:=cap.2 p member p2
    omega
  next _ => exact Nat.zero_le _

private theorem bounded_product (P : ℕ) (L : List ℕ) (bound : ∀p∈L,p≤P) : L.prod≤P^L.length := by
  induction L with
  | nil => simp
  | cons p L ih => 
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (bound p (List.mem_cons_self ..))
      (ih (fun q m=>bound q (List.mem_cons_of_mem _ m)))

theorem bound {n c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (cap : excess n c) : n.factorization 2≤c.totient^(2*c.primeFactorsList.length) := by
  let a:=n.factorization 2
  have count:=OddCoreOmega.exact_odd_exponent_bound hn (exponent_odd hn restr)
  have rep:=(Nat.primeFactorsList_sublist_of_dvd (repeated_dvd hn cap) (Nat.mul_ne_zero cap.1.ne' cap.1.ne')).length_le
  have length:=(Nat.perm_primeFactorsList_mul cap.1.ne' cap.1.ne').length_eq
  rw [List.length_append] at length
  have total : a.primeFactorsList.length≤2*c.primeFactorsList.length:=by dsimp [a];omega
  have first:=bounded_product c.totient a.primeFactorsList (by
    intro p m
    exact Nat.le_of_dvd (Nat.totient_pos.mpr cap.1) (all_prime_totient hn restr cap
      (Nat.prime_of_mem_primeFactorsList m) (Nat.dvd_of_mem_primeFactorsList m)))
  rw [Nat.prod_primeFactorsList (CensusFamilies.exponent_pos hn).ne'] at first
  exact first.trans (Nat.pow_le_pow_right (Nat.totient_pos.mpr cap.1) total)

theorem finite (c : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Restricted n ∧ excess n c}.Finite := by
  let B:=c.totient^(2*c.primeFactorsList.length)
  apply ((Set.finite_Iic (B+2)).biUnion (fun j _=>finite_card_primeFactors j)).subset
  rintro n ⟨hn,restr,cap⟩
  have upper : n.factorization 2≤B:=bound hn restr cap
  have count:=card_primeFactors_le hn
  rw [←Nat.factorization_def _ Nat.prime_two] at count
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,by change n.primeFactors.card≤B+2;omega,hn,rfl⟩

theorem squarefree_remainder (c : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Restricted n ∧
    ∃a b,n=2^a*c*b ∧ Squarefree b}.Finite := by
  apply (finite c).subset
  rintro n ⟨hn,restr,a,b,eq,sq⟩
  exact ⟨hn,restr,of_squarefree hn.2 eq sq⟩

/-- Every unitary perfect number beyond six has an odd prime two modulo
three, or a prime nineteen modulo twenty-four raised to a positive even power. -/
theorem alternative {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n=6 ∨ (∃p∈n.primeFactors,p≠2 ∧ p%3=2) ∨
      ∃q∈n.primeFactors,q%24=19 ∧ Even (n.factorization q) ∧ q^2∣n := by
  by_cases no : Restricted n
  · let a:=n.factorization 2
    have pos : 0<a:=CensusFamilies.exponent_pos hn
    by_cases one : a=1
    · rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by change a<5;omega) with s|s|s
      · exact Or.inl s
      · subst n;exact False.elim (no 5 (by decide +kernel) (by decide) (by decide))
      · subst n;exact False.elim (no 5 (by decide +kernel) (by decide) (by decide))
    · obtain ⟨r,rp,rd⟩:=Nat.exists_prime_and_dvd one
      obtain ⟨q,m,res,ev,twice,_⟩:=prime_witness hn no rp rd
      exact Or.inr (Or.inr ⟨q,m,res,ev,
        ((Nat.prime_of_mem_primeFactors m).pow_dvd_iff_le_factorization hn.2.ne').mpr twice⟩)
  · unfold Restricted at no
    push Not at no
    exact Or.inr (Or.inl no)

/-- At every fixed repeated part, it suffices to settle the family with
an odd prime factor equal to two modulo three. -/
theorem fixed_iff (c : ℕ) :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ excess n c}.Finite ↔
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ excess n c ∧ ∃p∈n.primeFactors,p≠2 ∧ p%3=2}.Finite := by
  constructor
  · intro yes;exact yes.subset (fun n m=>⟨m.1,m.2.1⟩)
  · intro yes
    apply ((finite c).union yes).subset
    rintro n ⟨hn,cap⟩
    by_cases h : Restricted n
    · exact Or.inl ⟨hn,h,cap⟩
    · unfold Restricted at h
      push Not at h
      exact Or.inr ⟨hn,cap,h⟩

end RestrictedCoreFiniteness

/- Small witnesses for the prime divisors of the binary exponent.
The factor of 2^343+1 is recorded in the Cunningham Project, table 2+,
entry 343. Its divisibility and residue are checked by the kernel. -/
namespace RestrictedIndexRows
open NoTwoModuloThree
set_option exponentiation.threshold 2500
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Small (n : ℕ) := ∀q∈n.primeFactors,q%24=19 → q≤1626

theorem checked : ∀k∈List.range 67,
    let q:=24*k+19
    q.Prime → ∀r∈(q-1).primeFactorsList,r%3=1 → q∣2^r+1 → r=7 := by decide +kernel

end RestrictedIndexRows

/- Small witnesses for the prime divisors of the binary exponent.
The factor of 2^343+1 is recorded in the Cunningham Project, table 2+,
entry 343. Its divisibility and residue are checked by the kernel. -/
namespace RestrictedOrderChoice
open NoTwoModuloThree
set_option exponentiation.threshold 2500
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Small (n : ℕ) := ∀q∈n.primeFactors,q%24=19 → q≤1626

private theorem checked : ∀k∈List.range 67,
    let q:=24*k+19
    q.Prime → ∀r∈(q-1).primeFactorsList,r%3=1 → q∣2^r+1 → r=7 := RestrictedIndexRows.checked

theorem possible_prime {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (small : Small n) (rp : r.Prime) (div : r∣n.factorization 2) : r=3 ∨ r=7 := by
  by_cases three : r=3
  · exact Or.inl three
  obtain ⟨q,m,q8,q3,_,ord,rank⟩:=repeated_at hn restr rp three div
  have qr : q%24=19:=by omega
  have cap:=small q m qr
  have no:=divisor_residue hn restr div
  have nz : r%3≠0:=by
    intro e
    exact three (((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp (Nat.dvd_of_mod_eq_zero e)).symm)
  have odd:=rp.odd_of_ne_two (by rintro rfl;exact (exponent_odd hn restr).not_two_dvd_nat div)
  have one : (-2:ZMod q)^r=1:=ord ▸ pow_orderOf_eq_one (-2:ZMod q)
  rw [odd.neg_pow] at one
  have dq : q∣2^r+1:=(ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;linear_combination -one)
  have atRow:=checked (q/24) (List.mem_range.mpr (by omega))
  have row : 24*(q/24)+19=q:=by omega
  dsimp only at atRow
  rw [row] at atRow
  exact Or.inr (atRow (Nat.prime_of_mem_primeFactors m) r
    ((Nat.mem_primeFactorsList (by omega)).mpr ⟨rp,rank⟩) (by omega) dq)

end RestrictedOrderChoice

/- Small witnesses for the prime divisors of the binary exponent.
The factor of 2^343+1 is recorded in the Cunningham Project, table 2+,
entry 343. Its divisibility and residue are checked by the kernel. -/
namespace RestrictedOrderTable
open NoTwoModuloThree
set_option exponentiation.threshold 2500
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Small (n : ℕ) := ∀q∈n.primeFactors,q%24=19 → q≤1626

theorem possible_prime {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (small : Small n) (rp : r.Prime) (div : r∣n.factorization 2) : r=3 ∨ r=7 :=
  RestrictedOrderChoice.possible_prime hn restr small rp div

private theorem large_prime {n j q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (restr : Restricted n) (small : Small n) (qp : q.Prime) (modulus : q%24=19)
    (large : 1626<q) (factor : q∣2^j+1) : ¬j∣n.factorization 2 := by
  intro d
  have dv:=factor.trans (odd_seed_at hn (exponent_odd hn restr) d)
  exact (Nat.not_lt_of_ge (small q (Nat.mem_primeFactors.mpr ⟨qp,dv,hn.2.ne'⟩) modulus)) large

theorem exponent_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (small : Small n) : n.factorization 2∈([1,3,7,9,49]:List ℕ) := by
  let a:=n.factorization 2
  have pos : 0<a:=CensusFamilies.exponent_pos hn
  have t3 : ¬27∣a:=large_prime (q:=87211) hn restr small (by norm_num1)
    (by decide) (by decide) (by decide +kernel)
  have mixed : ¬21∣a:=large_prime (q:=5419) hn restr small (by norm_num1)
    (by decide) (by decide) (by decide +kernel)
  have t7 : ¬343∣a:=by
    intro d
    have factor : 2883580030222424891∣2^343+1:=by decide +kernel
    have dv:=factor.trans (odd_seed_at hn (exponent_odd hn restr) d)
    exact odd_divisor_residue hn restr (by decide : Odd 2883580030222424891)
      (dv.trans (dvd_mul_left n 2)) (by decide)
  have divides : a∣441:=by
    apply (Nat.factorization_prime_le_iff_dvd pos.ne' (by decide)).mp
    intro r rp
    by_cases rd : r∣a
    · rcases possible_prime hn restr small rp rd with h|h
      · subst r
        have lt : a.factorization 3<3:=by
          by_contra! bad
          exact t3 ((Nat.prime_three.pow_dvd_iff_le_factorization pos.ne').mpr bad)
        change a.factorization 3≤(441:ℕ).factorization 3
        have eq : (441:ℕ).factorization 3=2:=by decide +kernel
        omega
      · subst r
        have lt : a.factorization 7<3:=by
          by_contra! bad
          exact t7 (((show Nat.Prime 7 by decide).pow_dvd_iff_le_factorization pos.ne').mpr bad)
        have eq : (441:ℕ).factorization 7=2:=by decide +kernel
        omega
    · rw [Nat.factorization_eq_zero_of_not_dvd rd]
      exact Nat.zero_le _
  have tab : ∀u∈Nat.divisors 441,¬21∣u → u∈([1,3,7,9,49]:List ℕ):=by decide +kernel
  exact tab a (Nat.mem_divisors.mpr ⟨divides,by decide⟩) mixed

end RestrictedOrderTable

/- When no odd prime two modulo three divides n, a simple odd component
p contributes no such prime through p+1. Charge its Euler factor for
the exact number of twos in p+1. Repeated primes contribute at most
1+1/p². The finite rational product below bounds every prime set. -/
namespace RestrictedEulerCutoff
open Finset NoTwoModuloThree ThreeFreeEnvelope
open ThreeFreeBalance (cost)
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R13 (rational_unitary_euler two_adic_balance)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def K : ℕ := 1000
def price : ℚ := gain K
def SmallPrimeCondition (n : ℕ) : Prop := ∀p∈n.primeFactors,p≠2 → p≤K → p%3≠2
def allowed (p : ℕ) : Prop := ∀q∈(p+1).primeFactorsList,q≠2 → q%3≠2
instance (p : ℕ) : Decidable (allowed p) := by unfold allowed;infer_instance
def score (p : ℕ) : ℚ :=
  if p<K then
    if p=3 then gain 3 else
    if p%3=1 ∧ p.Prime then
      max 1 (max (gain (p^2)/price)
        (if allowed p then gain p/price^(height 16 (p+1)) else 0))
    else 1
  else 1

private theorem price_one : 1≤price:=by norm_num [price,gain,K]
private theorem score_one (p : ℕ) : 1 ≤ score p:=by
  unfold score
  split
  next => split
          next => norm_num [gain]
          next => split <;> simp
  next => rfl

private theorem simple_allowed {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : SmallPrimeCondition n) (small : p<K) (m : p∈n.primeFactors) (one : n.factorization p=1) : allowed p := by
  intro q qm q2
  have d:=Nat.dvd_of_mem_primeFactorsList qm
  have shift:=(Finset.dvd_prod_of_mem (fun x:ℕ=>1+x^n.factorization x) m).trans
    (dvd_of_eq (prod_eq_two_mul hn))
  rw [one,pow_one,Nat.add_comm 1] at shift
  have qp:=Nat.prime_of_mem_primeFactorsList qm
  have nd:=(qp.dvd_mul.mp (d.trans shift)).resolve_left
    (fun e=>q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp e))
  exact h q (Nat.mem_primeFactors.mpr ⟨qp,nd,hn.2.ne'⟩) q2
    ((Nat.le_of_dvd (Nat.succ_pos _) d).trans (by omega))

private theorem factor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h : SmallPrimeCondition n) (m : p∈n.primeFactors.erase 2) :
    gain (p^n.factorization p)≤price^(cost n p)*score p := by
  obtain ⟨p2,mem⟩:=mem_erase.mp m
  have pp:=Nat.prime_of_mem_primeFactors mem
  have ep:=pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  have odd:=pp.odd_of_ne_two p2
  have step : 1≤cost n p:=Nat.prime_two.factorization_pos_of_dvd (Nat.ne_of_gt (by positivity))
    (even_iff_two_dvd.mp (by simpa only [Nat.add_comm 1] using (odd.pow (n:=n.factorization p)).add_one))
  have pad : price≤price^(cost n p):=by simpa using (pow_le_pow_right₀ price_one step)
  have power : p≤p^n.factorization p:=by simpa using (Nat.pow_le_pow_right pp.pos (show 1≤n.factorization p by omega))
  by_cases sm : p<K
  · by_cases th : p=3
    · subst p
      rw [score,if_pos sm,if_pos rfl]
      exact (gain_anti pp.pos power).trans (le_mul_of_one_le_left (gain_pos _) (one_le_pow₀ price_one))
    have residue : p%3=1:=by
      have nonzero : p%3≠0:=fun z=>th (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp
        (Nat.dvd_of_mod_eq_zero z)).symm)
      have no:=h p mem p2 sm.le
      omega
    have valid : p%3=1 ∧ p.Prime:=⟨residue,pp⟩
    by_cases once : n.factorization p=1
    · have ineq : gain p/price^(height 16 (p+1)) ≤ score p:=by
        rw [score,if_pos sm,if_neg th,if_pos valid,if_pos (simple_allowed hn h sm mem once)]
        exact (le_max_right ..).trans (le_max_right ..)
      have pos:=pow_pos (lt_of_lt_of_le zero_lt_one price_one) (height 16 (p+1))
      have upper:=(div_le_iff₀ pos).mp ineq
      simpa only [once,pow_one,cost,Nat.add_comm 1,height_eq,mul_comm (score p)] using upper
    · have ineq : gain (p^2)/price ≤ score p:=by
        rw [score,if_pos sm,if_neg th,if_pos valid]
        exact (le_max_left ..).trans (le_max_right ..)
      have bound:=(div_le_iff₀ (lt_of_lt_of_le zero_lt_one price_one)).mp ineq
      rw [mul_comm (score p)] at bound
      exact (gain_anti (pow_pos pp.pos _) (Nat.pow_le_pow_right pp.pos (show 2≤n.factorization p by omega))).trans
        (bound.trans (mul_le_mul_of_nonneg_right pad (zero_le_one.trans (score_one p))))
  · have base : K≤p^n.factorization p:=(Nat.le_of_not_gt sm).trans power
    exact (gain_anti (by decide : 0<K) base).trans (pad.trans (le_mul_of_one_le_right
      (pow_nonneg (zero_le_one.trans price_one) _) (score_one p)))

private theorem scores (S : Finset ℕ) : ∏p∈S,score p≤∏p∈range K,score p := by
  let ss:=S.filter (fun p=>p<K)
  have same : (∏p∈ss,score p)=∏p∈S,score p:=by
    apply Finset.prod_subset (Finset.filter_subset ..)
    intro p m out
    have big : ¬p<K:=fun e=>out (Finset.mem_filter.mpr ⟨m,e⟩)
    simp [score,big]
  rw [←same]
  exact Finset.prod_le_prod_of_subset_of_one_le (by intro p m;exact mem_range.mpr (mem_filter.mp m).2)
    (fun p _=>zero_le_one.trans (score_one p)) (fun p _ _=>score_one p)

private theorem certificate :
    gain (2^10)*price^60*(∏p∈range K,score p)<2 := by decide +kernel

theorem cutoff {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : SmallPrimeCondition n)
    (small : n.factorization 2≤59) : n=6 := by
  let a:=n.factorization 2
  by_cases low : a≤10
  · have m:=(FixedExponentPrefix.through_thirteen n).mp ⟨hn,by change a≤13;omega⟩
    have tab : ∀x∈FixedExponentPrefix.four,x=6 ∨ 5∈x.primeFactors:=by decide +kernel
    exact (tab n m).resolve_right (fun z=>restr 5 z (by decide) (by decide) (by decide))
  let S:=n.primeFactors.erase 2
  have ap : 0<a:=CensusFamilies.exponent_pos hn
  have m2:=Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ap.ne',hn.2.ne'⟩
  have bal:=two_adic_balance hn (by rwa [←Nat.factorization_def _ Nat.prime_two])
  rw [←Nat.factorization_def _ Nat.prime_two] at bal
  change a+1=∑p∈S,cost n p at bal
  have e2 : gain (2^a)*(∏p∈S,gain (p^n.factorization p))=2:=
    (Finset.mul_prod_erase n.primeFactors (fun p=>gain (p^n.factorization p)) m2).trans (rational_unitary_euler hn)
  have all:=Finset.prod_le_prod (s:=S) (fun p _=>gain_pos (p^n.factorization p)) (fun p m=>factor hn restr m)
  simp only [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,←bal] at all
  have budget:=pow_le_pow_right₀ price_one (show a+1≤60 by dsimp [a];omega)
  have bound:=mul_le_mul budget (scores S) (prod_nonneg fun p _=>zero_le_one.trans (score_one p))
    (pow_nonneg (zero_le_one.trans price_one) _)
  have dyadic:=gain_anti (Nat.two_pow_pos 10) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 10≤a by omega))
  have product:=mul_le_mul dyadic (all.trans bound) (prod_nonneg fun p _=>gain_pos (p^n.factorization p)) (gain_pos _)
  rw [e2] at product
  linarith only [product,certificate]

theorem small_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (other : n≠6)
    (small : n.factorization 2≤59) : ∃p∈n.primeFactors,p≠2 ∧ p≤1000 ∧ p%3=2 := by
  by_contra! absent
  exact other (cutoff hn (fun p m p2 cap=>absent p m p2 cap) small)

end RestrictedEulerCutoff

/- The six-only classification has no bound on the number, its binary
exponent or the size of prime divisors outside the indicated class. -/
namespace RestrictedClassification
open NoTwoModuloThree RestrictedOrderTable

theorem unique {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (restr : Restricted n)
    (small : Small n) : n=6 := by
  have mem:=exponent_bound hn restr small
  have bound : ∀a∈([1,3,7,9,49]:List ℕ),a≤59:=by decide
  exact RestrictedEulerCutoff.cutoff hn (fun p m p2 _=>restr p m p2) (bound _ mem)

theorem alternative {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (other : n≠6) :
    (∃p∈n.primeFactors,p≠2 ∧ p%3=2) ∨
    ∃q∈n.primeFactors,1627≤q ∧ q%24=19 ∧ Even (n.factorization q) ∧ q^2∣n := by
  by_cases restr : Restricted n
  · have escape : ¬ Small n:=fun h=>other (unique hn restr h)
    unfold RestrictedOrderTable.Small at escape
    push Not at escape
    obtain ⟨q,m,res,large⟩:=escape
    have ev:=even_at_nineteen hn restr m res
    have qp:=Nat.prime_of_mem_primeFactors m
    have pos:=qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors m)
    have two : 2≤n.factorization q:=by obtain ⟨j,eq⟩:=ev;omega
    exact Or.inr ⟨q,m,large,res,ev,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr two⟩
  · unfold Restricted at restr
    push Not at restr
    exact Or.inl restr

end RestrictedClassification

#print axioms NoTwoModuloThree.prime_witness
#print axioms RestrictedCoreFiniteness.bound
#print axioms RestrictedCoreFiniteness.squarefree_remainder
#print axioms RestrictedCoreFiniteness.fixed_iff
#print axioms RestrictedOrderTable.exponent_bound
#print axioms RestrictedEulerCutoff.small_prime
#print axioms RestrictedClassification.unique
#print axioms RestrictedClassification.alternative
