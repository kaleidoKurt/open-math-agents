import CoreInterpolation
import CoreMersenneRoot

/-! Mersenne primes forced simultaneously by all proper divisors of an odd
exponent ratio. Their binary shift valuations fit in the difference between
the two exponents. The ratio is in particular deficient as an ordinary integer.
-/
namespace CoreRatioDivisors
open CorePair

private def mark (a d : ℕ) := 2^(a*d+1)-1

/-- Each proper divisor requires its own prime in the difference of the two numbers. -/
theorem divisor_prime {n m a k d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : core n=core m)
    (na : n.factorization 2=a) (ma : m.factorization 2=a*k) (ha : 2≤a)
    (ok : Odd k) (hd : d∈k.properDivisors) :
    (a*d+1).Prime ∧ (2^(a*d+1)-1).Prime ∧ 2^(a*d+1)-1∣m ∧ ¬2^(a*d+1)-1∣n := by
  obtain ⟨dk,lt⟩ := Nat.mem_properDivisors.mp hd
  have dp := Nat.pos_of_dvd_of_pos dk ok.pos
  obtain ⟨l,hl,lc,lb,nl,_⟩ := CoreInterpolation.interpolate hn hm same (by omega)
    (by simpa [na] using ma : m.factorization 2=n.factorization 2*k) ok dk
  rw [na] at lb
  obtain ⟨v,hv⟩ := dk
  have ov := (Nat.odd_mul.mp (hv ▸ ok)).2
  have v1 : 1<v := by
    by_contra! low
    have eq : v=1 := by have := ov.pos;omega
    rw [eq,Nat.mul_one] at hv
    omega
  have z : m.factorization 2=a*d*v := by rw [ma,hv,Nat.mul_assoc]
  have hab : 2≤a*d := ha.trans (Nat.le_mul_of_pos_right a dp)
  obtain ⟨_,index,pr,div,fresh⟩ := CoreMersennePath.fresh_mersenne hl hm (lc.trans same) lb z hab ov v1
  exact ⟨index,pr,div,fun h=>fresh (h.trans nl)⟩

private theorem binary_budget {n m a b : ℕ} {V : Finset ℕ} (e : Extension n m a b V) :
    (∑p∈V,(1+p).factorization 2)≤b-a := by
  have pos : 0<down V := Finset.prod_pos fun p h=>(e.valid p h).1.pos
  have no : ¬2∣down V := by
    intro h
    obtain ⟨p,hp,dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).1 h
    exact (e.valid p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (e.valid p hp).1).mp dv).symm
  have ud : up V ∣2^(b-a)*down V := e.arithmetic ▸ dvd_mul_left _ _
  have le := (Nat.factorization_le_iff_dvd
    (show up V≠0 from (Finset.prod_pos (fun p (_ : p∈V)=>by omega : ∀p∈V,0<1+p)).ne')
    (Nat.mul_pos (by positivity) pos).ne').2 ud 2
  unfold up at le
  rw [Nat.factorization_prod_apply (fun p (_ : p∈V)=>by omega),Nat.factorization_mul
    (by positivity) pos.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same,add_zero] at le
  exact le

/-- Charge each compulsory Mersenne factor its full valuation at two. -/
theorem weighted_divisors {n m a k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : core n=core m)
    (na : n.factorization 2=a) (ma : m.factorization 2=a*k) (ha : 2≤a)
    (ok : Odd k) (big : 1<k) :
    (∑d∈k.properDivisors,(a*d+1))≤a*k-a := by
  have ab : a<a*k := by simpa using Nat.mul_lt_mul_of_pos_left big (by omega : 0<a)
  have seed : 2^a+1∣2^(a*k)+1 := by simpa only [one_pow,←pow_mul] using ok.nat_add_dvd_pow_add_pow (2^a) 1
  obtain ⟨V,e⟩ := ordinary_extension hn hm same na ma (by omega) ab seed
  have inside : k.properDivisors.image (mark a)⊆V := by
    intro p h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ip,pr,dv,fresh⟩ := divisor_prime hn hm same na ma ha ok hd
    change (mark a d).Prime at pr
    change mark a d∣m at dv
    rw [e.number] at dv
    rcases pr.dvd_mul.mp dv with lhs|rhs
    · rcases pr.dvd_mul.mp lhs with pw|bad
      · have two := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow pw)
        have large : (2:ℕ)^2 ≤ 2^(a*d+1) := Nat.pow_le_pow_right (by decide : 0<2) ip.two_le
        norm_num1 at large
        unfold mark at two
        omega
      · exact (fresh bad).elim
    · obtain ⟨p,hp,hdiv⟩ := (pr.prime.dvd_finsetProd_iff id).mp rhs
      rwa [(Nat.prime_dvd_prime_iff_eq pr (e.valid p hp).1).mp hdiv]
  have sh (d : ℕ) : 1+mark a d=2^(a*d+1) := by unfold mark;have := Nat.one_le_pow (a*d+1) 2 (by decide);omega
  have inj : Function.Injective (mark a) := by
    intro d t h
    have eq : 2^(a*d+1)=2^(a*t+1) := by rw [←sh,←sh,h]
    have he := Nat.pow_right_injective (by decide : 2≤2) eq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<a) (by omega)
  calc
    _ = ∑d∈k.properDivisors,(1+mark a d).factorization 2 := by
      apply Finset.sum_congr rfl
      intro d _
      rw [sh,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
    _ = ∑p∈k.properDivisors.image (mark a),(1+p).factorization 2 :=
      (Finset.sum_image (s:=k.properDivisors) (f:=fun p : ℕ=>(1+p).factorization 2) (fun _ _ _ _ h=>inj h)).symm
    _ ≤ ∑p∈V,(1+p).factorization 2 := Finset.sum_le_sum_of_subset inside
    _ ≤ _ := binary_budget e

/-- The proper divisors sum to strictly less than k-1. -/
theorem deficient {n m a k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : core n=core m)
    (na : n.factorization 2=a) (ma : m.factorization 2=a*k) (ha : 2≤a)
    (ok : Odd k) (big : 1<k) :
    (∑d∈k.properDivisors,d)<k-1 := by
  have bound := weighted_divisors hn hm same na ma ha ok big
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at bound
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at bound
  have hp : 0<k.properDivisors.card := Finset.card_pos.mpr ⟨1,Nat.one_mem_properDivisors_iff_one_lt.mpr big⟩
  have hmul : a*(k-1)=a*k-a := by rw [Nat.mul_sub,Nat.mul_one]
  rw [←hmul] at bound
  exact Nat.lt_of_mul_lt_mul_left (by omega : a*(∑d∈k.properDivisors,d)<a*(k-1))

end CoreRatioDivisors
#print axioms CoreRatioDivisors.divisor_prime
#print axioms CoreRatioDivisors.weighted_divisors
#print axioms CoreRatioDivisors.deficient
