import Primitive556Release
import Primitive556SecondSieve
/-! The primitive root and its non-five successor part. -/
namespace Primitive556Refined
open Primitive556
open Primitive556Second (cofactor modulus smallOffset)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
set_option exponentiation.threshold 4000
private theorem offset_spec {k : ℕ} (small : k≤19) :
    5^k*smallOffset k%1668=1 ∧ Nat.gcd 1668 (5^k)=1 ∧ smallOffset k%1668=smallOffset k := by
  interval_cases k <;> decide
private theorem split_shift {p : ℕ} (hp : p.Prime) (cls : 3336∣p-1) (neg : ¬5^20∣p+1) :
    ∃k d : ℕ, k≤19 ∧ p+1=2*5^k*d ∧ d%1668=smallOffset k ∧ Nat.Coprime 2 d ∧ Nat.Coprime 5 d := by
  let h := (p+1)/2
  have two : 2*h=p+1 := by dsimp [h];have := hp.pos;omega
  have hpos : 0<h := by omega
  let k := h.factorization 5
  let d := h/5^k
  have five : Nat.Prime 5 := by decide
  have d5 : 5^k∣h := (five.pow_dvd_iff_le_factorization hpos.ne').mpr le_rfl
  have spec : 5^k*d=h := Nat.mul_div_cancel' d5
  have k19 : k≤19 := by
    by_contra! big
    have z : 5^20∣h := (five.pow_dvd_iff_le_factorization hpos.ne').mpr (show 20≤k by omega)
    apply neg
    exact two ▸ dvd_mul_of_dvd_right z 2
  have cp : Nat.Coprime 5 d := Nat.coprime_ordCompl five hpos.ne'
  have odd : Nat.Coprime 2 h := Nat.prime_two.coprime_iff_not_dvd.mpr (by have := hp.pos;omega)
  have cd := Nat.Coprime.of_dvd_right (show d∣h by rw [←spec];exact dvd_mul_left _ _) odd
  have relation : p+1=2*5^k*d := by rw [Nat.mul_assoc,spec,two]
  have md : 5^k*d%1668=1 := by
    have pos := hp.pos
    rw [Nat.mul_assoc] at relation
    omega
  have rr := offset_spec k19
  have eqd : d ≡ smallOffset k [MOD 1668] := Nat.ModEq.cancel_left_of_coprime rr.2.1 (md.trans rr.1.symm)
  exact ⟨k,d,k19,relation,Eq.trans eqd rr.2.2,cd,cp⟩

theorem params {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (e556 : n.factorization 5=556) {p : ℕ} (hp : p.Prime) (div : p∣Z) (neg : ¬5^20∣p+1) :
    ∃k d : ℕ, p.Prime ∧ p∣n ∧ p∣Z ∧ p≠313 ∧ p≠157 ∧ p≠2 ∧ p≠5 ∧
      k≤19 ∧ p+1=2*5^k*d ∧ d%1668=smallOffset k ∧ Nat.Coprime 2 d ∧ Nat.Coprime 5 d := by
  have cop : Nat.Coprime Z 626 := by decide +kernel
  have non : ¬p∣626 := by
    intro hh
    have z := Nat.dvd_gcd div hh
    rw [cop.gcd_eq_one] at z
    exact hp.not_dvd_one z
  have n2 : p≠2 := by rintro rfl;exact non (by decide)
  have n5 : p≠5 := by rintro rfl;exact (by decide +kernel : ¬5∣Z) div
  have n313 : p≠313 := by rintro rfl;exact non (by decide)
  have n157 : p≠157 := by rintro rfl;exact (by decide +kernel : ¬157∣Z) div
  have root : p∣1+5^556 := (show 626*Z=1+5^556 by decide +kernel) ▸ dvd_mul_of_dvd_right div 626
  have seed : p∣625^139+1 := by convert root using 1; decide +kernel
  obtain ⟨q,hq,_,hd,idx⟩ := ComponentOrder.index_prime (b:=625) (u:=139) (by decide) hp n2 seed non
  have eq : q=139 := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 139)).mp hd
  subst q
  have eight : 8∣p-1 :=
    (FiveSeedValuation.order_of_seed (r:=2) (u:=139) hp n2 root).2
  obtain ⟨hP,_,equation⟩ := setup hn hs
  have orig : p∣1+5^(n.factorization 5) := e556 ▸ root
  have ev : Even (n.factorization 5) := e556 ▸ (by decide : Even 556)
  have mod3 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue hP equation ev hp n2 orig
  have three : 3∣p-1 := by omega
  have co : Nat.Coprime 24 139 := by decide
  have no24 : 24∣p-1 := (by decide : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd eight three
  have cls : 3336∣p-1 := co.mul_dvd_of_dvd_of_dvd no24 idx
  have hd : p∣n := by
    obtain ⟨_,_,_,_,_,_,seed,_⟩ := facts hP (hK5 _) equation
    have m := seed p hp n2 (by simpa using n5) orig
    exact (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp m).1)).2.1
  obtain ⟨k,d,k19,relation,eqd,cd,cp⟩ := split_shift hp cls neg
  exact ⟨k,d,hp,hd,div,n313,n157,n2,n5,k19,relation,eqd,cd,cp⟩


private theorem signProd (L : List ℕ) (same : ∀q∈L,modulus∣q+1) :
    L.prod%modulus=1 ∨ L.prod%modulus=modulus-1 := by
  have mv : modulus=95367431640625 := by decide
  induction L with
  | nil => decide
  | cons p L ih =>
    have r := same p (by simp)
    have pp : p%modulus=modulus-1 := by rw [mv] at *;omega
    have hh := ih (fun x hx=>same x (by simp [hx]))
    rw [List.prod_cons,Nat.mul_mod,pp]
    rcases hh with h|h <;> rw [h] <;> decide

private theorem lone_sign {p : ℕ} (div : p∣Z)
    (other : ∀q∈(Z/p).primeFactorsList,modulus∣q+1) :
    p%modulus=cofactor%modulus ∨ p%modulus=modulus-cofactor%modulus := by
  have nz : Z≠0 := by decide +kernel
  have eq := Nat.div_mul_cancel div
  have nn : Z/p≠0 := by intro z;rw [z,Nat.zero_mul] at eq;exact nz eq.symm
  have sig := signProd _ other
  rw [Nat.prod_primeFactorsList nn] at sig
  have md := congrArg (fun v : ℕ=>v%modulus) eq
  change (Z/p*p)%modulus=Z%modulus at md
  rw [Nat.mul_mod] at md
  have zp : Z%modulus=cofactor%modulus := by decide +kernel
  rw [zp] at md
  rcases sig with h|h
  · left;simpa [h] using md
  · right
    have spec : modulus=95367431640625 := by decide
    have num : cofactor%modulus=152344140001 := by decide +kernel
    rw [h] at md
    have mt : ((modulus-1)*(p%modulus)+p%modulus)%modulus=0 := by
      have mul : (modulus-1)*(p%modulus)+p%modulus=modulus*(p%modulus) := by
        rw [←Nat.succ_mul]
        rfl
      rw [mul,Nat.mul_mod_right]
    rw [Nat.add_mod,md,Nat.mod_mod] at mt
    rw [num,spec] at mt ⊢
    have le := Nat.mod_lt p (by decide : 0<95367431640625)
    omega

private theorem roots {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (he : n.factorization 5=556) : 313∣n ∧ 157∣n := by
  obtain ⟨hP,_,equation⟩ := setup hn hs
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP (hK5 _) equation
  have z : 313∣1+5^(n.factorization 5) := by rw [he];decide +kernel
  have a := seed 313 (by norm_num) (by decide) (by decide) z
  have b := child 157 (by norm_num) (by decide) (by decide) 313 a (by decide)
  exact ⟨(Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp a).1)).2.1,
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp b).1)).2.1⟩


def extendedDivisor (n D : ℕ) : ℕ :=
  2^(padicValNat 2 n)*5^556*((2^(padicValNat 2 n)+1)/5^((2^(padicValNat 2 n)+1).factorization 5))*
    ((1+5^556)/2)*(12403*D)

private theorem unique_factor {n p k d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (he : n.factorization 5=556)
    (hp : p.Prime) (hd : p∣n) (n313 : p≠313) (n157 : p≠157) (n2 : p≠2) (n5 : p≠5)
    (rel : p+1=2*5^k*d) (cd : Nat.Coprime 2 d) (cf : Nat.Coprime 5 d) :
    extendedDivisor n d∣n := by
  have fixed := roots hn hs he
  have raw := FiveRemainder.known_shift_product (k:=12403*d) hn hs ({p,313,157}:Finset ℕ) ?_
    ((by decide : Nat.Coprime 2 12403).mul_right cd) ((by decide : Nat.Coprime 5 12403).mul_right cf) ?_
  · simpa only [extendedDivisor,he] using raw
  · intro r h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨hp,n2,n5,hd⟩
    · exact ⟨by decide,by decide,by decide,fixed.1⟩
    · exact ⟨by decide,by decide,by decide,fixed.2⟩
  · rw [Finset.prod_insert (by simp [n313,n157]),Finset.prod_insert (by decide : 313∉({157}:Finset ℕ)), Finset.prod_singleton,rel]
    exact ⟨8*5^k,by ring⟩

private theorem pair_factor {n p k d q j t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) (he : n.factorization 5=556)
    (hp : p.Prime) (hd : p∣n) (n313 : p≠313) (n157 : p≠157) (n2 : p≠2) (n5 : p≠5)
    (rel : p+1=2*5^k*d) (cd : Nat.Coprime 2 d) (cf : Nat.Coprime 5 d)
    (hq : q.Prime) (hqD : q∣n) (q313 : q≠313) (q157 : q≠157) (q2 : q≠2) (q5 : q≠5)
    (qrel : q+1=2*5^j*t) (cq : Nat.Coprime 2 t) (fq : Nat.Coprime 5 t) (diff : p≠q) :
    extendedDivisor n (d*t)∣n := by
  have fixed := roots hn hs he
  have raw := FiveRemainder.known_shift_product (k:=12403*(d*t)) hn hs ({p,q,313,157}:Finset ℕ) ?_
    ((by decide : Nat.Coprime 2 12403).mul_right (cd.mul_right cq))
    ((by decide : Nat.Coprime 5 12403).mul_right (cf.mul_right fq)) ?_
  · simpa only [extendedDivisor,he] using raw
  · intro r h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨hp,n2,n5,hd⟩
    · exact ⟨hq,q2,q5,hqD⟩
    · exact ⟨by decide,by decide,by decide,fixed.1⟩
    · exact ⟨by decide,by decide,by decide,fixed.2⟩
  · rw [Finset.prod_insert (by simp [diff,n313,n157]),Finset.prod_insert (by simp [q313,q157]),
      Finset.prod_insert (by decide : 313∉({157}:Finset ℕ)), Finset.prod_singleton,rel,qrel]
    exact ⟨16*5^k*5^j,by ring⟩

theorem multiplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=5) (he : n.factorization 5=556) :
    ∃D : ℕ, 10000000000000≤D ∧ extendedDivisor n D∣n := by
  obtain ⟨p,k,d,hp,hd,div,n313,n157,n2,n5,k4,rel,md,cd,cf⟩ := Primitive556.population hn hs he
  have md' : d%1668=smallOffset k := by
    have same (i : ℕ) (sm : i≤4) : offset i=smallOffset i := by interval_cases i <;> decide
    exact md.trans (same _ k4)
  by_cases ex : ∃q∈(Z/p).primeFactorsList, ¬modulus∣q+1
  · obtain ⟨q,mem,neg⟩ := ex
    have hq := Nat.prime_of_mem_primeFactorsList mem
    have qdiv := Nat.dvd_of_mem_primeFactorsList mem
    have qZ := qdiv.trans (Nat.div_dvd_of_dvd div)
    have raw := FiveRemainder.two_seed_product hn hs
    dsimp only at raw
    rw [he] at raw
    have big : Z∣n := (dvd_mul_of_dvd_right (show Z∣(1+5^556)/2 from ⟨313,by decide +kernel⟩) _).trans raw
    have diff : p≠q := by
      rintro rfl
      have sq : p^2∣Z := by
        rw [pow_two,←Nat.div_mul_cancel div]
        exact Nat.mul_dvd_mul qdiv (dvd_refl _)
      exact n5 ((hs p).mp ⟨hp,n2,sq.trans big⟩)
    obtain ⟨j,t,_,qd,_,q313,q157,q2,q5,sm,qrel,qmd,cq,fq⟩ :=
      params hn hs he hq qZ neg
    have low := Primitive556.bound hp div k4 rel md
    have low2 := Primitive556Second.bound hq qZ sm qrel qmd
    refine ⟨d*t,?_,pair_factor hn hs he hp hd n313 n157 n2 n5 rel cd cf hq qd q313 q157 q2 q5 qrel cq fq diff⟩
    exact le_trans (by decide : 10000000000000≤13664257*854017) (Nat.mul_le_mul low low2)
  · have sg := lone_sign div (fun q hm=>not_not.mp (fun hz=>ex ⟨q,hm,hz⟩))
    exact ⟨d,Primitive556Second.lone_bound k4 rel md' sg,unique_factor hn hs he hp hd n313 n157 n2 n5 rel cd cf⟩

theorem number_digits {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5) (he : n.factorization 5=556)
    (binary : 2^422*((2^422+1)/5) ≤
      2^(padicValNat 2 n)*((2^(padicValNat 2 n)+1)/5^((2^(padicValNat 2 n)+1).factorization 5))) :
    10^1047<n := by
  obtain ⟨d,lo,dvd⟩ := multiplier hn hs he
  have z := Nat.mul_le_mul
    (Nat.mul_le_mul_right ((1+5^556)/2) (Nat.mul_le_mul_right (5^556) binary))
    (Nat.mul_le_mul_left 12403 lo)
  have exactN : 10^1047 < 2^422*((2^422+1)/5)*5^556*((1+5^556)/2)*(12403*10000000000000) := by decide +kernel
  apply lt_of_lt_of_le exactN (le_trans _ (Nat.le_of_dvd hn.2 dvd))
  unfold extendedDivisor
  simpa only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using z

end Primitive556Refined
