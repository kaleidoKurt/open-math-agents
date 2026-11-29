import CoreMersennePath

/-! The first possible Mersenne terminal is present in the difference of two
actual same-core supports for every positive odd exponent ratio above one
and for every lower binary exponent at least two. The local path inequality
and its reindexing by terminal exponent follow @ubuwaits's OddExponent
neutral_root_tail. The tail bound below uses spacing two. -/

namespace CoreMersennePath
open CorePair
set_option maxHeartbeats 500000

private def oddTail (t : ℕ) : ℚ := 3*2^t/(3*2^t-8)

private theorem odd_product (K : Finset ℕ) {s : ℕ} (hs : 3 ≤ s)
    (hK : ∀j∈K,s≤j ∧ Odd j) : (∏j∈K,mersenneFactor j)≤oddTail s := by
  induction K using Finset.strongInductionOn generalizing s with
  | _ K ih =>
    have hs0 : (8:ℚ)≤2^s := (show (8:ℚ)=2^3 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hs
    rcases K.eq_empty_or_nonempty with empty|ne
    · subst K
      simp only [Finset.prod_empty,oddTail]
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
    let t := K.min' ne
    have mt := Finset.min'_mem K ne
    have st : s≤t := (hK t mt).1
    have ep : (2:ℚ)^s≤2^t := pow_le_pow_right₀ (by norm_num) st
    have later (j : ℕ) (hj : j∈K.erase t) : t+2≤j ∧ Odd j := by
      obtain ⟨nj,mj⟩ := Finset.mem_erase.mp hj
      have ord : t≤j := Finset.min'_le K j mj
      refine ⟨?_,(hK j mj).2⟩
      obtain ⟨u,hu⟩ := (hK t mt).2
      obtain ⟨v,hv⟩ := (hK j mj).2
      omega
    have hrec := ih (K.erase t) (Finset.erase_ssubset mt) (s:=t+2) (by omega) later
    rw [←Finset.mul_prod_erase K mersenneFactor mt]
    calc
      _ ≤ mersenneFactor t*oddTail (t+2) :=
        mul_le_mul_of_nonneg_left hrec (div_nonneg (by positivity) (by linarith))
      _ ≤ oddTail t := by
        unfold mersenneFactor oddTail
        rw [pow_add,show (2:ℚ)^2=4 by norm_num,div_mul_div_comm,
          div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      _ ≤ oddTail s := by
        unfold oddTail
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem absent_bound {V : Finset ℕ} {a : ℕ} (hv : CorePair.Valid V)
    (ha : 2≤a) (big : ∀p∈V,2^a<p) (div : demands V∣CorePair.down V)
    (absent : 2^(a+1)-1∉V) : abundancy V≤oddTail (a+2) := by
  let R := V.filter (fun q=>demand q=1)
  let t := fun q : ℕ=>(1+q).factorization 2
  have hR (q : ℕ) (hq : q∈R) : q∈V ∧ demand q=1 := Finset.mem_filter.mp hq
  have hpow (q : ℕ) (hq : q∈R) : 2^t q=1+q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2^t q*demand q=1+q at h
    simpa only [(hR q hq).2,mul_one] using h
  have hinj : Set.InjOn t R := by
    intro q hq p hp eq
    have h := hpow q hq
    rw [show t q=t p from eq] at h
    have := hpow p hp
    omega
  have bound (q : ℕ) (hq : q∈R) : a+2≤t q ∧ Odd (t q) := by
    have val : 2^t q-1=q := by have := hpow q hq;omega
    have qb := big q (hR q hq).1
    have gt : a<t q := by
      by_contra! no
      have pw := Nat.pow_le_pow_right (n:=2) (by decide) no
      have hv := hpow q hq
      omega
    have ne : t q≠a+1 := by
      intro e
      rw [e] at val
      exact absent (val ▸ (hR q hq).1)
    have pr : (t q).Prime := Nat.Prime.of_mersenne (by simpa [mersenne,val] using (hv q (hR q hq).1).1)
    exact ⟨by omega,pr.odd_of_ne_two (by omega)⟩
  have hid (q : ℕ) (hq : q∈R) : pathBound q=mersenneFactor (t q) := by
    have e : (2:ℚ)^t q=1+q := by exact_mod_cast hpow q hq
    unfold pathBound mersenneFactor
    rw [e]
    congr 1 <;> ring
  have hg := compatible_tail_bound V demand (x:=1) (D:=1) (by decide) (by decide)
    (fun q h=>⟨(hv q h).1,(hv q h).1.one_lt,Nat.ordCompl_pos 2 (by omega),
      twice_oddPart_shift_le ((hv q h).1.odd_of_ne_two (hv q h).2)⟩) (by simpa [CorePair.down] using div)
  have weight : abundancy V≤∏q∈R,pathBound q := by simpa [R,Finset.prod_filter,abundancy,gain] using hg
  apply weight.trans
  have reindex : (∏q∈R,pathBound q)=∏j∈R.image t,mersenneFactor j := by
    rw [Finset.prod_image hinj];exact Finset.prod_congr rfl hid
  rw [reindex]
  apply odd_product _ (by omega)
  intro j hj
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
  exact bound q hq

/-- A Mersenne prime immediately above the old binary seed must occur among
the new simple primes. The conclusion holds whenever the larger exponent is
at least three times the smaller exponent and the binary seeds divide. -/
theorem required_terminal {n m a b : ℕ} {V : Finset ℕ} (e : Extension n m a b V)
    (ha : 2≤a) (hb : 3*a≤b) (seed : (2^a+1)∣(2^b+1)) : 2^(a+1)-1∈V := by
  by_contra no
  let X := 2^a
  let E := 2^(b-a)
  let Q := (2^b+1)/(2^a+1)
  have qd : (X+1)*Q=2^b+1 := Nat.mul_div_cancel' seed
  have bx : E*X=2^b := by dsimp [E,X];rw [←pow_add];congr 1;omega
  have budget : Q*up V=E*down V := e.arithmetic
  have hd : demands V∣down V := by
    have h := congrArg oddPart budget
    change ordCompl[2] (Q*up V)=ordCompl[2] (2^(b-a)*down V) at h
    rw [Nat.ordCompl_mul,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two] at h
    apply Dvd.dvd.trans _ (Nat.ordCompl_dvd (down V) 2)
    rw [←h]
    apply dvd_mul_of_dvd_right
    rw [show ordCompl[2] (up V)=demands V from oddPart_prod V _]
  have ub := absent_bound e.valid ha e.large hd no
  have pp : 0<down V := Finset.prod_pos (fun q h=>(e.valid q h).1.pos)
  have eq : (Q:ℚ)*abundancy V=E := by
    apply mul_right_cancel₀ (show (down V:ℚ)≠0 by exact_mod_cast pp.ne')
    rw [mul_assoc,show abundancy V*(down V:ℚ)=(up V:ℚ) from abundancy_cross e.valid]
    exact_mod_cast budget
  have x4 : (4:ℕ)≤X := Nat.pow_le_pow_right (n:=2) (by decide) ha
  have L : X*X≤E := by
    dsimp [X,E]
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have Rx : (4:ℚ)≤X := by exact_mod_cast x4
  have RL : (X:ℚ)*X≤E := by exact_mod_cast L
  have Rq : ((X:ℚ)+1)*Q=(E:ℚ)*X+1 := by exact_mod_cast (qd.trans (congrArg (·+1) bx.symm))
  have xp : (2:ℚ)^a=X := by dsimp [X];norm_cast
  unfold oddTail at ub
  rw [pow_add,xp] at ub
  norm_num only [Nat.reducePow,show (2:ℚ)^2=4 by norm_num] at ub
  have dpos : (0:ℚ)<3*((X:ℚ)*4)-8 := by linarith
  have z := (le_div_iff₀ dpos).mp ub
  have zQ := mul_le_mul_of_nonneg_left z (show (0:ℚ)≤Q by positivity)
  rw [←mul_assoc,eq] at zQ
  have sl : (E:ℚ)*(3*X-2)≤Q*(3*X) := by linarith
  have am := mul_le_mul_of_nonneg_left sl (show (0:ℚ)≤X+1 by positivity)
  have ar : (E:ℚ)*((X:ℚ)-2)≤3*X := by nlinarith only [am,congrArg (fun y : ℚ=>y*(3*X)) Rq]
  have es : (4:ℚ)*X≤E := le_trans (mul_le_mul_of_nonneg_right Rx (by positivity)) RL
  nlinarith [mul_nonneg (show (0:ℚ)≤E by positivity) (show 0≤(X:ℚ)-4 by linarith)]

/-- For two original unitary perfect numbers sharing an odd powerful core,
an odd exponent ratio above one forces an even lower exponent and a new
Mersenne prime divisor of the larger number. -/
theorem fresh_mersenne {n m a k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : CorePair.core n=CorePair.core m)
    (na : n.factorization 2=a) (mb : m.factorization 2=a*k) (ha : 2≤a)
    (hk : Odd k) (large : 1<k) :
    Even a ∧ (a+1).Prime ∧ (2^(a+1)-1).Prime ∧ 2^(a+1)-1∣m ∧ ¬2^(a+1)-1∣n := by
  have k3 : 3≤k := by obtain ⟨l,eq⟩ := hk;omega
  have cap : 3*a≤a*k := by nlinarith only [Nat.mul_le_mul_left a k3]
  have seed : 2^a+1∣2^(a*k)+1 := by simpa only [one_pow,←pow_mul] using hk.nat_add_dvd_pow_add_pow ((2:ℕ)^a) 1
  obtain ⟨V,e⟩ := ordinary_extension hn hm same na mb (by omega) (by omega) seed
  have mem := required_terminal e ha cap seed
  have pr := (e.valid _ mem).1
  have ep : (a+1).Prime := Nat.Prime.of_mersenne (by simpa [mersenne] using pr)
  have even : Even a := by obtain ⟨t,et⟩ := ep.odd_of_ne_two (by omega);exact ⟨t,by omega⟩
  exact ⟨even,ep,pr,e.number ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id mem) _,e.fresh _ mem⟩

end CoreMersennePath
