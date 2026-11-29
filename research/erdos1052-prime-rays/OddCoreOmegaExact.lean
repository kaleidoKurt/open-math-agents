import UbuwaitsOddExponent

/-! An odd binary exponent a in a unitary perfect number uses at least
Ω(a)−1 factors of the odd powerful core, counted with multiplicity.
We apply the parity-sensitive Mersenne bound to each quotient of consecutive
binary seeds. The normalization, neutral_size, decreasing-prime split,
and multiplicity-preserving count_required are due to @ubuwaits. -/

namespace OddCoreOmega
open Erdos1052.CoreBounds Erdos1052.Core625 Erdos1052.OddExponent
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

private theorem absent_bound {V : Finset ℕ} {a : ℕ} (hv : primeSupport V)
    (ha : 2≤a) (big : ∀p∈V,2^a<p) (div : demands V∣primesProduct V)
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
      twice_oddPart_shift_le ((hv q h).1.odd_of_ne_two (hv q h).2)⟩) (by simpa [primesProduct] using div)
  have weight : abundancy V≤∏q∈R,pathBound q := by simpa [R,Finset.prod_filter,abundancy,gain] using hg
  apply weight.trans
  have reindex : (∏q∈R,pathBound q)=∏j∈R.image t,mersenneFactor j := by
    rw [Finset.prod_image hinj];exact Finset.prod_congr rfl hid
  rw [reindex]
  apply odd_product _ (by omega)
  intro j hj
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
  exact bound q hq

/-- Each proper odd lift of an odd lower exponent at least three must be
charged to a nonunit odd core factor. -/
theorem charged {s f : ℕ} (hs : 3 ≤ s) (os : Odd s) (hf : 3≤f) (ofc : Odd f) :
    ∃A,requiresCore A ∧ A*(2^s+1)=2^(s*f)+1 := by
  have dvd : 2^s+1∣2^(s*f)+1 := by
    simpa only [one_pow,←pow_mul] using ofc.nat_add_dvd_pow_add_pow ((2:ℕ)^s) 1
  let A := (2^(s*f)+1)/(2^s+1)
  let w := s*f-s
  have cap : 3*s ≤ s*f := by nlinarith only [Nat.mul_le_mul_left s hf]
  have ax : A*(2^s+1)=2^(s*f)+1 := Nat.div_mul_cancel dvd
  refine ⟨A,?_,ax⟩
  intro T hp D hd hb
  rintro rfl
  simp only [one_mul] at hd
  have w2 : 2*s≤w := by dsimp [w];omega
  have sx : A*(2^s+1)=2^s*2^w+1 := by
    rw [ax,←pow_add,show s+w=s*f by dsimp [w];omega]
  obtain ⟨eq,large⟩ := neutral_size hp (by omega) w2 sx hd hb
  have absent : 2^(s+1)-1∉T := by
    intro mem
    have pr : (s+1).Prime := Nat.Prime.of_mersenne (by simpa [mersenne] using (hp _ mem).1)
    obtain ⟨j,hj⟩ := pr.odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := os
    omega
  have div : demands T ∣ primesProduct T := hd ▸ dvd_mul_left _ _
  have ub := absent_bound hp (by omega) large div absent
  let X := 2^s
  let E := 2^w
  have low : 2 ≤ s := by omega
  have x4 : (4:ℕ)≤X := Nat.pow_le_pow_right (n:=2) (by decide) low
  have L : X*X≤E := by
    dsimp [X,E]
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have Rx : (4:ℚ)≤X := by exact_mod_cast x4
  have RL : (X:ℚ)*X≤E := by exact_mod_cast L
  have Rq : ((X:ℚ)+1)*A=(E:ℚ)*X+1 := by
    rw [mul_comm ((X:ℚ)+1),mul_comm (E:ℚ)]
    exact_mod_cast sx
  have xp : (2:ℚ)^s=X := by dsimp [X];norm_cast
  have exact_mass : (A:ℚ)*abundancy T=E := by simpa [E] using eq
  unfold oddTail at ub
  rw [pow_add,xp] at ub
  norm_num only [Nat.reducePow,show (2:ℚ)^2=4 by norm_num] at ub
  have dpos : (0:ℚ)<3*((X:ℚ)*4)-8 := by linarith
  have z := (le_div_iff₀ dpos).mp ub
  have zQ := mul_le_mul_of_nonneg_left z (show (0:ℚ)≤A by positivity)
  rw [←mul_assoc,exact_mass] at zQ
  have sl : (E:ℚ)*(3*X-2)≤A*(3*X) := by linarith
  have am := mul_le_mul_of_nonneg_left sl (show (0:ℚ)≤X+1 by positivity)
  have ar : (E:ℚ)*((X:ℚ)-2)≤3*X := by nlinarith only [am,congrArg (fun y : ℚ=>y*(3*X)) Rq]
  have es : (4:ℚ)*X≤E := le_trans (mul_le_mul_of_nonneg_right Rx (by positivity)) RL
  nlinarith [mul_nonneg (show (0:ℚ)≤E by positivity) (show 0≤(X:ℚ)-4 by linarith)]

private theorem layers (fs : List ℕ) {s : ℕ} (hs : 3 ≤ s) (os : Odd s)
    (hf : ∀f∈fs,3≤f ∧ Odd f) :
    ∃As : List ℕ,As.length=fs.length ∧ (∀A∈As,requiresCore A) ∧
      As.prod*(2^s+1)=2^(s*fs.prod)+1 := by
  induction fs generalizing s with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons f fs ih =>
    have ⟨lb,ofc⟩ := hf f List.mem_cons_self
    have ⟨A,req,eq⟩ := charged hs os lb ofc
    have ⟨L,len,rs,prod⟩ := ih (s:=s*f) (hs.trans (Nat.le_mul_of_pos_right _ (by omega)))
      (os.mul ofc) (fun f h=>hf f (List.mem_cons_of_mem _ h))
    refine ⟨A::L,by simp [len],?_,?_⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact req
      · exact rs x h
    · rw [List.prod_cons,show A*L.prod*(2^s+1)=L.prod*(A*(2^s+1)) by ring,eq,prod,List.prod_cons,Nat.mul_assoc]

/-- Beginning at any odd divisor h≥3 of the binary exponent charges the
full remaining factor list. The gcd records additional core budget already
used by σ*(c) and by the seed at h. -/
theorem remaining {n h t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hh : 3≤h) (oh : Odd h)
    (ot : Odd t) (ex : n.factorization 2=h*t) :
    let c := core n
    t.primeFactorsList.length+(c.gcd (oddPart (sigmaU c)*(2^h+1))).primeFactorsList.length
      ≤c.primeFactorsList.length := by
  obtain ⟨co,_,S,_,hp,bal,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd (core n) at co
  change ∀q∈S,q.Prime ∧ ¬q∣2^n.factorization 2*core n at hp
  change sigmaU (2^n.factorization 2*core n)*shifted S=2*(2^n.factorization 2*core n)*primesProduct S at bal
  have ha : 0<n.factorization 2 := ex ▸ Nat.mul_pos (by omega) ot.pos
  obtain ⟨valid,free,small,base⟩ := normalize ha co co.pos.ne' hp bal
  rw [ex] at base
  have hF (p : ℕ) (hf : p∈t.primeFactorsList) : 3≤p ∧ Odd p := by
    have pr := Nat.prime_of_mem_primeFactorsList hf
    have dv := Nat.dvd_of_mem_primeFactorsList hf
    have po : Odd p := by obtain ⟨u,eu⟩ := dv;rw [eu] at ot;exact (Nat.odd_mul.mp ot).1
    exact ⟨by have := pr.two_le;obtain ⟨u,eu⟩:=po;omega,po⟩
  obtain ⟨L,len,required,pe⟩ := layers t.primeFactorsList hh oh hF
  rw [Nat.prod_primeFactorsList ot.pos.ne'] at pe
  let C := oddPart (sigmaU (core n))
  let g := (core n).gcd (C*(2^h+1))
  have eq : L.prod*(C*(2^h+1))*demands S=core n*primesProduct S := by
    rw [show L.prod*(C*(2^h+1))=C*(L.prod*(2^h+1)) by ring,pe]
    exact base
  have bound := count_required L required valid small co.pos.ne' (Nat.gcd_dvd_right (core n) (C*(2^h+1)))
    (fun p h dv=>free p h (dv.trans (Nat.gcd_dvd_left _ _))) eq
  simpa only [len] using bound

/-- Ω counts occurrences, so the estimate applies without any restriction on
ramification or size of the primes in the odd binary exponent. -/
theorem odd_exponent_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (oa : Odd (n.factorization 2)) :
    (n.factorization 2).primeFactorsList.length≤(core n).primeFactorsList.length+1 := by
  let a := n.factorization 2
  change a.primeFactorsList.length≤(core n).primeFactorsList.length+1
  by_cases one : a=1
  · simp [one]
  let p := a.minFac
  have pr : p.Prime := Nat.minFac_prime one
  have dp : p∣a := Nat.minFac_dvd a
  obtain ⟨t,eq⟩ := dp
  have both : Odd p ∧ Odd t := Nat.odd_mul.mp (eq ▸ oa)
  have lb : 3≤p := by have := pr.two_le;obtain ⟨i,ei⟩ := both.1;omega
  have h := remaining hn lb both.1 both.2 eq
  dsimp only at h
  have len := (Nat.perm_primeFactorsList_mul pr.ne_zero both.2.pos.ne').length_eq
  rw [Nat.primeFactorsList_prime pr,List.length_append] at len
  rw [eq]
  simp only [List.length_singleton] at len
  omega

end OddCoreOmega
namespace OddCoreOmega
open Erdos1052.CoreBounds Erdos1052.Core625 Erdos1052.OddExponent

private theorem small_odd_product (K : Finset ℕ) (hK : ∀t∈K,3≤t ∧ Odd t) :
    (∏t∈K,mersenneFactor t) ≤ 16/11 := by
  have large {t : ℕ} (ht : t∈K) (ne : t≠3) : 5≤t ∧ Odd t := by
    obtain ⟨b,ot⟩ := hK t ht
    refine ⟨?_,ot⟩
    obtain ⟨u,e⟩ := ot;omega
  by_cases inK : 3∈K
  · have tail := odd_product (K.erase 3) (s:=5) (by decide)
      (fun t h=>large (Finset.mem_of_mem_erase h) (Finset.mem_erase.mp h).1)
    rw [←Finset.mul_prod_erase K mersenneFactor inK]
    norm_num [mersenneFactor, oddTail] at tail ⊢
    linarith
  · have tail := odd_product K (s:=5) (by decide) (fun t h=>large h (by rintro rfl;exact inK h))
    exact tail.trans (by norm_num [oddTail])

private theorem no_three_tail {T : Finset ℕ} (hp : primeSupport T) (no : 3∉T)
    (hd : demands T∣primesProduct T) : abundancy T ≤ 16/11 := by
  let R := T.filter (fun q=>demand q=1)
  let t := fun q : ℕ=>(1+q).factorization 2
  have hR (q : ℕ) (hq : q∈R) : q∈T ∧ demand q=1 := Finset.mem_filter.mp hq
  have pw (q : ℕ) (hq : q∈R) : 2^t q=1+q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change 2^t q*demand q=1+q at h
    simpa only [(hR q hq).2,mul_one] using h
  have inj : Set.InjOn t R := by
    intro q hq p hp e
    have h := pw q hq
    rw [show t q=t p from e] at h
    have := pw p hp;omega
  have root (q : ℕ) (hq : q∈R) : 3≤t q ∧ Odd (t q) := by
    have p := (hp q (hR q hq).1).1
    have pq := pw q hq
    have z : 2^t q-1=q := by omega
    have ep : (t q).Prime := Nat.Prime.of_mersenne (by simpa [mersenne,z] using p)
    have ne : t q≠2 := by
      intro eq
      rw [eq] at pq
      have u : q=3 := by norm_num at pq;omega
      exact no (u ▸ (hR q hq).1)
    exact ⟨by have := ep.two_le;omega,ep.odd_of_ne_two ne⟩
  have weight := compatible_tail_bound T demand (x:=1) (D:=1) (by decide) (by decide)
    (fun q h=>⟨(hp q h).1,(hp q h).1.one_lt,Nat.ordCompl_pos 2 (by omega),
      twice_oddPart_shift_le ((hp q h).1.odd_of_ne_two (hp q h).2)⟩) (by simpa using hd)
  have bound : abundancy T≤∏q∈R,pathBound q := by simpa [R,Finset.prod_filter,abundancy,gain] using weight
  apply bound.trans
  have eq : (∏q∈R,pathBound q)=∏j∈R.image t,mersenneFactor j := by
    rw [Finset.prod_image inj]
    apply Finset.prod_congr rfl
    intro q hq
    have e : (2:ℚ)^t q=1+q := by exact_mod_cast pw q hq
    unfold pathBound mersenneFactor
    rw [e]
    congr 1 <;> ring
  rw [eq]
  apply small_odd_product
  intro j h
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  exact root q hq

/-- The first lift is charged as well, provided its ordinary support excludes
3 because the complementary factor already contains the initial binary seed 3. -/
theorem first_charge {f A D : ℕ} (hf : 3≤f) (ofc : Odd f) (ax : A*3=2^f+1)
    {T : Finset ℕ} (hp : primeSupport T) (no : 3∉T)
    (hd : A*demands T=D*primesProduct T) : D≠1 := by
  rintro rfl
  simp only [one_mul] at hd
  have dv : demands T∣primesProduct T := hd ▸ dvd_mul_left _ _
  by_cases three : f=3
  · subst f
    norm_num at ax
    have src : (3:ℕ)∣A := by rw [show A=3 by omega]
    exact no (prime_mem_of_dvd hp Nat.prime_three (hd ▸ dvd_mul_of_dvd_left src _))
  by_cases five : f=5
  · subst f
    norm_num at ax
    have src : (11:ℕ)∣A := by rw [show A=11 by omega]
    have elt : 11∈T := prime_mem_of_dvd hp (by decide) (hd ▸ dvd_mul_of_dvd_left src _)
    have d3 : 3∣demands T := (show 3∣demand 11 by decide +kernel).trans (Finset.dvd_prod_of_mem demand elt)
    exact no (prime_mem_of_dvd hp Nat.prime_three (d3.trans dv))
  have high : 7≤f := by obtain ⟨z,ez⟩ := ofc;omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show f≠0 by omega)
  let L : ℚ := 2^v
  have mag : (64:ℚ)≤L := by
    change (2:ℚ)^6≤2^v
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have arith : (A:ℚ)*3=L*2+1 := by
    dsimp [L]
    exact_mod_cast (show A*3=2^v*2+1 by simpa only [pow_succ] using ax)
  have mass : (A:ℚ)*abundancy T=(2:ℚ)^twoCount T := by
    simpa using group_ratio hp (j:=0) (by simpa using hd)
  have lower : 1≤abundancy T := Finset.one_le_prod (fun q _=>gain_one_le q)
  have upper := no_three_tail hp no dv
  by_cases lo : twoCount T<v
  · have smaller : (2:ℚ)^(twoCount T+1)≤L := pow_le_pow_right₀ (by norm_num) lo
    rw [pow_succ,←mass] at smaller
    nlinarith only [smaller,arith,mag,mul_le_mul_of_nonneg_left lower (show (0:ℚ)≤A by positivity)]
  · have bigger : L≤(2:ℚ)^twoCount T := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [←mass] at bigger
    nlinarith only [bigger,arith,mag,mul_le_mul_of_nonneg_left upper (show (0:ℚ)≤A by positivity)]

/-- The complete multiplicity budget for odd a includes the first prime
factor and the core budget already consumed by the initial seed and σ*(c). -/
theorem complete_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (oa : Odd (n.factorization 2)) :
    let c := core n
    (n.factorization 2).primeFactorsList.length+
      (c.gcd (oddPart (sigmaU c)*3)).primeFactorsList.length≤c.primeFactorsList.length := by
  let a := n.factorization 2
  let c := core n
  let C := oddPart (sigmaU c)
  let g := c.gcd (C*3)
  change a.primeFactorsList.length+g.primeFactorsList.length≤c.primeFactorsList.length
  obtain ⟨co,_,S,_,hp,bal,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd c at co
  change ∀q∈S,q.Prime ∧ ¬q∣2^a*c at hp
  change sigmaU (2^a*c)*shifted S=2*(2^a*c)*primesProduct S at bal
  obtain ⟨valid,free,small,base⟩ := normalize oa.pos co co.pos.ne' hp bal
  change C*(2^a+1)*demands S=c*primesProduct S at base
  by_cases one : a=1
  · simp only [one,Nat.primeFactorsList_one,List.length_nil,zero_add]
    exact (Nat.primeFactorsList_sublist_of_dvd (Nat.gcd_dvd_left _ _) co.pos.ne').length_le
  let p := a.minFac
  have pr : p.Prime := Nat.minFac_prime one
  obtain ⟨t,eq⟩ := (Nat.minFac_dvd a : p∣a)
  have both : Odd p ∧ Odd t := Nat.odd_mul.mp (eq ▸ oa)
  have lb : 3≤p := by have := pr.two_le;obtain ⟨j,ej⟩ := both.1;omega
  have hd : 3∣2^p+1 := by simpa only [one_pow] using both.1.nat_add_dvd_pow_add_pow 2 1
  let A := (2^p+1)/3
  have ax : A*3=2^p+1 := Nat.div_mul_cancel hd
  have good (q : ℕ) (m : q∈t.primeFactorsList) : 3≤q ∧ Odd q := by
    have qp := Nat.prime_of_mem_primeFactorsList m
    obtain ⟨v,e⟩ := Nat.dvd_of_mem_primeFactorsList m
    have qo := (Nat.odd_mul.mp (e ▸ both.2)).1
    exact ⟨by have := qp.two_le;obtain ⟨j,ej⟩ := qo;omega,qo⟩
  obtain ⟨F,len,req,prod⟩ := layers t.primeFactorsList lb both.1 good
  rw [Nat.prod_primeFactorsList both.2.pos.ne',←eq] at prod
  have full : A*(F.prod*(C*3))*demands S=c*primesProduct S := by
    rw [show A*(F.prod*(C*3))=C*(F.prod*(A*3)) by ring,ax,prod]
    exact base
  obtain ⟨T,U,d,e,dis,un,de,st,su⟩ := split_support S valid full
  have tS : T⊆S := un ▸ Finset.subset_union_left
  have uS : U⊆S := un ▸ Finset.subset_union_right
  have vt := fun q h=>valid q (tS h)
  have vu := fun q h=>valid q (uS h)
  have no : 3∉T := by
    intro mem
    have cop := free 3 (tS mem)
    have ne : ¬3∣e := fun x=>cop (de ▸ x.trans (dvd_mul_left _ _))
    have threeU : 3∣e*primesProduct U := by
      rw [←su]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
    exact (Finset.disjoint_left.mp dis mem) (prime_mem_of_dvd vu Nat.prime_three ((Nat.prime_three.dvd_mul.mp threeU).resolve_left ne))
  have d1 := first_charge lb both.1 ax vt no st
  have dp : d≠0 := by rintro rfl;apply co.pos.ne';simpa using de.symm
  have ep : e≠0 := by rintro rfl;apply co.pos.ne';simpa using de.symm
  have pd : 0<d.primeFactorsList.length := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil d).mpr (by omega))
  have ub : abundancy U<2 := (Finset.prod_le_prod_of_subset_of_one_le uS
    (fun q _=>zero_le_one.trans (gain_one_le q)) (fun q _ _=>gain_one_le q)).trans_lt small
  have budget := count_required F req vu ub ep (Nat.gcd_dvd_right c (C*3))
    (fun q h x=>free q (uS h) (x.trans (Nat.gcd_dvd_left _ _))) su
  change F.length+g.primeFactorsList.length≤e.primeFactorsList.length at budget
  have l1 := (Nat.perm_primeFactorsList_mul dp ep).length_eq
  rw [List.length_append,de] at l1
  have l2 := (Nat.perm_primeFactorsList_mul pr.ne_zero both.2.pos.ne').length_eq
  rw [Nat.primeFactorsList_prime pr,List.length_append,←eq] at l2
  simp only [List.length_singleton] at l2
  omega

theorem exact_odd_exponent_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (oa : Odd (n.factorization 2)) :
    (n.factorization 2).primeFactorsList.length≤(core n).primeFactorsList.length :=
  (Nat.le_add_right ..).trans (complete_budget hn oa)

end OddCoreOmega
