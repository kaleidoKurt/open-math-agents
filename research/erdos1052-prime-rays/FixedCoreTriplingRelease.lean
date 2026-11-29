import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! Comparison of binary exponents for two unitary perfect numbers with the
same odd powerful core. The original-number decomposition and maximal-prime
cancellation are due to @ubuwaits. The latter builds on @adammcarter's
unitary divisor product formula. -/
namespace CorePair
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main
set_option maxHeartbeats 600000
def core (n : ℕ) := ∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p^n.factorization p
def up (S : Finset ℕ) := ∏p∈S,(1+p)
def down (S : Finset ℕ) := ∏p∈S,p
def sig (n : ℕ) := ∏p∈n.primeFactors,(1+p^n.factorization p)
def Valid (S : Finset ℕ) := ∀p∈S,p.Prime ∧ p≠2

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

theorem completion_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {a : ℕ} (eq : n.factorization 2=a)
    (ha : 0<a) : ∃S : Finset ℕ, Valid S ∧ (∀p∈S,¬p∣core n) ∧
      (2^a+1)*sig (core n)*up S=2*(2^a*core n)*down S ∧ n=2^a*core n*down S := by
  obtain ⟨hc,_,S,_,ps,bal,val,_⟩ := decompose hn
  change Odd (core n) at hc
  change (∏p∈(2^(n.factorization 2)*core n).primeFactors,
    (1+p^(2^(n.factorization 2)*core n).factorization p))*up S=2*(2^(n.factorization 2)*core n)*down S at bal
  rw [eq,sigma_power_two_times ha hc hc.pos.ne'] at bal
  refine ⟨S,?_,?_,bal,?_⟩
  · intro p hp
    obtain ⟨pr,nd⟩ := ps p hp
    refine ⟨pr,?_⟩
    rintro rfl
    exact nd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : n.factorization 2≠0)) _)
  · intro p hp h
    exact (ps p hp).2 (dvd_mul_of_dvd_right h _)
  · simpa only [eq,core,down] using val

private theorem decomp (S T : Finset ℕ) (f : ℕ→ℕ) :
    (∏p∈S,f p)=(∏p∈S\T,f p)*(∏p∈S∩T,f p) := by
  have e : S\(S∩T)=S\T := by ext p;simp
  rw [←e,Finset.prod_sdiff Finset.inter_subset_left]

private theorem dv_mem {p : ℕ} {S : Finset ℕ} (pr : p.Prime) (s : Valid S) (dv : p∣down S) : p∈S := by
  obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff (fun q : ℕ=>q)).mp dv
  have eq := (Nat.prime_dvd_prime_iff_eq pr (s q hq).1).mp d
  rwa [eq]

private theorem cancel_common {S T : Finset ℕ} {R H : ℕ} (ps : Valid S)
    (bal : R*up T*down S=H*up S*down T) :
    R*up (T\S)*down (S\T)=H*up (S\T)*down (T\S) := by
  let I := S∩T
  have pos : 0<up I*down I := Nat.mul_pos (Finset.prod_pos (fun q _=>by omega))
    (Finset.prod_pos (fun q h=> (ps q (Finset.mem_inter.mp h).1).1.pos))
  have su : up S=up (S\T)*up I := decomp S T _
  have sd : down S=down (S\T)*down I := decomp S T _
  have tu : up T=up (T\S)*up I := by simpa [up,I,Finset.inter_comm] using decomp T S (1+·)
  have td : down T=down (T\S)*down I := by simpa [down,I,Finset.inter_comm] using decomp T S id
  apply Nat.eq_of_mul_eq_mul_left pos
  rw [su,sd,tu,td] at bal
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bal

private theorem subset {S T : Finset ℕ} {R j : ℕ} (ps : Valid S) (pt : Valid T)
    (bal : R*up (T\S)*down (S\T)=2^j*up (S\T)*down (T\S)) : S⊆T := by
  by_contra no
  have non : (S\T).Nonempty := Finset.sdiff_nonempty.mpr no
  let p := (S\T).max' non
  have m : p∈S\T := Finset.max'_mem _ non
  have pr := ps p (Finset.mem_sdiff.mp m).1
  have dp : p∣2^j*up (S\T)*down (T\S) := bal ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id m) _
  rcases pr.1.dvd_mul.mp dp with a|a
  · rcases pr.1.dvd_mul.mp a with t|t
    · exact pr.2 ((Nat.prime_dvd_prime_iff_eq pr.1 Nat.prime_two).mp (pr.1.dvd_of_dvd_pow t))
    · exact max_not_dvd_shift non (fun q h=>ps q (Finset.mem_sdiff.mp h).1) t
  · exact (Finset.mem_sdiff.mp m).2 (Finset.mem_sdiff.mp (dv_mem pr.1 (fun q h=>pt q (Finset.mem_sdiff.mp h).1) a)).1

private theorem singleton_ratio {p : ℕ} {S : Finset ℕ} (hm : p∈S) :
    (1+p)*down S ≤ p*up S := by
  have le : down (S.erase p)≤up (S.erase p) := Finset.prod_le_prod' (fun _ _=>by omega)
  have ld : p*down (S.erase p)=down S := Finset.mul_prod_erase S id hm
  have lu : (1+p)*up (S.erase p)=up S := Finset.mul_prod_erase S (1+·) hm
  rw [←ld,←lu]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_left (p*(1+p)) le

structure Extension (n m a b : ℕ) (V : Finset ℕ) : Prop where
  valid : Valid V
  arithmetic : ((2^b+1)/(2^a+1))*up V=2^(b-a)*down V
  fresh : ∀p∈V,¬p∣n
  large : ∀p∈V,2^a<p
  seed : ∀p : ℕ,p.Prime → p∣(2^b+1)/(2^a+1) → p∈V
  number : m=2^(b-a)*n*down V

/-- A divisibility comparison of the binary seeds forces inclusion of the
ordinary supports and an exact residual balance on the added primes. -/
theorem ordinary_extension {n m a b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (hc : core n=core m)
    (na : n.factorization 2=a) (mb : m.factorization 2=b) (ha : 0<a) (ab : a<b)
    (seed : 2^a+1∣2^b+1) : ∃V : Finset ℕ,Extension n m a b V := by
  obtain ⟨S,s,_,hs,ns⟩ := completion_data hn na ha
  obtain ⟨T,t,tf,ht,mt⟩ := completion_data hm mb (by omega)
  rw [←hc] at ht mt tf
  let X := 2^a
  let Y := 2^b
  let E := 2^(b-a)
  let Q := (Y+1)/(X+1)
  have Qeq : (X+1)*Q=Y+1 := Nat.mul_div_cancel' seed
  have Eeq : E*X=Y := by dsimp [E,X,Y];rw [←pow_add];congr 1;omega
  have sigpos : 0<sig (core n) := Finset.prod_pos (fun q h => by omega)
  have raw : Q*up T*down S=E*up S*down T := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (show 0<X+1 by positivity) sigpos)
    change (X+1)*sig (core n)*up S=2*(X*core n)*down S at hs
    change (Y+1)*sig (core n)*up T=2*(Y*core n)*down T at ht
    calc
      _ = ((X+1)*Q*sig (core n)*up T)*down S := by ring
      _ = (2*(Y*core n)*down T)*down S := by rw [Qeq,ht]
      _ = E*down T*(2*(X*core n)*down S) := by rw [←Eeq];ring
      _ = _ := by rw [←hs];ring
  have reduced := cancel_common s raw
  have inc := subset s t reduced
  have left : S\T=∅ := Finset.sdiff_eq_empty_iff_subset.mpr inc
  let V := T\S
  have ps : Valid V := fun p h=>t p (Finset.mem_sdiff.mp h).1
  have eq : Q*up V=E*down V := by simpa [left,up,down,V,E] using reduced
  have pu : 0<down V := Finset.prod_pos fun p h=>(ps p h).1.pos
  have qpos : 0<Q := by have := Nat.zero_lt_succ Y;nlinarith
  have big (p : ℕ) (h : p∈V) : X<p := by
    have hh := Nat.mul_le_mul_left Q (singleton_ratio h)
    change Q*((1+p)*down V)≤Q*(p*up V) at hh
    have z : Q*(1+p)≤E*p := by
      apply Nat.le_of_mul_le_mul_right (c:=down V) _ pu
      calc
        _ = Q*((1+p)*down V) := by ring
        _ ≤ Q*(p*up V) := hh
        _ = p*(Q*up V) := by ring
        _ = _ := by rw [eq];ring
    by_contra! no
    have qe : Q≤E := by
      by_contra! smaller
      have w := Nat.mul_le_mul_right p smaller.le
      nlinarith only [w,z,qpos]
    let d := E-Q
    have delta : d+Q=E := Nat.sub_add_cancel qe
    have w := Nat.mul_le_mul_left d no
    rw [←delta] at z Eeq
    nlinarith only [z,Qeq,Eeq,w]
  refine ⟨V,ps,eq,?_,big,?_,?_⟩
  · intro p hp dv
    have mt := Finset.mem_sdiff.mp hp
    have pp := ps p hp
    rw [ns] at dv
    rcases pp.1.dvd_mul.mp dv with dc|ds
    · rcases pp.1.dvd_mul.mp dc with d2|dc
      · exact pp.2 ((Nat.prime_dvd_prime_iff_eq pp.1 Nat.prime_two).mp (pp.1.dvd_of_dvd_pow d2))
      · exact tf p mt.1 dc
    · exact mt.2 (dv_mem pp.1 s ds)
  · intro p pr dv
    have dx : p∣E*down V := eq ▸ dvd_mul_of_dvd_left dv _
    rcases pr.dvd_mul.mp dx with e|e
    · have is2 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow e)
      subst p
      have even : 2∣Y := dvd_pow_self 2 (by omega : b≠0)
      have both : 2∣Y+1 := Qeq ▸ dvd_mul_of_dvd_right dv (X+1)
      omega
    · exact dv_mem pr ps e
  · have ds : down V*down S=down T := Finset.prod_sdiff inc
    change n=X*core n*down S at ns
    change m=Y*core n*down T at mt
    change m=E*n*down V
    calc
      m = Y*core n*down T := mt
      _ = (E*X)*core n*(down V*down S) := by rw [ds,Eeq]
      _ = E*(X*core n*down S)*down V := by ring
      _ = _ := by rw [←ns]

end CorePair


/- If an odd multiple of a binary exponent also occurs at the same odd
powerful core, a factor three in the quotient forces an explicit Cunningham
chain. The smallest case recovers the known pair 60 and 87360. -/
namespace CorePair
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main
set_option maxHeartbeats 500000

def node (x i : ℕ) := 1+2^i*(x-1)

private theorem propagated {n m a b : ℕ} {V : Finset ℕ} (e : Extension n m a b V)
    {w : ℕ} (lo : 1<w) (hi : w≤(2^a)^2) (odd : ¬2∣w)
    (dv : w∣((2^b+1)/(2^a+1))*up V) : w∈V := by
  have src : w∣2^(b-a)*down V := e.arithmetic ▸ dv
  have part (p : ℕ) (pr : p.Prime) (pd : p∣w) : p∈V := by
    rcases pr.dvd_mul.mp (pd.trans src) with h|h
    · have eq := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)
      exact (odd (eq ▸ pd)).elim
    · obtain ⟨q,mq,d⟩ := (pr.prime.dvd_finsetProd_iff id).mp h
      have eq := (Nat.prime_dvd_prime_iff_eq pr (e.valid q mq).1).mp d
      rwa [eq]
  have pr : w.Prime := by
    by_contra no
    have big := e.large _ (part w.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd w))
    have sq := Nat.minFac_sq_le_self (by omega) no
    have lt := Nat.pow_lt_pow_left big (by decide : 2≠0)
    omega
  exact part w pr dvd_rfl

private theorem cyclo {a : ℕ} :
    (2^a+1)*node (2^a) a=2^(3*a)+1 := by
  let x : ℕ := 2^a
  have pos : 0 < x := by dsimp [x];positivity
  have hx : x-1+1=x := by omega
  rw [Nat.mul_comm 3 a,pow_mul]
  change (x+1)*(1+x*(x-1))=x^3+1
  calc
    _ = ((x-1+1)+1)*(1+(x-1+1)*(x-1)) := by rw [hx]
    _ = (x-1+1)^3+1 := by ring
    _ = _ := by rw [hx]

/-- Every term of the explicit chain belongs to the added support. -/
theorem forced_chain {n m a b : ℕ} {V : Finset ℕ} (e : Extension n m a b V)
    (ha : 0<a) (div : node (2^a) a∣(2^b+1)/(2^a+1)) :
    ∀i,0 < i → i ≤ a → node (2^a) i∈V := by
  let x : ℕ := 2^a
  have two : 2≤x := Nat.le_pow ha
  have force (i : ℕ) (lo : 0 < i) (hi : i ≤ a)
      (d : node x i∣((2^b+1)/(2^a+1))*up V) : node x i∈V := by
    have pi : 0<2^i := by positivity
    have le : 2^i≤x := Nat.pow_le_pow_right (by decide : 0<2) hi
    have dd := Nat.mul_le_mul_right (x-1) le
    have sx : x-1+1=x := by omega
    apply propagated e _ _ _ d
    · dsimp [node];nlinarith
    · change 1+2^i*(x-1)≤x^2
      have yy := congrArg (x*·) sx
      change x*(x-1+1)=x*x at yy
      nlinarith only [dd,yy,two]
    · have di : 2∣2^i*(x-1) := dvd_mul_of_dvd_left (dvd_pow_self 2 lo.ne') _
      dsimp [node];omega
  have top := force a ha le_rfl (dvd_mul_of_dvd_left div _)
  have go (j : ℕ) (hj : j<a) : node x (a-j)∈V := by
    induction j with
    | zero => simpa using top
    | succ j ih =>
      have prev := ih (by omega)
      set i := a-(j+1)
      have pp : i+1=a-j := by dsimp [i];omega
      have z : node x (a-j)+1=2*node x i := by rw [←pp];simp only [node,pow_succ];ring
      apply force i (by dsimp [i];omega) (by dsimp [i];omega)
      apply dvd_mul_of_dvd_right _ _
      apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (1+·) prev)
      rw [Nat.add_comm 1,z];exact dvd_mul_left _ _
  intro i hi cap
  have z := go (a-i) (by omega)
  simpa only [Nat.sub_sub_self cap] using z

private theorem eleven : ∀r : Fin 11,r.val≠0 →
    ∃i : Fin 10,(1+2^(i.val+1)*r.val)%11=0 := by decide +kernel

private theorem five_of_chain {a : ℕ} (ha : 10≤a)
    (pr : ∀i,0 < i → i ≤ a → (node (2^a) i).Prime) : 5∣a := by
  let x : ℕ := 2^a
  have high : 1024≤x := Nat.pow_le_pow_right (by decide : 0<2) ha
  have res : (x-1)%11=0 := by
    by_contra no
    obtain ⟨i,cr⟩ := eleven ⟨(x-1)%11,Nat.mod_lt _ (by decide)⟩ no
    let z := node x (i.val+1)
    have prime := pr (i.val+1) (by omega) (by have := i.isLt;omega)
    have hd : 11∣z := by
      apply Nat.dvd_of_mod_eq_zero
      have ce := ((Nat.mod_modEq (x-1) 11).mul_left (2^(i.val+1))).add_left 1
      change (1+2^(i.val+1)*((x-1)%11))%11=z%11 at ce
      exact ce.symm.trans cr
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) prime).mp hd
    have pi : 0<2^(i.val+1) := by positivity
    change 11=1+2^(i.val+1)*(x-1) at eq
    have lower := Nat.mul_le_mul_right (x-1) (show 1≤2^(i.val+1) by omega)
    simp only [one_mul] at lower
    omega
  have mod : 2^a%11=1 := by change x%11=1;omega
  have eq : 2^a ≡ 2^(a%10) [MOD 11] := by
    calc
      _ = 2^(a%10)*(2^10)^(a/10) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(a%10)*1^(a/10) [MOD 11] :=
        (Nat.ModEq.refl _).mul ((show 2^10 ≡ 1 [MOD 11] by decide).pow _)
      _ = _ := by simp
  have table : ∀i : Fin 10,2^i.val%11=1 → i.val=0 := by decide +kernel
  have zero := table ⟨a%10,Nat.mod_lt _ (by decide)⟩ (Eq.trans (Eq.symm eq) mod)
  change a%10=0 at zero
  exact (by decide : 5∣10).trans (Nat.dvd_of_mod_eq_zero zero)

private theorem not_five {a : ℕ} (ha : 0<a) (pr : (node (2^a) a).Prime) : ¬5∣a := by
  rintro ⟨b,rfl⟩
  have bp : 0 < b := by omega
  let y : ℕ := 2^b-1
  have ty : 2^b=y+1 := by
    dsimp [y]
    have h : 0<2^b := by positivity
    omega
  have yp : 0<y := by have := Nat.le_pow (a:=2) bp;omega
  let F := y^2+y+1
  let G := y^8+9*y^7+35*y^6+76*y^5+99*y^4+76*y^3+30*y^2+4*y+1
  have ar : 2^(5*b)=(y+1)^5 := by rw [Nat.mul_comm 5 b,pow_mul,ty]
  have minus : (y+1)^5-1 = y^5+5*y^4+10*y^3+10*y^2+5*y := by
    have eq : (y+1)^5=y^5+5*y^4+10*y^3+10*y^2+5*y+1 := by ring
    omega
  have eq : node (2^(5*b)) (5*b)=F*G := by dsimp [node,F,G];rw [ar,minus];ring
  rw [eq] at pr
  have f1 : 1<F := by dsimp [F];omega
  have g1 : 1<G := by dsimp [G];omega
  have fd : F∣F*G := dvd_mul_right _ _
  rcases (Nat.dvd_prime pr).mp fd with h|h
  · omega
  · nlinarith

theorem exponent_cases {a : ℕ} (ha : 0<a) (p : ∀i,0 < i → i ≤ a → (node (2^a) i).Prime) :
    a=1 ∨ a=2 := by
  by_cases large : 10≤a
  · exact (not_five ha (p a ha le_rfl) (five_of_chain large p)).elim
  have table : ∀b : Fin 10,2<b.val → ∃i : Fin 10,0 < i.val ∧ i.val≤b.val ∧
    ¬(node (2^b.val) i.val).Prime := by decide +kernel
  by_contra! no
  obtain ⟨i,lo,hi,bad⟩ := table ⟨a,by omega⟩ (show 2 < a by omega)
  exact bad (p i.val lo hi)

end CorePair


/- The only pair of unitary perfect numbers with the same odd powerful core
and tripled binary exponent is (60,87360). More generally an odd ratio
divisible by three forces the lower exponent to be exactly two. -/
namespace CorePair
open OMA.R_Erdos1052_erdos_1052_R2 hiding H1 H2 main
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

private theorem cube_factor (a : ℕ) :
    (2^a+1)*node (2^a) a=2^(3*a)+1 := by
  let x : ℕ := 2^a
  have pos : 0 < x := by dsimp [x];positivity
  have h : x-1+1=x := by omega
  rw [Nat.mul_comm 3 a,pow_mul]
  change (x+1)*(1+x*(x-1))=x^3+1
  calc
    _ = ((x-1+1)+1)*(1+(x-1+1)*(x-1)) := by rw [h]
    _ = (x-1+1)^3+1 := by ring
    _ = _ := by rw [h]

theorem odd_triple_multiple {n m a k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : core n=core m)
    (ha : 0 < a) (na : n.factorization 2=a) (mb : m.factorization 2=3*a*k)
    (hk : Odd k) : a=2 := by
  have ab : a<3*a*k := by nlinarith only [ha,Nat.mul_le_mul_left (3*a) hk.pos]
  have first : 2^a+1∣2^(3*a)+1 := ⟨_,(cube_factor a).symm⟩
  have second : 2^(3*a)+1∣2^(3*a*k)+1 := by
    simpa only [one_pow,←pow_mul] using hk.nat_add_dvd_pow_add_pow ((2:ℕ)^(3*a)) 1
  obtain ⟨V,ext⟩ := ordinary_extension hn hm same na mb ha ab (first.trans second)
  have dc : node (2^a) a∣(2^(3*a*k)+1)/(2^a+1) := by
    obtain ⟨t,ht⟩ := second
    exact ⟨t,by rw [ht,←cube_factor,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]⟩
  have chain := forced_chain ext ha dc
  rcases exponent_cases ha (fun i hi hi' => (ext.valid _ (chain i hi hi')).1) with h|h
  · rw [h] at chain
    have p : 3∈V := chain 1 (by decide) (by decide)
    have no := ext.fresh 3 p
    rcases small_two_exponent hn (by omega) with rfl|rfl|rfl <;> exact (no (by decide)).elim
  · exact h

theorem actual_tripling {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : Erdos1052.IsUnitaryPerfect m) (same : core n=core m)
    (triple : m.factorization 2=3*n.factorization 2) :
    n=60 ∧ m=87360 := by
  let a := n.factorization 2
  have ha : 0 < a := by
    by_contra! no
    have na : n.factorization 2=0 := by dsimp [a] at no;omega
    rcases small_two_exponent hn (by omega) with rfl|rfl|rfl
    all_goals revert na;decide +kernel
  have two := odd_triple_multiple (k:=1) hn hm same ha rfl (by simpa using triple) (by decide)
  change n.factorization 2=2 at two
  have old : n=60 := by
    rcases small_two_exponent hn (by omega) with rfl|rfl|rfl
    · revert two;decide +kernel
    · rfl
    · revert two;decide +kernel
  refine ⟨old,?_⟩
  have six : m.factorization 2=6 := by omega
  obtain ⟨V,e⟩ := ordinary_extension hn hm same two six (by decide) (by decide) (by decide)
  let K : Finset ℕ := {7,13}
  have vk : Valid K := by
    intro p hp
    change p∈({7,13}:Finset ℕ) at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> decide
  have eq : V=K := unique_squarefree_completion (u:=13) (v:=16) (by decide)
    e.valid vk e.arithmetic (by decide +kernel)
  have out := e.number
  rw [old,eq] at out
  exact out.trans (by decide +kernel)

private theorem perfect_of_sig {n : ℕ} (pos : 0<n) (e : sig n=2*n) :
    Erdos1052.IsUnitaryPerfect n := by
  have h := sum_udiv_eq_prod pos.ne'
  rw [sum_udiv_eq_sum_proper_add pos.ne'] at h
  change (∑p∈Erdos1052.properUnitaryDivisors n,p)+n=sig n at h
  exact ⟨by rw [e] at h;omega,pos⟩

theorem classification (n m : ℕ) :
    (Erdos1052.IsUnitaryPerfect n ∧ Erdos1052.IsUnitaryPerfect m ∧ core n=core m ∧
      m.factorization 2=3*n.factorization 2) ↔ n=60 ∧ m=87360 := by
  constructor
  · rintro ⟨hn,hm,hc,ht⟩
    exact actual_tripling hn hm hc ht
  · rintro ⟨rfl,rfl⟩
    exact ⟨perfect_of_sig (by decide) (by decide +kernel),perfect_of_sig (by decide) (by decide +kernel),
      by decide +kernel,by decide +kernel⟩

end CorePair
