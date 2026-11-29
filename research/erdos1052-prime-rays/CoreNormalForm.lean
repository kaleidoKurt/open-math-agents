import FixedCoreTriplingRelease

/-! Deterministic absorption of the fixed odd powerful component. Two
multiplicative products separately keep the terminal and ordinary factors.
The general descending closure and largest-prime test are due to Maciejewski
and @ubuwaits respectively. -/
namespace CoreNormalForm
open CorePair

private theorem smaller {p q : ℕ} (hp : p.Prime) (big : 3≤p) (m : q∈(p+1).primeFactorsList) :
    q<p := by
  let r := (p+1)/2
  have eq : p+1=2*r := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    dsimp [r];omega
  have hq := Nat.prime_of_mem_primeFactorsList m
  have dv := Nat.dvd_of_mem_primeFactorsList m
  rw [eq] at dv
  rcases hq.dvd_mul.mp dv with a|a
  · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp a;omega
  · have := Nat.le_of_dvd (show 0<r by omega) a;omega

/-- In record mode an ordinary prime is retained throughout its descendants;
in terminal mode only 2 and primes of the powerful core are retained. -/
def atom (c : ℕ) (record : Bool) (p : ℕ) : ℕ :=
  if _h : p.Prime ∧ 3≤p ∧ ¬p∣c then
    (if record then p else 1)*((p+1).primeFactorsList.attach.map (fun q=>atom c record q.val)).prod
  else if record then 1 else p
termination_by p
decreasing_by exact smaller _h.1 _h.2.1 q.property

def evaluate (c : ℕ) (record : Bool) (m : ℕ) : ℕ :=
  (m.primeFactorsList.map (atom c record)).prod

private theorem atom_pos (c : ℕ) (record : Bool) (p : ℕ) (pos : 0<p) : 0<atom c record p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rw [atom]
    split
    next cond =>
      apply Nat.mul_pos (by split <;> omega)
      apply List.prod_pos
      intro z hz
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hz
      exact ih q.val (smaller cond.1 cond.2.1 q.property) (Nat.pos_of_mem_primeFactorsList q.property)
    next => split <;> omega

theorem positive (c : ℕ) (r : Bool) (n : ℕ) : 0<evaluate c r n := by
  apply List.prod_pos
  intro z hz
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp hz
  exact atom_pos c r p (Nat.pos_of_mem_primeFactorsList h)

theorem mul (c : ℕ) (r : Bool) {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    evaluate c r (x*y)=evaluate c r x*evaluate c r y := by
  have perm := (Nat.perm_primeFactorsList_mul hx.ne' hy.ne').map (atom c r)
  simpa [evaluate,List.map_append,List.prod_append] using perm.prod_eq

theorem finprod {ι : Type*} (c : ℕ) (r : Bool) (S : Finset ι) (f : ι→ℕ)
    (positive : ∀x∈S,0<f x) :
    evaluate c r (∏x∈S,f x)=∏x∈S,evaluate c r (f x) := by
  classical
  induction S using Finset.induction with
  | empty => simp [evaluate]
  | insert p S h ih =>
    simp only [Finset.prod_insert h]
    rw [mul c r (positive p (by simp)) (Finset.prod_pos (fun q hq=>positive q (by simp [hq]))),
      ih (fun q hq => positive q (by simp [hq]))]

theorem prime_step {c p : ℕ} (r : Bool) (pr : p.Prime) (p2 : p≠2) (pc : ¬p∣c) :
    evaluate c r p=(if r then p else 1)*evaluate c r (1+p) := by
  have b : 3≤p := by have := pr.two_le;omega
  rw [evaluate,Nat.primeFactorsList_prime pr,List.map_singleton,List.prod_singleton,atom,
    dif_pos ⟨pr,b,pc⟩,List.attach_map_val]
  rw [Nat.add_comm 1];rfl

private theorem stop {c p : ℕ} (r : Bool) (_pr : p.Prime) (ready : p=2 ∨ p∣c) :
    atom c r p=if r then 1 else p := by
  rw [atom,dif_neg]
  rintro ⟨_,b,pc⟩
  rcases ready with h|h
  · omega
  · exact pc h

private theorem at_core (c : ℕ) (r : Bool) (pos : 0<c) :
    evaluate c r c=if r then 1 else c := by
  have term (p : ℕ) (h : p∈c.primeFactorsList) := stop r (Nat.prime_of_mem_primeFactorsList h)
    (Or.inr (Nat.dvd_of_mem_primeFactorsList h))
  unfold evaluate
  cases r with
  | false =>
    have eq : c.primeFactorsList.map (atom c false)=c.primeFactorsList := by
      simpa using (List.map_congr_left (f:=atom c false) (g:=id) (fun p h=>term p h))
    rw [eq,Nat.prod_primeFactorsList pos.ne'];rfl
  | true =>
    have eq : c.primeFactorsList.map (atom c true)=c.primeFactorsList.map (fun _=>1) :=
      List.map_congr_left (fun p h=>term p h)
    rw [eq];simp

private theorem at_two (c : ℕ) (r : Bool) (a : ℕ) :
    evaluate c r (2^a)=if r then 1 else 2^a := by
  have two : evaluate c r 2=if r then 1 else 2 := by
    rw [evaluate,Nat.primeFactorsList_prime Nat.prime_two,List.map_singleton,List.prod_singleton,
      stop r Nat.prime_two (Or.inl rfl)]
  induction a with
  | zero => cases r <;> simp [evaluate]
  | succ a ih => rw [pow_succ,mul c r (by positivity) (by decide),two,ih]; cases r <;> simp

/-- The fixed sigma seed and the binary seed are processed separately.
Recording ordinary factors gives the complete simple support. Recording the
terminal factors gives a second necessary integer equality. -/
theorem balance {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (na : n.factorization 2=a) (ha : 0<a) :
    n=2^a*core n*(evaluate (core n) true (sig (core n))*evaluate (core n) true (2^a+1)) ∧
    evaluate (core n) false (sig (core n))*evaluate (core n) false (2^a+1)=2^(a+1)*core n := by
  obtain ⟨S,valid,free,bal,ns⟩ := completion_data hn na ha
  let c := core n
  have pc : 0<c := by change 0<core n; unfold core;apply Finset.prod_pos;intro p hp;exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have su : 0<sig c := Finset.prod_pos fun _ _=>by omega
  have spu : 0<up S := Finset.prod_pos fun _ _=>by omega
  have spd : 0<down S := Finset.prod_pos fun p h=>(valid p h).1.pos
  have run (r : Bool) :
      evaluate c r (sig c)*evaluate c r (2^a+1)=
      if r then down S else 2^(a+1)*c := by
    let f := evaluate c r
    let A := ∏p∈S,f (1+p)
    have ap : 0<A := Finset.prod_pos (fun p _=>positive c r _)
    have au : f (up S)=A := finprod c r S (1+·) (fun _ _=>by omega)
    have ad : f (down S)=(if r then down S else 1)*A := by
      rw [show f (down S)=∏p∈S,f p from finprod c r S id (fun p h=>(valid p h).1.pos)]
      calc
        _ = ∏p∈S,((if r then p else 1)*f (1+p)) :=
          Finset.prod_congr rfl fun p h=>prime_step r (valid p h).1 (valid p h).2 (free p h)
        _ = _ := by rw [Finset.prod_mul_distrib]; cases r <;> simp [A,down]
    have h := congrArg f bal
    change f (((2^a+1)*sig c)*up S)=f ((2*(2^a*c))*down S) at h
    have e2 : f 2=if r then 1 else 2 := by simpa [f] using at_two c r 1
    dsimp only [f] at h
    rw [mul c r (Nat.mul_pos (show 0<2^a+1 by positivity) su) spu,mul c r (show 0<2^a+1 by positivity) su,
      mul c r (by positivity : 0<2*(2^a*c)) spd,mul c r (by decide : 0<2) (by positivity : 0<2^a*c),
      mul c r (by positivity : 0<2^a) pc] at h
    change f (2^a+1)*f (sig c)*f (up S)=f 2*(f (2^a)*f c)*f (down S) at h
    rw [au,ad,e2] at h
    dsimp only [f] at h
    rw [at_two c r a,at_core c r pc] at h
    apply Nat.eq_of_mul_eq_mul_right ap
    cases r <;> simpa [f,pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h
  constructor
  · rw [run true];exact ns
  · exact run false


def candidate (c a : ℕ) := 2^a*c*(evaluate c true (sig c)*evaluate c true (2^a+1))

/-- The entire rooted part supplied by the fixed sigma seed is independent
of a. Both ordinary parts are squarefree and are disjoint as prime supports. -/
theorem unique_ownership {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (na : n.factorization 2=a) (ha : 0<a) :
    let x := evaluate (core n) true (sig (core n))
    let y := evaluate (core n) true (2^a+1)
    x.Coprime y ∧ Squarefree x ∧ Squarefree y := by
  let c := core n
  obtain ⟨S,valid,_,_,ds⟩ := completion_data hn na ha
  -- Keep the original core fixed while cancelling the common base.
  have evalEq : 2^a*c*down S=2^a*c*(evaluate c true (sig c)*evaluate c true (2^a+1)) :=
    ds.symm.trans (balance hn na ha).1
  have pc : 0<c := by
    unfold c core
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have de := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (show 0<2^a by positivity) pc) evalEq
  have sq : Squarefree (down S) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime _ (fun p h=>(valid p h).1.squarefree)
    intro p hp q hq ne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (valid p hp).1 (valid q hq).1).mpr ne)
  rw [de] at sq
  exact Nat.squarefree_mul_iff.mp sq

/-- An exact test requiring a single explicitly constructed candidate. -/
theorem exists_iff (c a : ℕ) (ha : 0<a) :
    (∃n,Erdos1052.IsUnitaryPerfect n ∧ CorePair.core n=c ∧ n.factorization 2=a) ↔
      Erdos1052.IsUnitaryPerfect (candidate c a) ∧ CorePair.core (candidate c a)=c ∧
        (candidate c a).factorization 2=a := by
  constructor
  · rintro ⟨n,hn,hc,ne⟩
    have e := (balance hn ne ha).1
    rw [hc] at e
    change n=candidate c a at e
    exact e ▸ ⟨hn,hc,ne⟩
  · exact fun h=>⟨_,h⟩

end CoreNormalForm
