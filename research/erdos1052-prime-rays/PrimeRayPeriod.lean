import Mathlib

/-! # Periodic jumps on an increasing chain of primes

For a chain with p(i+1)+1 = 2^u(i) p(i), no positive jump word can
repeat forever. On one period the affine maps compose to a permutation
modulo the prime at the start of the tail. Its orbit returns to zero,
which would make that prime divide a larger prime.

This extends the constant-jump argument used by @ubuwaits in the event
reduction Erdos1052.erdos_1052.R2.H2.R3 to an arbitrary repeating word.
-/
namespace PrimeRayPeriod

theorem grows (p u : ℕ → ℕ) (oddPrime : ∀ i, 2<p i) (pos : ∀ i, 0<u i)
    (step : ∀ i, p (i+1)+1=2^(u i)*p i) : StrictMono p := by
  apply strictMono_nat_of_lt_succ
  intro i
  have two : 2≤(2:ℕ)^(u i) := Nat.le_pow (pos i)
  have := Nat.mul_le_mul_right (p i) two
  have := step i
  have := oddPrime i
  omega

private theorem return_to_start {α : Type*} [Finite α]
    (z : ℕ → α) (g : α → α) (inj : Function.Injective g)
    (next : ∀ n, z (n+1) = g (z n)) : ∃ t, 0<t ∧ z t=z 0 := by
  have undo (n t : ℕ) (h : z (n+t)=z n) : z t=z 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      apply ih
      apply inj
      simpa only [Nat.succ_add,Nat.succ_eq_add_one,next] using h
  obtain ⟨i,j,hij,eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f:=z) (fun n => Set.mem_univ (z n)) (Set.toFinite Set.univ)
  exact ⟨j-i,by omega,undo i (j-i) (by rwa [show i+(j-i)=j by omega,eq_comm])⟩

theorem no_eventually_periodic (p u : ℕ → ℕ) (prime : ∀ i, (p i).Prime)
    (oddPrime : ∀ i, 2<p i) (pos : ∀ i, 0 < u i)
    (step : ∀ i, p (i+1)+1=2^(u i)*p i)
    (per : ∃ N T, 0<T ∧ ∀ i, u (N+i+T)=u (N+i)) : False := by
  obtain ⟨N,T,Tpos,hper⟩ := per
  let v (i : ℕ) := u (N+i)
  let a (i : ℕ) := p (N+i)
  have period (i : ℕ) : v (i+T)=v i := by simpa [v,Nat.add_assoc] using hper i
  have repeatPeriod (k i : ℕ) : v (k*T+i)=v i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,show k*T+T+i=k*T+i+T by omega,period,ih]
  have s (i : ℕ) : a (i+1)+1=2^(v i)*a i := by simpa [a,v,Nat.add_assoc] using step (N+i)
  have grow : StrictMono a := grows a v (fun i => oddPrime _) (fun i => pos _) s
  let q := a 0
  have qp : q.Prime := prime _
  let : Fact q.Prime := ⟨qp⟩
  have nq : (2 : ZMod q) ≠ 0 := by
    intro eq
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using eq)
    have bound := Nat.le_of_dvd (by decide : 0<2) hd
    exact (Nat.not_le_of_lt (oddPrime _)) bound
  let b (i : ℕ) : ZMod q := a i
  have modstep (i : ℕ) : b (i+1)=2^(v i)*b i-1 := by
    apply eq_sub_iff_add_eq.mpr
    simpa [b] using congrArg (fun h : ℕ => (h : ZMod q)) (s i)
  let block : ℕ → ZMod q → ZMod q := Nat.rec id
    (fun i f x => 2^(v i)*f x-1)
  have blk (i : ℕ) (x : ZMod q) : block (i+1) x=2^(v i)*block i x-1 := rfl
  have inj (i : ℕ) : Function.Injective (block i) := by
    induction i with
    | zero => exact Function.injective_id
    | succ i ih =>
      intro x y h
      rw [blk,blk] at h
      exact ih (mul_left_cancel₀ (pow_ne_zero _ nq) (sub_left_inj.mp h))
  have advance (k i : ℕ) : b (k*T+i)=block i (b (k*T)) := by
    induction i with
    | zero => simp [block]
    | succ i ih =>
      rw [←Nat.add_assoc,modstep,repeatPeriod,ih,blk]
  have walk (k : ℕ) : b ((k+1)*T)=block T (b (k*T)) := by
    simpa [Nat.add_mul] using advance k T
  obtain ⟨t,tp,back⟩ := return_to_start (fun k => b (k*T)) _ (inj T) walk
  have zero : b (t*T)=0 := by
    simpa only [Nat.zero_mul,b,show a 0=q by rfl,ZMod.natCast_self] using back
  have hd := (ZMod.natCast_eq_zero_iff (a (t*T)) q).mp zero
  have same := (prime (N+t*T)).dvd_iff_eq qp.ne_one |>.mp hd
  exact (grow (Nat.mul_pos tp Tpos)).ne same.symm

end PrimeRayPeriod
#print axioms PrimeRayPeriod.no_eventually_periodic
