import SeedUnary
import Erdos1052ElevenCensus

/-! A trapped open prime in the actual normalized census must encounter an exceptional successor. -/
namespace OMA.ElevenSeedUnary
open Finset ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- Every position after the starting open prime is an actual residual prime. -/
inductive Reached (S : Finset ℕ) (r : ℕ) : ℕ → Prop where
  | root : Reached S r r
  | step {u q k} (before : Reached S r u) (mem : q∈S) (good : Allowed q)
      (edge : Edge u k q) : Reached S r q

private theorem to_walk {S r u} (hr : Allowed r) (reach : Reached S r u) :
    ∃ks,Walk r u ks := by
  induction reach with
  | root => exact ⟨[],.nil hr⟩
  | step _ _ good edge ih =>
    obtain ⟨ks,w⟩ := ih
    exact ⟨_::ks,.snoc w good edge⟩

private theorem has_supplier {a z b u : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (pr : u.Prime) (odd : u≠2) (mem : u∈O∪S) (nonseed : ¬u∣2^a+1) :
    ∃q∈S,u∣q+1 := by
  have d : u∣2^(a+1)*denominator b O*(∏r∈S,r) := by
    rcases mem_union.mp mem with old|future
    · have h := (Finset.dvd_prod_of_mem (fun r : ℕ => r) old).mul_left (257*3^b)
      exact (h.mul_left (2^(a+1))).mul_right _
    · exact (Finset.dvd_prod_of_mem (fun r : ℕ => r) future).mul_left _
  rw [←st.balance] at d
  have two : ¬u∣2^z := fun h => odd
    ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h))
  have prod := (pr.dvd_mul.mp d).resolve_left
    (fun h => (pr.dvd_mul.mp h).elim nonseed two)
  exact (Prime.dvd_finsetProd_iff pr.prime (fun x : ℕ => x+1)).mp prod

private theorem endl_nil {r u : ℕ} (w : Walk r u []) : u=r := by cases w; rfl

/-- A class-13-mod-15 open prime which is not itself a seed has a genuine path of
unary, three-free successors ending at a supplier that spends a factor of three or
consumes at least two distinct ordinary primes. The path may have zero unary edges. -/
theorem trapped_socket_event {a z b r : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (openR : r∈O) (r13 : r%15=13) (eight : 8∣a) (nonseed : ¬r∣2^a+1)
    (no5 : ∀q∈S,¬5∣q+1) :
    ∃u q, Reached S r u ∧ q∈S ∧ u∣q+1 ∧ (0<cost q ∨ 2≤(used q).card) := by
  classical
  let R := (insert r S).filter (Reached S r)
  have rr : r∈R := mem_filter.mpr ⟨mem_insert_self _ _,.root⟩
  let u := R.max' ⟨r,rr⟩
  have hu : u∈R := R.max'_mem _
  obtain ⟨mem,reach⟩ := mem_filter.mp hu
  have vertex : u∈O∪S := by
    rcases mem_insert.mp mem with eq|yes
    · exact mem_union_left _ (eq ▸ openR)
    · exact mem_union_right _ yes
  have prime : u.Prime ∧ 5≤u := (mem_union.mp vertex).elim (st.old u) (st.future u)
  have huSeed : ¬u∣2^a+1 := by
    by_cases same : u=r
    · exact same ▸ nonseed
    have good : Allowed r := ⟨by omega,by omega,by omega⟩
    obtain ⟨ks,w⟩ := to_walk good reach
    have ne : ks≠[] := by intro eq; exact same (endl_nil (eq ▸ w))
    exact nonempty_three_walk_not_seed w (by omega) ne prime.1 (by omega) eight
  obtain ⟨q,hq,dv⟩ := has_supplier st prime.1 (by omega) vertex huSeed
  refine ⟨u,q,reach,hq,dv,?_⟩
  by_contra! neither
  have cost0 : cost q=0 := by omega
  have inUsed : u∈used q := used_iff.mpr ⟨prime.1,by omega,by omega,dv⟩
  have singleton : used q={u} := by
    obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show (used q).card=1 by
      have := Finset.card_pos.mpr ⟨u,inUsed⟩; omega)
    have uv : u=v := by simpa [eq] using inUsed
    rw [uv,eq]
  obtain ⟨pr,q5⟩ := st.future q hq
  have strict := two_mul_le prime.1 (by omega) pr (by omega) dv
  have two : 2∣q+1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega)); omega)
  have edge : Edge u ((q+1).factorization 2) q :=
    ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) two,
      by simpa [cost0,singleton] using candidate_shape ((graph st).2.2 q hq)⟩
  have goodQ := allowed_of_prime pr (by omega)
    (fun h => by have := Nat.prime_three.factorization_pos_of_dvd (by omega : q+1≠0) h; change 0<cost q at this; omega)
    (no5 _ hq)
  have hR : q∈R := mem_filter.mpr ⟨mem_insert_of_mem hq,.step reach hq goodQ edge⟩
  have le : q≤u := R.le_max' _ hR
  omega

#print axioms trapped_socket_event

/-- A directly testable sufficient condition on the starting socket. -/
theorem trapped_socket_of_mod32 {a z b r : ℕ} {O S : Finset ℕ} (st : State a z b O S)
    (openR : r∈O) (r13 : r%15=13) (eight : 8∣a) (r32 : r%32≠1)
    (no5 : ∀q∈S,¬5∣q+1) :
    ∃u q, Reached S r u ∧ q∈S ∧ u∣q+1 ∧ (0<cost q ∨ 2≤(used q).card) :=
  trapped_socket_event st openR r13 eight
    (fun d => r32 (seed_mod32 (st.old _ openR).1 (by omega) eight d)) no5

/-- The starting prime can itself meet the seed condition, including the actual finite
sieve. These are local arithmetic data and assert no unitary-perfect balance. -/
theorem starting_seed_example :
    Nat.Prime 38113 ∧ 38113%15=13 ∧ 38113∣(2:ℕ)^3176+1 ∧ 3176%16=8 ∧ 262≤3176 ∧
    ∀d∈Finset.Icc 1 400, d∉({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383}:Finset ℕ) →
      3176%(2*d)≠d := by
  refine ⟨by norm_num,by decide,by decide +kernel,by decide,by decide,?_⟩
  intro d hd bad eq
  let t := 3176/(2*d)
  have ident := Nat.mod_add_div 3176 (2*d)
  rw [eq] at ident
  have factor : (2*t+1)*d=3176 := by dsimp [t]; nlinarith only [ident]
  have cop : Nat.Coprime 2 (2*t+1) := Nat.coprime_two_left.mpr ⟨t,rfl⟩
  have cop8 : Nat.Coprime 8 (2*t+1) := cop.pow_left 3
  have dvd8 : 8∣(2*t+1)*d := by rw [factor]; decide
  obtain ⟨u,hu⟩ := cop8.dvd_of_dvd_mul_left dvd8
  have prime397 : Nat.Prime 397 := by norm_num
  have uf : u*(2*t+1)=397 := by nlinarith only [factor,congrArg (fun x => (2*t+1)*x) hu]
  have du : u∣397 := ⟨_,uf.symm⟩
  have opts := (Nat.dvd_prime prime397).mp du
  have hi := (Finset.mem_Icc.mp hd).2
  have eq8 : d=8 := by omega
  exact bad (by simp [eq8])

#print axioms trapped_socket_of_mod32
#print axioms starting_seed_example
end OMA.ElevenSeedUnary
