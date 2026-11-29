import MovingBand

/-! An explicit set of endpoint residues, with a uniformly small complement,
which certifies every self-dividing site in the last M terms of a genuine long
descending window. The anchor exponent uses the two flanking factorials in
AnchorCrossing; the refined lower bound and periodic criterion were obtained
in the joint moving-band calculation. -/
namespace Erdos396.PeriodicAnchors
open Finset Filter Erdos396.AnchorCrossing Erdos396.Progression

def depth (H M p : ℕ) := max (H/p) (1+(H-M)/p)
def power (H M p : ℕ) := p^depth H M p
def period (H M : ℕ) := ∏ p ∈ TopWindow.oddBand M,power H M p
def forbiddenAt (P q u : ℕ) := (range P).filter fun r => r ≡ (q+1)/2+u [MOD q]
def forbidden (H M : ℕ) := (TopWindow.oddBand M).biUnion fun p =>
  (range (M-1)).biUnion fun u => forbiddenAt (period H M) (power H M p) u

private theorem prime_of_band {M p : ℕ} (hm : p∈TopWindow.oddBand M) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_of_mem_erase hm)

theorem period_pos (H M : ℕ) : 0<period H M :=
  Finset.prod_pos fun _ hp=>pow_pos (prime_of_band hp).pos _

private theorem floor_order {p k : ℕ} (hp : p.Prime) : k/p≤k.factorial.factorization p := by
  let b := Nat.log p k+2
  rw [Nat.factorization_factorial hp (show Nat.log p k<b by dsimp [b]; omega)]
  have hh : 1∈Ico 1 b := mem_Ico.mpr ⟨le_rfl,by dsimp [b]; omega⟩
  simpa using (single_le_sum (fun i _=>Nat.zero_le (k/p^i)) hh)

private theorem half_congruence {q y : ℕ} (ho : Odd q) (hy : 0<y) (hd : q∣2*y-1) :
    y ≡ (q+1)/2 [MOD q] := by
  have hq : 0<q := Odd.pos ho
  have hcop := (Nat.coprime_two_right.mpr ho).gcd_eq_one
  have h1 : 2*y ≡ 1 [MOD q] :=
    (Nat.modEq_iff_dvd' (by omega : 1≤2*y)).mpr hd |>.symm
  have h2 : 2*((q+1)/2) ≡ 1 [MOD q] := by
    obtain ⟨k,hk⟩ := ho
    rw [show 2*((q+1)/2)=q+1 by omega]
    exact (Nat.modulus_modEq_zero (n:=q)).add_right 1
  simpa [hcop] using Nat.ModEq.cancel_left_div_gcd hq (h1.trans h2.symm)

theorem forbidden_iff_anchor {H M n : ℕ} (hn : M≤n) :
    n%period H M∈forbidden H M ↔
      ∃ p : ℕ,p.Prime ∧ p≠2 ∧ p≤2*M-3 ∧ ∃ u<M-1,power H M p∣2*(n-u)-1 := by
  constructor
  · intro hf
    obtain ⟨p,hmem,hrest⟩ := mem_biUnion.mp hf
    obtain ⟨u,hu,hr⟩ := mem_biUnion.mp hrest
    have hul := mem_range.mp hu
    let q := power H M p
    have hqP : q∣period H M := dvd_prod_of_mem _ hmem
    have hp := prime_of_band hmem
    have ho := ne_of_mem_erase hmem
    have hodd : Odd q := (hp.odd_of_ne_two ho).pow
    have hr' : n ≡ (q+1)/2+u [MOD q] :=
      ((Nat.mod_modEq n (period H M)).of_dvd hqP).symm.trans (mem_filter.mp hr).2
    have hdouble := hr'.mul_left 2
    have he : 2*((q+1)/2+u)=q+(2*u+1) := by obtain ⟨k,hk⟩ := hodd; omega
    rw [he] at hdouble
    have hbase : q+(2*u+1) ≡ 2*u+1 [MOD q] := by
      simpa only [Nat.zero_add] using (Nat.modulus_modEq_zero (n:=q)).add_right (2*u+1)
    have hd := (Nat.modEq_iff_dvd' (by omega : 2*u+1≤2*n)).mp (hdouble.trans hbase).symm
    exact ⟨p,hp,ho,(Nat.mem_primesLE.mp (mem_of_mem_erase hmem)).1,u,hul,by
      simpa only [show 2*n-(2*u+1)=2*(n-u)-1 by omega] using hd⟩
  · rintro ⟨p,hp,ho,hb,u,hu,hd⟩
    have hmem : p∈TopWindow.oddBand M := mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨hb,hp⟩⟩
    let q := power H M p
    have hqP : q∣period H M := dvd_prod_of_mem _ hmem
    have hy := half_congruence ((hp.odd_of_ne_two ho).pow) (by omega : 0<n-u) hd
    have hr : n%period H M ≡ (q+1)/2+u [MOD q] := by
      apply ((Nat.mod_modEq n (period H M)).of_dvd hqP).trans
      simpa only [q,power,Nat.sub_add_cancel (show u≤n by omega)] using hy.add_right u
    exact mem_biUnion.mpr ⟨p,hmem,mem_biUnion.mpr ⟨u,mem_range.mpr hu,mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (period_pos H M)),hr⟩⟩⟩

/-- Any failed site forces the endpoint residue into the explicitly listed
classes. This uses ordinary divisibility at every prime in the descending input. -/
theorem failed_implies_forbidden {H M n j : ℕ} (hH : 6≤H) (hM : M≤H)
    (hd : Descending H n) (hj : j<M) (hf : ¬n-j∣(n-j).centralBinom) :
    n%period H M ∈ forbidden H M := by
  let x := n-j
  have hn := hd.1
  have hx : n-H<x := by dsimp [x]; omega
  have hxn : x≤n := Nat.sub_le .. 
  have he : n-x=j := by dsimp [x]; omega
  obtain ⟨p,_,hp,ho,hdef,_,_,_,_,_,hpb⟩ := failed_site_anchor hH hn hx hxn hd.2 hf
  have hmem : p∈TopWindow.oddBand M := mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
  obtain ⟨y,hxy,hyn,h1,h2,_,_⟩ := all_deficiencies_anchor hp ho hn hx hxn hd.2 hdef
  have hpow : power H M p∣2*y-1 := by
    have hl : H-M≤H-1-(n-x) := by omega
    have hv := (Nat.div_le_div_right (c:=p) hl).trans (floor_order hp)
    unfold power depth
    rcases le_total (H/p) (1+(H-M)/p) with h|h
    · rw [max_eq_right h]; exact (pow_dvd_pow p (by omega)).trans h1
    · rwa [max_eq_left h]
  let q := power H M p
  have hqP : q∣period H M := dvd_prod_of_mem _ hmem
  have hy := half_congruence ((hp.odd_of_ne_two ho).pow) (by omega : 0<y) hpow
  have hr : n%period H M ≡ (q+1)/2+(n-y) [MOD q] := by
    apply ((Nat.mod_modEq n (period H M)).of_dvd hqP).trans
    simpa only [q,power,Nat.add_sub_of_le hyn] using hy.add_right (n-y)
  exact mem_biUnion.mpr ⟨p,hmem,mem_biUnion.mpr ⟨n-y,mem_range.mpr (by omega),
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (period_pos H M)),hr⟩⟩⟩

theorem top_run {H M n : ℕ} (hH : 6≤H) (hM : M≤H) (hd : Descending H n)
    (hg : n%period H M ∉ forbidden H M) : ∀ j<M,n-j∣(n-j).centralBinom := by
  intro j hj
  by_contra h
  exact hg (failed_implies_forbidden hH hM hd hj h)

/-- Each prime excludes at most M−1 classes modulo its own prime power,
and hence at most this many equal-sized fibers of the common period. -/
theorem cardinal_bound (H M : ℕ) :
    (forbidden H M).card ≤ ∑ p ∈ TopWindow.oddBand M,(M-1)*(period H M/power H M p) := by
  apply card_biUnion_le.trans (sum_le_sum _)
  intro p hp
  let q := power H M p
  have hq : 0<q := pow_pos (prime_of_band hp).pos _
  have hd : q∣period H M := dvd_prod_of_mem _ hp
  have hc (u : ℕ) : (forbiddenAt (period H M) q u).card=period H M/q := by
    unfold forbiddenAt
    rw [←Nat.count_eq_card_filter_range,Nat.count_modEq_card _ hq,Nat.mod_eq_zero_of_dvd hd]
    simp
  apply card_biUnion_le.trans
  change (∑ u ∈ range (M-1),(forbiddenAt (period H M) q u).card) ≤ (M-1)*(period H M/q)
  simp [hc]


private theorem square_le_power (k : ℕ) : (k+3)^2≤9*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 2]
    have : (k+1+3)^2≤2*(k+3)^2 := by
      rw [show 2*(k+3)^2=(k+1+3)^2+(k*k+4*k+2) by ring]
      omega
    nlinarith

/-- Uniform across small and large primes, eliminating a split at a fractional
power of H. At H≥3M−3 the flank gives the second power even when H/p=1. -/
theorem square_le_nine_power {H M p : ℕ} (hspan : 3*M-3≤H) (hM : M≤H)
    (hp : p∈TopWindow.oddBand M) : H^2≤9*power H M p := by
  have hprime := prime_of_band hp
  have hpl := (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).1
  have h2 : 2≤depth H M p := by
    have : 1≤(H-M)/p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by omega)
    exact (show 2≤1+(H-M)/p by omega).trans (le_max_right ..)
  let e := depth H M p
  have hdiv : H/p≤e := le_max_left .. 
  have hr := Nat.div_add_mod H p
  have hh := Nat.mod_lt H hprime.pos
  have hle : H ≤ p*(e+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_le_mul_left p hdiv
    omega
  let k := e-2
  have hek : e=k+2 := by dsimp [e,k]; omega
  have hk : (e+1)^2≤9*p^k := by
    rw [hek]
    exact (square_le_power k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprime.two_le k))
  calc
    H^2 ≤ (p*(e+1))^2 := Nat.pow_le_pow_left hle 2
    _ = p^2*(e+1)^2 := mul_pow .. 
    _ ≤ p^2*(9*p^k) := Nat.mul_le_mul_left _ hk
    _ = 9*power H M p := by change _=9*p^e; rw [hek,pow_add]; ring

theorem density_bound {H M : ℕ} (hspan : 3*M-3≤H) (hM : M≤H) :
    H^2*(forbidden H M).card ≤ 9*(M-1)*(2*M).primeCounting*period H M := by
  let P := period H M
  have hcard : (TopWindow.oddBand M).card≤(2*M).primeCounting := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hb,hp⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase hp)
    exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩
  calc
    _ ≤ H^2*∑ p ∈ TopWindow.oddBand M,(M-1)*(P/power H M p) := Nat.mul_le_mul_left _ (cardinal_bound H M)
    _ = ∑ p ∈ TopWindow.oddBand M,H^2*((M-1)*(P/power H M p)) := mul_sum ..
    _ ≤ ∑ _ ∈ TopWindow.oddBand M,9*(M-1)*P := by
      apply sum_le_sum
      intro p hp
      have hd : power H M p∣P := dvd_prod_of_mem _ hp
      calc
        _ ≤ 9*power H M p*((M-1)*(P/power H M p)) :=
          Nat.mul_le_mul_right _ (square_le_nine_power hspan hM hp)
        _ = 9*(M-1)*(power H M p*(P/power H M p)) := by ring
        _ = _ := by rw [Nat.mul_div_cancel' hd]
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
      calc
        _ = (9*(M-1)*P)*(TopWindow.oddBand M).card := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hcard
        _ = _ := by dsimp [P]; ring

/-- At input width 3(M−1), the forbidden proportion is at most π(2M)/(M−1). -/
theorem linear_width_bound {M : ℕ} (hM : 2≤M) :
    (M-1)*(forbidden (3*(M-1)) M).card ≤ (2*M).primeCounting*period (3*(M-1)) M := by
  have h := density_bound (M:=M) (H:=3*(M-1)) (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left (c:=9*(M-1)) _ (by omega)
  convert h using 1 <;> ring

/-- The exceptional proportion in one full period tends to zero in the integer
epsilon formulation. The bounds apply to every period at every height. -/
theorem negligible (D : ℕ) : ∃ N : ℕ, ∀ M≥N,
    D*(forbidden (3*(M-1)) M).card ≤ period (3*(M-1)) M := by
  obtain ⟨N,hN⟩ := MovingBand.eventually_affordable (D+1)
  refine ⟨max 2 N,?_⟩
  intro M hM
  have h2 : 2≤M := (le_max_left ..).trans hM
  let P := period (3*(M-1)) M
  have hb := (hN M ((le_max_right ..).trans hM)).2.2
  have hK : D+1≤4*(D+1)*(D+1) := by nlinarith
  have hk := (Nat.mul_le_mul_right (2*M).primeCounting hK).trans hb
  have hpc : D*(2*M).primeCounting≤M-1 := by
    by_cases hz : (2*M).primeCounting=0
    · simp [hz]
    · rw [Nat.add_mul,Nat.one_mul] at hk; omega
  apply Nat.le_of_mul_le_mul_left (c:=M-1) _ (by omega)
  calc
    _ = D*((M-1)*(forbidden (3*(M-1)) M).card) := by ring
    _ ≤ D*((2*M).primeCounting*P) := Nat.mul_le_mul_left _ (linear_width_bound h2)
    _ = (D*(2*M).primeCounting)*P := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hpc

/-- In particular the density of excluded residue classes has ordinary real
limit zero as the requested run grows. -/
theorem exceptional_fraction_tendsto :
    Tendsto (fun M : ℕ => ((forbidden (3*(M-1)) M).card:ℝ) / period (3*(M-1)) M)
      atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N,hN⟩ := negligible (k+1)
  refine ⟨N,?_⟩
  intro M hM
  have hpos : 0<(period (3*(M-1)) M:ℝ) := by exact_mod_cast period_pos (3*(M-1)) M
  have hb : ((k:ℝ)+1)*((forbidden (3*(M-1)) M).card:ℝ) ≤ period (3*(M-1)) M := by
    exact_mod_cast hN M hM
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hk
  apply (div_le_div_iff₀ hpos (show (0:ℝ)<k+1 by positivity)).mpr
  simpa [mul_comm] using hb

/-- The exact catalogue conjecture is equivalent to a cofinal supply of true
descending witnesses in these periodic good sets of density tending to one. -/
theorem erdos727_iff_good_residues :
    (type_of% @Erdos727.erdos_727) ↔ ∀ K : ℕ, ∃ M≥K, ∃ n,
      Descending (3*(M-1)) n ∧ n%period (3*(M-1)) M∉forbidden (3*(M-1)) M := by
  constructor
  · intro h K
    obtain ⟨N,hN⟩ := negligible 2
    let M := max K (max 6 N)
    let H := 3*(M-1)
    let P := period H M
    have hv := hN M ((le_max_right 6 N).trans (le_max_right ..))
    have hp : 0<P := period_pos H M
    have hr : ∃ r∈range P, r∉forbidden H M := by
      by_contra! hnone
      have hc := card_le_card (show range P⊆forbidden H M from hnone)
      rw [card_range] at hc
      change 2*(forbidden H M).card≤P at hv
      omega
    obtain ⟨r,hr,hg⟩ := hr
    obtain ⟨n,hd,hm⟩ := CongruenceSupply.all_residues h H P r hp
    unfold Nat.ModEq at hm
    rw [Nat.mod_eq_of_lt (mem_range.mp hr)] at hm
    exact ⟨M,le_max_left ..,n,hd,hm ▸ hg⟩
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro t
    obtain ⟨M,hM,n,hd,hg⟩ := h (max 6 t)
    have ht : t≤M := (le_max_right ..).trans hM
    have h6 : 6≤M := (le_max_left ..).trans hM
    have hh : M≤n := (show M≤3*(M-1) by omega).trans hd.1
    refine ⟨n-M,?_⟩
    intro i hi
    have he := top_run (by omega) (by omega : M≤3*(M-1)) hd hg (M-1-i) (by omega)
    simpa only [show n-(M-1-i)=n-M+i+1 by omega] using he

end Erdos396.PeriodicAnchors

#print axioms Erdos396.PeriodicAnchors.top_run
#print axioms Erdos396.PeriodicAnchors.cardinal_bound
#print axioms Erdos396.PeriodicAnchors.density_bound
#print axioms Erdos396.PeriodicAnchors.negligible
#print axioms Erdos396.PeriodicAnchors.erdos727_iff_good_residues

#print axioms Erdos396.PeriodicAnchors.exceptional_fraction_tendsto

#print axioms Erdos396.PeriodicAnchors.forbidden_iff_anchor
