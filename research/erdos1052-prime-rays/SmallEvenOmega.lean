import CubicCoreCharge
import UbuwaitsLargeExponent

/-! # The odd multiplicity of a binary exponent at scales 2, 4 and 8

For an actual unitary-perfect number write its binary exponent as h*b with b odd.
The large-index residue theorems `double_omega_bound` and `double_omega_square`
are due to @ubuwaits, whose normalization and gcd reserve we retain. Among three
odd prime factors of b other than 3, one or two carry the starting index into
one of those large-index residue classes. With at most two such factors, the
sharp cubic-layer bound controls the remaining multiplicity. -/
namespace SmallEvenOmega
open Erdos1052.CoreBounds

def budget (n h : ℕ) :=
  (core n).primeFactorsList.length-
    ((core n).gcd (oddPart (sigmaU (core n))*(2^h+1))).primeFactorsList.length

private abbrev regular (s : ℕ) : Prop := s%3=2 ∨ s%3=1 ∧ (s%5=1 ∨ s%5=4)
private abbrev scales (h : ℕ) : Prop := h=2 ∨ h=4 ∨ h=8
private abbrev eligible (x : ℕ) : Prop := x%3≠0 ∧ (x%5=0 → x=5)

private theorem regular_of_mod {x y : ℕ} (eq : Nat.ModEq 15 x y) (hy : regular y) : regular x := by
  have three := eq.of_dvd (by decide : 3∣15)
  have five := eq.of_dvd (by decide : 5∣15)
  change x%3=y%3 at three
  change x%5=y%5 at five
  simpa only [regular,three,five] using hy

/-- A finite residue check covers the three possible scales. A singleton may
be chosen when h is at least 4, otherwise two prime factors are used. -/
private theorem residues : ∀h : Fin 9, scales h.val → ∀i j k : Fin 15,
    eligible i.val → eligible j.val → eligible k.val →
    (4≤h.val ∧ (regular (h.val*i.val) ∨ regular (h.val*j.val) ∨ regular (h.val*k.val))) ∨
    regular (h.val*(i.val*j.val)) ∨ regular (h.val*(i.val*k.val)) ∨ regular (h.val*(j.val*k.val)) := by
  decide +kernel

private theorem select_factors {h p q r : ℕ} (hs : scales h)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (lp : 5≤p) (lq : 5≤q) (lr : 5≤r) :
    ∃u, u∣p*q*r ∧ u.primeFactorsList.length≤2 ∧ 16≤h*u ∧ regular (h*u) := by
  have ep (x : ℕ) (prime : x.Prime) (big : 5≤x) : eligible (x%15) := by
    constructor
    · intro z
      have dv : 3∣x := by omega
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dv
      omega
    · intro z
      have dv : 5∣x := by omega
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) prime).mp dv
      simp [←eq]
  let small (x : ℕ) : Fin 15 := ⟨x%15,Nat.mod_lt _ (by decide)⟩
  have bound : h<9 := by rcases hs with h|h|h <;> omega
  have choose := residues ⟨h,bound⟩ hs (small p) (small q) (small r) (ep _ pp lp) (ep _ pq lq) (ep _ pr lr)
  have red (x : ℕ) : Nat.ModEq 15 x (small x).val := (Nat.mod_modEq _ _).symm
  have one (x : ℕ) (prime : x.Prime) (big : 5≤x) (gh : 4≤h) (dv : x∣p*q*r)
      (ok : regular (h*(small x).val)) : ∃u, u∣p*q*r ∧ u.primeFactorsList.length≤2 ∧ 16≤h*u ∧ regular (h*u) := by
    refine ⟨x,dv,by simp [Nat.primeFactorsList_prime prime],?_,regular_of_mod ((red x).mul_left _) ok⟩
    have := Nat.mul_le_mul gh big
    omega
  have pair (x y : ℕ) (px : x.Prime) (py : y.Prime) (bx : 5≤x) (bY : 5≤y)
      (dv : x*y∣p*q*r) (ok : regular (h*((small x).val*(small y).val))) :
      ∃u, u∣p*q*r ∧ u.primeFactorsList.length≤2 ∧ 16≤h*u ∧ regular (h*u) := by
    have size := (Nat.perm_primeFactorsList_mul px.ne_zero py.ne_zero).length_eq
    simp only [Nat.primeFactorsList_prime px,Nat.primeFactorsList_prime py,List.length_append,
      List.length_cons,List.length_nil] at size
    have bh : 2≤h := by rcases hs with h|h|h <;> omega
    have low := Nat.mul_le_mul bh (Nat.mul_le_mul bx bY)
    exact ⟨x*y,dv,by omega,by omega,regular_of_mod (((red x).mul (red y)).mul_left h) ok⟩
  rcases choose with ⟨gh,a|a|a⟩|a|a|a
  · exact one p pp lp gh ⟨q*r,by ring⟩ a
  · exact one q pq lq gh ⟨p*r,by ring⟩ a
  · exact one r pr lr gh ⟨p*q,by ring⟩ a
  · exact pair p q pp pq lp lq ⟨r,rfl⟩ a
  · exact pair p r pp pr lp lr ⟨q,by ring⟩ a
  · exact pair q r pq pr lq lr ⟨p,by ring⟩ a

private theorem budget_mono {n h u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ou : Odd u) :
    budget n (h*u) ≤ budget n h := by
  have dv : 2^h+1∣2^(h*u)+1 := by
    rw [pow_mul];simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow ((2:ℕ)^h) 1
  obtain ⟨odd,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  change Odd (core n) at odd
  let C := oddPart (sigmaU (core n))
  have gdiv : (core n).gcd (C*(2^h+1)) ∣ (core n).gcd (C*(2^(h*u)+1)) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.mul_dvd_mul_left _ dv))
  have len := (Nat.primeFactorsList_sublist_of_dvd gdiv (Nat.gcd_pos_of_pos_left _ odd.pos).ne').length_le
  unfold budget
  change (core n).primeFactorsList.length-((core n).gcd (C*(2^(h*u)+1))).primeFactorsList.length ≤ _
  exact Nat.sub_le_sub_left len _

private theorem large {n H b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hi : 16≤H)
    (even : Even H) (ok : regular H) (hb : Odd b) (hexp : n.factorization 2=H*b) :
    b.primeFactorsList.length≤2*budget n H := by
  open Sparse1052.Core625 Sparse1052.OddExponent in
    obtain ⟨hc,_,S,_,hp,hbal,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
    change Odd (core n) at hc
    change ∀q∈S, q.Prime ∧ ¬q∣2^n.factorization 2*core n at hp
    change sigmaU (2^n.factorization 2*core n)*shifted S=2*(2^n.factorization 2*core n)*primesProduct S at hbal
    have ha : 0<n.factorization 2 := by rw [hexp];exact Nat.mul_pos (by omega) hb.pos
    obtain ⟨hS,hout,mag,bal⟩ := normalize ha hc hc.pos.ne' hp hbal
    rw [hexp] at bal
    rcases ok with hm|⟨hm,hf⟩
    · exact Sparse1052.DistinctFactors.double_omega_bound hi even hm hb hS mag hc.pos.ne' hout bal
    · exact Sparse1052.OddResidue.double_omega_square hi even hm hf hb hS mag hc.pos.ne' hout bal

private theorem cubic {n h u t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : 3≤h*u)
    (odd : Odd u) (ha : n.factorization 2=h*u*3^t) : t≤budget n h := by
  have hh := CubicCoreCharge.three_bound hn (s:=h*u) (t:=t) (J:=1) hs (by decide) (by simpa using ha)
  have mono := budget_mono (h:=h) hn odd
  exact (show t≤budget n (h*u) by unfold budget;omega).trans mono

/-- For each of the three small even scales, the number of odd prime factors
with multiplicity is at most twice the unused core budget plus two. -/
theorem small_even {n h b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hs : h=2 ∨ h=4 ∨ h=8)
    (ob : Odd b) (exp : n.factorization 2=h*b) : b.primeFactorsList.length≤2*budget n h+2 := by
  let t:=b.factorization 3
  let z:=b/3^t
  have dz : z∣b := Nat.ordCompl_dvd b 3
  have nz : z≠0 := (Nat.ordCompl_pos 3 ob.pos.ne').ne'
  have nz3 : ¬3∣z := Nat.not_dvd_ordCompl Nat.prime_three ob.pos.ne'
  have zOdd := ob.of_dvd_nat dz
  have layer_eq : 3^t*z=b := Nat.ordProj_mul_ordCompl_eq_self b 3
  have len := (Nat.perm_primeFactorsList_mul (pow_ne_zero t Nat.prime_three.ne_zero) nz).length_eq
  rw [layer_eq,Nat.prime_three.primeFactorsList_pow,List.length_append,List.length_replicate] at len
  have base : 2≤h := by rcases hs with h|h|h <;> omega
  by_cases few : z.primeFactorsList.length≤2
  · have total : n.factorization 2=h*z*3^t := by rw [exp,←layer_eq];ring
    by_cases enough : 3≤h*z
    · have charge := cubic hn enough zOdd total
      omega
    have z1 : z=1 := by
      by_contra ne
      have zle := Nat.pos_of_ne_zero nz
      have big : 2≤z := lt_of_le_of_ne zle (Ne.symm ne)
      have lo := Nat.mul_le_mul base big
      omega
    cases eq : t with
    | zero => omega
    | succ j =>
      have ht : n.factorization 2=h*3*3^j := by rw [total,z1,mul_one,eq,pow_succ];ring
      have charge := cubic hn (by omega : 3≤h*3) (by decide : Odd 3) ht
      simp only [z1,Nat.primeFactorsList_one,List.length_nil] at len
      omega
  · have three : ∃p q r L,z.primeFactorsList=p::q::r::L := by
      rcases e : z.primeFactorsList with _|⟨p,L⟩
      · simp [e] at few
      rcases L with _|⟨q,L⟩
      · simp [e] at few
      rcases L with _|⟨r,L⟩
      · simp [e] at few
      exact ⟨p,q,r,L,rfl⟩
    obtain ⟨p,q,r,L,parts⟩ := three
    have prop (x : ℕ) (mem : x∈z.primeFactorsList) : x.Prime ∧ 5≤x := by
      have pr := Nat.prime_of_mem_primeFactorsList mem
      have dv := Nat.dvd_of_mem_primeFactorsList mem
      have nd : x≠3 := fun eq=>nz3 (eq ▸ dv)
      have o := zOdd.of_dvd_nat dv
      obtain ⟨w,hw⟩ := o
      have := pr.two_le
      exact ⟨pr,by omega⟩
    have pp := prop p (by simp [parts])
    have pq := prop q (by simp [parts])
    have pr := prop r (by simp [parts])
    obtain ⟨u,dv,small,hi,ok⟩ := select_factors hs pp.1 pq.1 pr.1 pp.2 pq.2 pr.2
    have dvdz : p*q*r∣z := by
      refine ⟨L.prod,?_⟩
      calc z=z.primeFactorsList.prod := (Nat.prod_primeFactorsList nz).symm
           _=_ := by rw [parts];simp only [List.prod_cons];ring
    obtain ⟨v,hv⟩ := (dv.trans dvdz).trans dz
    have odds := Nat.odd_mul.mp (hv ▸ ob)
    have eh : Even h := by rcases hs with rfl|rfl|rfl <;> decide
    have size := large hn hi (eh.mul_right u) ok odds.2 (by rw [exp,hv,mul_assoc])
    have mono := budget_mono (h:=h) hn odds.1
    have eq := (Nat.perm_primeFactorsList_mul odds.1.pos.ne' odds.2.pos.ne').length_eq
    rw [←hv,List.length_append] at eq
    omega

#print axioms small_even
end SmallEvenOmega
