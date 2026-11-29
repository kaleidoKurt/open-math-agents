import PrimeTopFork
import BoundedSeed

/-! The first genuine branching prime factors in both prime-multiplier cases. -/
namespace ElevenPrimeFirstSplit
open ElevenPrimeTop

private theorem row_base (k : ℕ) :
    ∃h : ℕ, 4 ≤ h ∧ h%13=6 ∧ h%3=0 ∧ 257*h+1=2^(48*k+32) := by
  induction k with
  | zero => exact ⟨16711935,by decide,by decide,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨h,large,mod13,mod3,shape⟩ := ih
    let c : ℕ := (2^48-1)/257
    have hc : 257*c+1=2^48 := by decide
    have c13 : c%13=0 := by decide
    have c3 : c%3=0 := by decide
    refine ⟨2^48*h+c,by omega,?_,?_,?_⟩
    · rw [Nat.add_mod,Nat.mul_mod,mod13,c13]; decide
    · rw [Nat.add_mod,Nat.mul_mod,mod3,c3]; decide
    · rw [show 48*(k+1)+32=(48*k+32)+48 by omega,pow_add,←shape]
      nlinarith only [hc]

private theorem pair_of_composite {m : ℕ} (large : 2 ≤ m) (comp : ¬m.Prime)
    (square : ∀q,q.Prime → q ∣ m → ¬q^2 ∣ m) : ∃r s : ℕ, r.Prime ∧ s.Prime ∧ r ≠ s ∧ r*s ∣ m := by
  let r := m.minFac
  have rp : r.Prime := Nat.minFac_prime (show m ≠ 1 by omega)
  have rd : r ∣ m := Nat.minFac_dvd m
  obtain ⟨t,ht⟩ := rd
  have t0 : t ≠ 0 := by intro z; simp [z] at ht; omega
  have t1 : t ≠ 1 := by
    intro e
    have same : m=r := by simpa [e] using ht
    exact comp (same ▸ rp)
  have big_t : 2 ≤ t := by omega
  let s := t.minFac
  have sp : s.Prime := Nat.minFac_prime (by omega)
  have rs : r*s ∣ m := ht ▸ Nat.mul_dvd_mul_left r (Nat.minFac_dvd t)
  refine ⟨r,s,rp,sp,?_,rs⟩
  intro e
  exact square r rp ⟨t,ht⟩ (by simpa [pow_two,←e] using rs)

open OMA.ElevenBoundedSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding main H1 H2 H3

/-- The ordinary prime divisors of an admissible integer, with 13 excluded by the
two competing successors 13+1 and 83+1. -/
structure SourceForest (n S : ℕ) where
  primes : Finset ℕ
  divides : ∀r ∈ primes, r ∣ n
  regular : ∀r ∈ primes, r.Prime ∧ r ≠ 2 ∧ r ≠ 3
  root : ∀q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ primes
  child : ∀r ∈ primes,∀q,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ r+1 → q ∈ primes
  no13 : 13 ∉ primes
  rootSquare : ∀q ∈ primes,¬q*q ∣ S
  childSquare : ∀r ∈ primes,∀q,q.Prime → q ≠ 2 → q ≠ 3 → q ∣ r+1 → ¬q^2 ∣ r+1

theorem actual_forest {n S : ℕ} (candidate : Candidate n) (source : S*257=2^(padicValNat 2 n)+1) :
    Nonempty (SourceForest n S) := by
  obtain ⟨perfect,repeated,eleven,_,_,_⟩ := candidate
  have hn0 := perfect.2.ne'
  have simple : ∀r ∈ n.primeFactors,r ≠ 2 → r ≠ 3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2 ≤ n.factorization r := fun h2 =>
      hr3 ((repeated r).mp ⟨prime,hr2,(prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one perfect h3 (by norm_num) simple
  rw [eleven,Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨child,root,unique,_,sourceSquare,childSquare,seed3,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) bal
  have h661 := seed3 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := child 331 (by norm_num) (by decide) (by decide) _ h661 (by decide)
  have h83 := child 83 (by norm_num) (by decide) (by decide) _ h331 (by decide)
  have no13 : 13∉_ := fun m13 => (by decide : (13:ℕ) ≠ 83)
    (unique 7 (by decide) (by decide) (by decide) _ m13 _ h83 (by decide) (by decide))
  refine ⟨⟨_,fun q hq => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1),
    ?_,?_,?_,no13,?_,?_⟩⟩
  · intro r hr
    exact ⟨(hP r hr).1,(hP r hr).2,fun e => (Finset.mem_filter.mp hr).2 (by simp [e])⟩
  · intro q qp q2 q3 d
    exact root q qp q2 (by simpa using q3) (source ▸ d.mul_right 257)
  · intro r hr q qp q2 q3 d
    exact child q qp q2 (by simpa using q3) r hr d
  · intro q hq sq
    exact sourceSquare q (hP q hq).1 (hP q hq).2 (Finset.mem_filter.mp hq).2
      (source ▸ sq.mul_right 257)
  · intro r hr q qp q2 q3 _ sq
    exact childSquare q qp q2 (by simpa using q3) r hr (by simpa [pow_two] using sq)

private theorem first_split_on_path {n S limit : ℕ} (F : SourceForest n S) (v : ℕ → ℕ)
    (top : v 0=S) (valid : ∀i, i ≤ limit → 2 ≤ v i ∧ ¬2 ∣ v i ∧ ¬3 ∣ v i)
    (edge : ∀i, i < limit → v (i+1) ∣ v i+1) (last : 13 ∣ v limit+1) :
    ∃i ≤ limit, (∀j, j < i → (v j).Prime ∧ v j ∣ n) ∧
      (i=0 ∨ ∃r,r.Prime ∧ r ∣ n ∧ v i ∣ r+1) ∧
      ∃q t, q.Prime ∧ t.Prime ∧ q ≠ t ∧ q ∣ n ∧ t ∣ n ∧ q*t ∣ v i := by
  classical
  have reach (i : ℕ) (hi : i ≤ limit) (pr : ∀j, j ≤ i → (v j).Prime) : v i ∈ F.primes := by
    have ne2 (j : ℕ) (hj : j ≤ limit) : v j ≠ 2 := fun eq => (valid j hj).2.1 (eq ▸ dvd_rfl)
    have ne3 (j : ℕ) (hj : j ≤ limit) : v j ≠ 3 := fun eq => (valid j hj).2.2 (eq ▸ dvd_rfl)
    induction i with
    | zero => exact F.root _ (pr _ le_rfl) (ne2 _ hi) (ne3 _ hi) (top ▸ dvd_rfl)
    | succ i ih =>
      exact F.child _ (ih (by omega) (fun j hj => pr j (by omega))) _ (pr _ le_rfl)
        (ne2 _ hi) (ne3 _ hi) (edge i (by omega))
  let bad := (Finset.range (limit+1)).filter (fun i => ¬(v i).Prime)
  have exists_bad : bad.Nonempty := by
    by_contra empty
    have allPrime (i : ℕ) (hi : i ≤ limit) : (v i).Prime := by
      by_contra comp
      exact empty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),comp⟩⟩
    exact F.no13 (F.child _ (reach limit le_rfl allPrime) 13 (by decide) (by decide) (by decide) last)
  let i := bad.min' exists_bad
  have pair := Finset.mem_filter.mp (bad.min'_mem exists_bad)
  have hi : i ≤ limit := by have := Finset.mem_range.mp pair.1; dsimp [i]; omega
  have before (j : ℕ) (hj : j < i) : (v j).Prime := by
    by_contra comp
    have inBad : j ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),comp⟩
    exact (Nat.not_le_of_lt hj) (bad.min'_le j inBad)
  have earlier (j : ℕ) (hj : j < i) := reach j (by omega) (fun z hz => before z (by omega))
  have notSmall (q : ℕ) (dv : q ∣ v i) : q ≠ 2 ∧ q ≠ 3 :=
    ⟨fun e => (valid i hi).2.1 (e ▸ dv),fun e => (valid i hi).2.2 (e ▸ dv)⟩
  have place : i=0 ∨ ∃r ∈ F.primes,v i ∣ r+1 := by
    by_cases zero : i=0
    · exact Or.inl zero
    · have eq : i-1+1=i := by omega
      exact Or.inr ⟨v (i-1),earlier _ (by omega),eq ▸ edge (i-1) (by omega)⟩
  have mem_square (q : ℕ) (qp : q.Prime) (dv : q ∣ v i) : q ∈ F.primes ∧ ¬q^2 ∣ v i := by
    rcases place with zero | ⟨r,hr,dr⟩
    · have eq : v i=S := zero ▸ top
      have mem := F.root q qp (notSmall q dv).1 (notSmall q dv).2 (eq ▸ dv)
      exact ⟨mem,fun sq => F.rootSquare q mem (by simpa [eq,pow_two] using sq)⟩
    · have dq := dv.trans dr
      exact ⟨F.child _ hr _ qp (notSmall q dv).1 (notSmall q dv).2 dq,
        fun sq => F.childSquare r hr q qp (notSmall q dv).1 (notSmall q dv).2 dq (sq.trans dr)⟩
  obtain ⟨q,t,qp,tp,diff,product⟩ := pair_of_composite (valid i hi).1 pair.2 (fun x xp dx => (mem_square x xp dx).2)
  have qm := (mem_square q qp ((dvd_mul_right q t).trans product)).1
  have tm := (mem_square t tp ((dvd_mul_left t q).trans product)).1
  refine ⟨i,hi,fun j hj => ⟨before j hj,F.divides _ (earlier j hj)⟩,?_,q,t,qp,tp,diff,
    F.divides _ qm,F.divides _ tm,product⟩
  exact place.imp_right fun ⟨r,hr,d⟩ => ⟨r,(F.regular r hr).1,F.divides r hr,d⟩

private theorem vertex_valid (z j : ℕ) (lo : 4 ≤ z) (mod3 : z%3=0) (one : 1 ≤ j) :
    2 ≤ vertex z j ∧ ¬2 ∣ vertex z j ∧ ¬3 ∣ vertex z j := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have po : 0 < 2^u := by positivity
  have shapev : vertex z (u+1)=2*(2^u*z)+1 := by simp only [vertex,pow_succ]; ring
  rw [shapev]; refine ⟨by nlinarith,by omega,?_⟩
  intro dv; have rem := Nat.mod_eq_zero_of_dvd dv
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod (2^u) z,mod3] at rem
  simp at rem

private theorem vertex_edge (z j : ℕ) : vertex z j ∣ vertex z (j+1)+1 := by
  use 2; simp only [vertex,pow_succ]; ring

/-- In the two-modulo-three branch two different prime divisors of the actual integer
occur at the first split, within seven positions of the source. -/
theorem candidate_seven_positions {n k : ℕ} (candidate : Candidate n)
    (form : padicValNat 2 n = 8*(6*k+5)) :
    ∃S h i : ℕ, S*257 = 2^(padicValNat 2 n)+1 ∧ S = vertex h 8 ∧ i ≤ 6 ∧
      (∀j, j < i → (vertex h (8-j)).Prime ∧ vertex h (8-j) ∣ n) ∧
      (i = 0 ∨ ∃r, r.Prime ∧ r ∣ n ∧ vertex h (8-i) ∣ r+1) ∧
      ∃q t, q.Prime ∧ t.Prime ∧ q ≠ t ∧ q ∣ n ∧ t ∣ n ∧ q*t ∣ vertex h (8-i) := by
  let p := 6*k+5
  let S := (2^(8*p)+1)/257
  have odd : Odd p := ⟨3*k+2,by dsimp [p]; omega⟩
  have src : S*257 = 2^(8*p)+1 := E11EightMod48.ElevenEight.initial_form odd
  have actual : S*257 = 2^(padicValNat 2 n)+1 := form ▸ src
  obtain ⟨F⟩ := actual_forest candidate actual
  obtain ⟨h,hl,h13,h3,base⟩ := row_base k
  have shape : S = vertex h 8 := by
    change S*257 = 2^(8*(6*k+5))+1 at src
    rw [show 8*(6*k+5) = (48*k+32)+8 by omega,pow_add,←base] at src
    dsimp [vertex]; norm_num at *; omega
  let path (i : ℕ) := vertex h (8-i)
  have ok (i : ℕ) (le : i ≤ 6) := vertex_valid h (8-i) hl h3 (by omega)
  have edge (i : ℕ) (lt : i < 6) : path (i+1) ∣ path i+1 := by
    dsimp [path]; rw [show 8-i = 8-(i+1)+1 by omega]; exact vertex_edge ..
  have last : 13 ∣ path 6+1 := by
    change 13 ∣ vertex h 2+1
    apply Nat.dvd_of_mod_eq_zero; dsimp [vertex]; omega
  obtain ⟨i,hi,prior,loc,q,t,qp,tp,ne,qn,tn,prod⟩ := first_split_on_path F path shape.symm ok edge last
  exact ⟨S,h,i,actual,shape,hi,prior,loc,q,t,qp,tp,ne,qn,tn,prod⟩

/-- The first row followed by its companion row two multiplier units lower. -/
def two_rows (h b i : ℕ) : ℕ := if i < 8 then vertex h (8-i) else vertex b (16-i)

/-- In the one-modulo-three branch a split into two different primes of the actual
integer occurs within fifteen positions, with every earlier proposed vertex verified. -/
theorem candidate_fifteen_positions {n k : ℕ} (candidate : Candidate n)
    (form : padicValNat 2 n=8*(6*k+7)) :
    ∃S h b i : ℕ, S*257=2^(padicValNat 2 n)+1 ∧ S=vertex h 8 ∧
      2*h+2=512*vertex b 8 ∧ i ≤ 14 ∧
      (∀j, j < i → (two_rows h b j).Prime ∧ two_rows h b j ∣ n) ∧
      (i=0 ∨ ∃r,r.Prime ∧ r ∣ n ∧ two_rows h b i ∣ r+1) ∧
      ∃q t, q.Prime ∧ t.Prime ∧ q ≠ t ∧ q ∣ n ∧ t ∣ n ∧ q*t ∣ two_rows h b i := by
  let p := 6*k+7
  let S := (2^(8*p)+1)/257
  have odd : Odd p := ⟨3*k+3,by dsimp [p]; omega⟩
  have src : S*257=2^(8*p)+1 := E11EightMod48.ElevenEight.initial_form odd
  have actual : S*257=2^(padicValNat 2 n)+1 := form ▸ src
  obtain ⟨F⟩ := actual_forest candidate actual
  obtain ⟨b,bl,b13,b3,eb⟩ := row_base k
  let h := 65536*b+255
  have hl : 4 ≤ h := by dsimp [h]; omega
  have h3 : h%3=0 := by dsimp [h]; omega
  have shape : S=vertex h 8 := by
    change S*257=2^(8*(6*k+7))+1 at src
    rw [show 8*(6*k+7)=(48*k+32)+24 by omega,pow_add,←eb] at src
    dsimp [vertex,h]; norm_num at *; omega
  have link : 2*h+2=512*vertex b 8 := by simp [h,vertex]; ring
  have ok (i : ℕ) (li : i ≤ 14) : 2 ≤ two_rows h b i ∧ ¬2 ∣ two_rows h b i ∧ ¬3 ∣ two_rows h b i := by
    by_cases first : i < 8
    · simpa only [two_rows,if_pos first] using vertex_valid h (8-i) hl h3 (by omega)
    · simpa only [two_rows,if_neg first] using vertex_valid b (16-i) bl b3 (by omega)
  have step (i : ℕ) (li : i < 14) : two_rows h b (i+1) ∣ two_rows h b i+1 := by
    by_cases early : i < 7
    · simp only [two_rows,if_pos (show i+1 < 8 by omega),if_pos (show i < 8 by omega)]
      rw [show 8-i=8-(i+1)+1 by omega]; exact vertex_edge ..
    · by_cases join : i=7
      · subst i
        change vertex b 8 ∣ vertex h 1+1
        have eq : vertex h 1+1=512*vertex b 8 := by simpa [vertex,Nat.add_assoc] using link
        rw [eq]; exact dvd_mul_left ..
      · simp only [two_rows,if_neg (show ¬i+1 < 8 by omega),if_neg (show ¬i < 8 by omega)]
        rw [show 16-i=16-(i+1)+1 by omega]; exact vertex_edge ..
  have last : 13 ∣ two_rows h b 14+1 := by
    change 13 ∣ vertex b 2+1
    apply Nat.dvd_of_mod_eq_zero; dsimp [vertex]; omega
  obtain ⟨i,hi,prior,loc,q,t,qp,tp,ne,qn,tn,prod⟩ :=
    first_split_on_path F (two_rows h b) (by simpa [two_rows] using shape.symm) ok step last
  exact ⟨S,h,b,i,actual,shape,link,hi,prior,loc,q,t,qp,tp,ne,qn,tn,prod⟩

/-- A certificate using a cubic root of unity certifies the residue class of every
prime factor without requiring a factorization of a large cofactor. -/
private theorem cube_witness {S x : ℕ} (witness : S ∣ x^2+x+1) (n3 : ¬3 ∣ S)
    {q : ℕ} (qp : q.Prime) (qd : q ∣ S) : q%3=1 := by
  let : Fact q.Prime := ⟨qp⟩
  have z := (ZMod.natCast_eq_zero_iff _ q).2 (qd.trans witness)
  push_cast at z
  have cube : (x : ZMod q)^3=1 := by linear_combination ((x : ZMod q)-1)*z
  have nonzero : (x : ZMod q) ≠ 0 := fun hx => by simp [hx] at cube
  have nonone : (x : ZMod q) ≠ 1 := by
    intro one
    rw [one] at z
    have q3 : ((3:ℕ):ZMod q)=0 := by push_cast; linear_combination z
    have divides := (ZMod.natCast_eq_zero_iff _ q).1 q3
    exact n3 (((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp divides) ▸ qd)
  have od := orderOf_dvd_iff_pow_eq_one.mpr cube
  rcases (Nat.dvd_prime Nat.prime_three).mp od with short | three
  · exact False.elim (nonone (orderOf_eq_one_iff.mp short))
  · have progression := ZMod.orderOf_dvd_card_sub_one nonzero
    rw [three] at progression
    obtain ⟨k,hk⟩ := progression
    have low := qp.two_le
    omega

/-- This condition tests only the arithmetic of the source at the first split. -/
def uncharged_source_split (p : ℕ) : Prop :=
  let S := (2^(8*p)+1)/257
  (∃u v : ℕ, 1 < u ∧ 1 < v ∧ u.Coprime v ∧ u*v=S) ∧
    ∀q, q.Prime → q ∣ S → q%3=1

/-- Both multiplier classes have genuinely composite geometric sources for which none
of the prime successors supplies a factor of three. -/
theorem uncharged_examples : uncharged_source_split 79 ∧ uncharged_source_split 83 := by
  constructor
  · let S : ℕ := (2^(8*79)+1)/257
    let u : ℕ := 286297736737
    let x : ℕ := 39494560881730794355179173238543050219163426214269307771358683072489111584043174289899458473302128288996742329309185618622957825955623269401704719204462835722645481928189238346785868111544
    refine ⟨⟨u,S/u,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,?_⟩
    exact fun q qp qd => cube_witness (S:=S) (x:=x) (by decide +kernel) (by decide +kernel) qp qd
  · let S : ℕ := (2^(8*83)+1)/257
    let u : ℕ := 3508428556083287152033
    let x : ℕ := 110975813187030167311062288829199288240565888659008149483543648099223303168259321989354875867510127797513099432902487375558155064939676092919818477220705373699879241605038728326693589937199709293132
    refine ⟨⟨u,S/u,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩,?_⟩
    exact fun q qp qd => cube_witness (S:=S) (x:=x) (by decide +kernel) (by decide +kernel) qp qd

#print axioms actual_forest
#print axioms candidate_seven_positions
#print axioms candidate_fifteen_positions
#print axioms uncharged_examples
end ElevenPrimeFirstSplit
