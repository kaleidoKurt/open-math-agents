import BinaryIndexBudget

/-! # A lower bound for the binary component's five-adic budget

For unitary perfect n with 5 the sole repeated odd prime, e=v₅(n)>2,
e≡2 modulo 4 and v₂(n)≥42, the simple primes descended from the binary
seed supply at least 26 five-adic units. The two Aurifeuillian half
identities include the paths of every member to its own half.

The proof uses the research team's TwoSeed balances and the pure-half
obstruction in BinaryIndexBudget. The registered source lemmas are due
to Adam M. Carter, with the even-exponent reduction by PianothShaveck.
The geometric bound follows S. W. Graham. The present two-half
normalization and budget obstruction are by kaleidoKurt's research team. -/
namespace SplitBudgetFloor
open TwoSeed AurifPure

private def lg (t : ℕ) := (5^t).log2
private def L (t : ℕ) : ℚ := 5^t / 2^(lg t)

private theorem table_one : ∀t:Fin 27, 1 ≤ L t.val ∧ L t.val/2 < 511/512 := by
  decide +kernel

private theorem table_two : ∀t u:Fin 27, 0<t.val → 0<u.val → t.val+u.val ≤ 26 →
    L t.val*L u.val ≤ (13/8)*(513/512)^2 →
    (L t.val ≥ (4/3)*(511/512) ∨ L u.val ≥ (4/3)*(511/512) ∨
      L t.val*L u.val ≤ (39/32)*(513/512)^2) → False := by decide +kernel

private theorem band {h : ℕ} (large : 10 ≤ h) (side : Bool) :
    511*2^(2*h+1) ≤ 512*half h side ∧ 512*half h side ≤ 513*2^(2*h+1) := by
  let b := 2^h
  have lb : 1024 ≤ b := Nat.pow_le_pow_right (by decide : 0<2) large
  have y : 2^(2*h+1)=2*b^2 := by rw [pow_succ,show 2*h=h*2 by omega,pow_mul];change b^2*2=_;ring
  have bh : 2^(h+1)=2*b := by rw [pow_succ];ring
  have bb := Nat.mul_le_mul_left b lb
  rw [y]
  cases side with
  | false =>
    change _ ≤ 512*(1+2^(h+1)*(b-1)) ∧ 512*(1+2^(h+1)*(b-1)) ≤ _
    rw [bh]
    have sub : b-1+1=b := by omega
    have eq := congrArg (b*·) sub
    constructor <;> nlinarith only [bb,lb,eq]
  | true =>
    change _ ≤ 512*(1+2^(h+1)*(b+1)) ∧ 512*(1+2^(h+1)*(b+1)) ≤ _
    rw [bh]
    constructor <;> nlinarith only [bb,lb]

private theorem calibrate {h i t : ℕ} {S : Finset ℕ} (large : 10 ≤ h) (side : Bool)
    (ps : ∀p∈S,p.Prime ∧ p≠2) (cap : mass S ≤ 13/8)
    (E : half h side*up S=2^i*5^t*down S) (ts : t ≤ 26) :
    0<t ∧ mass S*(511/512) ≤ L t ∧ L t ≤ mass S*(513/512) := by
  have tp : 0<t := by
    by_contra! z
    have tz : t=0 := by omega
    exact pure_half_impossible large ps cap side (by simpa [tz] using E)
  have spos (p : ℕ) (hp : p∈S) := (ps p hp).1.pos
  have dn : (0:ℚ)<down S := by exact_mod_cast pos_down spos
  let m := 2*h+1
  let D : ℚ := (2:ℚ)^m
  let H : ℚ := half h side
  let Y : ℚ := (2:ℚ)^i*5^t
  have Dp : 0<D := by dsimp [D];positivity
  obtain ⟨lb,ub⟩ := band large side
  have lower : 511/512*D ≤ H := by
    have h : 511*D ≤ 512*H := by dsimp [D,H,m];exact_mod_cast lb
    linarith
  have upper : H ≤ 513/512*D := by
    have h : 512*H ≤ 513*D := by dsimp [D,H,m];exact_mod_cast ub
    linarith
  have ev : H*mass S=Y := by
    rw [mass_eq spos]
    field_simp
    dsimp [H,Y]
    exact_mod_cast (show half h side*up S=down S*(2^i*5^t) by rw [E];ring)
  have one : 1 ≤ mass S := by simpa [mass] using submass (Finset.empty_subset S)
  have lo := mul_le_mul_of_nonneg_right lower (show 0 ≤ mass S by linarith)
  have hi := mul_le_mul_of_nonneg_right upper (show 0 ≤ mass S by linarith)
  rw [ev] at lo hi
  have norms := table_one ⟨t,by omega⟩
  change 1 ≤ L t ∧ L t/2 < 511/512 at norms
  have V : Y=(2:ℚ)^(i+lg t)*L t := by
    dsimp [Y,L];rw [pow_add];field_simp
  have eq : i+lg t=m := by
    rcases lt_trichotomy (i+lg t) m with sl|sq|sb
    · have d := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show i+lg t+1 ≤ m by omega)
      rw [pow_succ] at d
      change _ ≤ D at d
      have c := mul_le_mul_of_nonneg_right d (show 0 ≤ L t by linarith [norms.1])
      rw [V] at lo
      have l := mul_le_mul_of_nonneg_right one (show 0 ≤ 511/512*D by positivity)
      have k := mul_lt_mul_of_pos_right norms.2 Dp
      nlinarith only [c,lo,l,k]
    · exact sq
    · have d := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show m+1 ≤ i+lg t by omega)
      rw [pow_succ] at d
      change D*2 ≤ _ at d
      have c := mul_le_mul_of_nonneg_left norms.1 (show (0:ℚ) ≤ 2^(i+lg t) by positivity)
      rw [V] at hi
      have u := mul_le_mul_of_nonneg_right cap (show 0 ≤ 513/512*D by positivity)
      nlinarith only [c,d,hi,u,Dp]
  rw [V,eq] at lo hi
  change 511/512*D*mass S ≤  D*L t at lo
  change D*L t ≤ 513/512*D*mass S at hi
  refine ⟨tp,?_,?_⟩
  · apply le_of_mul_le_mul_left (a:=D) _ Dp
    linarith
  · apply le_of_mul_le_mul_left (a:=D) _ Dp
    linarith


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- For binary exponent at least 42, a bounded binary forest must spend at
least 26 five-adic units on its successors. -/
theorem budget_floor {n : ℕ} {F G : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%4=2) (al : 42 ≤ padicValNat 2 n)
    (b : Budget n F G) : 26 ≤ units 5 F := by
  obtain ⟨ps,n5,E⟩ := setup hn hs
  let a := padicValNat 2 n
  let e := n.factorization 5
  have a4 : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  let h := a/4
  have ax : a=2*(2*h+1) := by dsimp [h];omega
  have hl : 10 ≤ h := by change 42 ≤ a at al;dsimp [h];omega
  have splitE : half h false*half h true=2^a+1 := by
    rw [half_product,show (4:ℕ)=2^2 by decide,←pow_mul,←ax]
  have sub : F ⊆ ordinary n := b.partition.cover ▸ Finset.subset_union_left
  have PF (p : ℕ) (pm : p∈F) := ps p (sub pm)
  obtain ⟨i,j,eq⟩ := b.partition.left
  have val := value (fun q hq => ⟨(PF q hq).1,fun (h:q=5) => n5 (sub (h ▸ hq))⟩)
    (by decide : Nat.Prime 5) (by positivity) (by positivity : 0<2^i*5^j) eq
  rw [v5,(seed_units ps E a4 he).1] at val
  change (2^a+1)*up F=2^i*5^j*down F at eq
  rw [←splitE] at eq
  obtain ⟨C,D,X,Y,dis,un,ec,ed,xy⟩ := split F PF _ _ _ eq
  obtain ⟨ic,tc,rfl⟩ := smooth (xy ▸ dvd_mul_right X Y : X∣2^i*5^j)
  obtain ⟨id,td,rfl⟩ := smooth (xy ▸ dvd_mul_left Y (2^ic*5^tc) : Y∣2^i*5^j)
  have vg := congrArg (fun x : ℕ => x.factorization 5) xy
  simp only [Nat.factorization_mul (by positivity : 2^ic*5^tc≠0) (by positivity : 2^id*5^td≠0),
    Finsupp.add_apply,v5] at vg
  have fc : C⊆F := un ▸ Finset.subset_union_left
  have fd : D⊆F := un ▸ Finset.subset_union_right
  have cap := binary_cap ps b.partition he
  have sc := submass fc
  have sd := submass fd
  by_contra! bad
  have lim : tc+td ≤ 26 := by omega
  obtain ⟨tc0,lc,uc⟩ := calibrate hl false (fun p hp => PF p (fc hp)) (sc.trans cap) ec (by omega)
  obtain ⟨td0,ld,ud⟩ := calibrate hl true (fun p hp => PF p (fd hp)) (sd.trans cap) ed (by omega)
  have cm : 1 ≤ mass C := by simpa [mass] using submass (Finset.empty_subset C)
  have dm : 1 ≤ mass D := by simpa [mass] using submass (Finset.empty_subset D)
  have fg : mass C*mass D=mass F := by rw [←un];exact (Finset.prod_union dis).symm
  have cd := mul_le_mul uc ud (by linarith [ld] : 0 ≤ L td) (by linarith : 0 ≤ mass C*(513/512))
  have mult : L tc*L td ≤ mass F*(513/512)^2 := by rw [←fg];nlinarith only [cd]
  apply table_two ⟨tc,by omega⟩ ⟨td,by omega⟩ tc0 td0 lim (mult.trans (by gcongr))
  obtain ⟨q,qP,dq,_⟩ := EvenMarkedThirteen.small_three ps E (by omega) (by omega) he
  obtain ⟨child,_,_,_,_,_,_,_⟩ := facts ps (hK5 e) E
  have pm := child 3 (by decide) (by decide) (by decide) q qP dq
  change 3∈ordinary n at pm
  rw [←b.partition.cover] at pm
  have threewt (S : Finset ℕ) (h3 : 3∈S) : 4/3 ≤ mass S := by
    have t := submass (Finset.singleton_subset_iff.mpr h3)
    norm_num [mass,wt] at t ⊢
    exact t
  rcases Finset.mem_union.mp pm with pF|pG
  · rw [←un] at pF
    rcases Finset.mem_union.mp pF with pC|pD
    · exact Or.inl (by change 4/3*(511/512) ≤ L tc;linarith [threewt C pC])
    · exact Or.inr (Or.inl (by change 4/3*(511/512) ≤ L td;linarith [threewt D pD]))
  · apply Or.inr;apply Or.inr
    change L tc*L td ≤ 39/32*(513/512)^2
    have grp := groups ps b.partition he
    have extra : ({3,7,13}:Finset ℕ)⊆G := Finset.insert_subset pG grp
    have gm := submass extra
    have gm0 : mass ({3,7,13}:Finset ℕ)=64/39 := by norm_num [mass,wt,Finset.prod_insert]
    rw [gm0] at gm
    have total : ((1+1/(2:ℚ)^a)*mass F)*((1+1/(5:ℚ)^e)*mass G)=2 := by
      change ((1+1/(2:ℚ)^(padicValNat 2 n))*mass F)*((1+1/(5:ℚ)^(n.factorization 5))*mass G)=2
      rw [b.binary_identity,b.five_identity,pow_succ (2:ℚ)];field_simp
    have fm : 1 ≤ mass F := cm.trans sc
    have xl : mass F ≤ (1+1/(2:ℚ)^a)*mass F := by
      rw [add_mul,one_mul];linarith [show 0 ≤ 1/(2:ℚ)^a*mass F by positivity]
    have yl : mass G ≤ (1+1/(5:ℚ)^e)*mass G := by
      rw [add_mul,one_mul];linarith [show 0 ≤ 1/(5:ℚ)^e*mass G by positivity]
    have both := mul_le_mul xl yl (by linarith : 0 ≤ mass G) (by linarith : 0 ≤ (1+1/(2:ℚ)^a)*mass F)
    rw [total] at both
    have mulg := mul_le_mul_of_nonneg_left gm (show 0 ≤ mass F by linarith)
    linarith


structure HalfBudget (h : ℕ) (side : Bool) (S : Finset ℕ) : Prop where
  identity : half h side*up S=2^(units 2 S)*5^(units 5 S+(half h side).factorization 5)*down S
  ancestors : ∀p∈S, hasAncestor S (half h side) p

theorem actual_halves {n : ℕ} {F G : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (el : 2<n.factorization 5) (he : n.factorization 5%4=2) (b : Budget n F G) :
    let h := padicValNat 2 n/4
    ∃ C D, Disjoint C D ∧ C∪D=F ∧ HalfBudget h false C ∧ HalfBudget h true D := by
  obtain ⟨ps,n5,_⟩ := setup hn hs
  let a := padicValNat 2 n
  let h := a/4
  have a4 : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs el he
  have ax : a=2*(2*h+1) := by dsimp [h];omega
  have se : half h false*half h true=2^a+1 := by
    rw [half_product,show (4:ℕ)=2^2 by decide,←pow_mul,←ax]
  have sub : F⊆ordinary n := b.partition.cover ▸ Finset.subset_union_left
  have PF (p : ℕ) (pm : p∈F) := ps p (sub pm)
  obtain ⟨i,j,eq⟩ := b.partition.left
  change (2^a+1)*up F=2^i*5^j*down F at eq
  rw [←se] at eq
  obtain ⟨C,D,X,Y,dis,un,ec,ed,xy⟩ := split F PF _ _ _ eq
  have certify (side : Bool) (S : Finset ℕ) (sf : S⊆F) (Z : ℕ)
      (div : Z∣2^i*5^j) (eq : half h side*up S=Z*down S) : HalfBudget h side S := by
    obtain ⟨k,t,rfl⟩ := smooth div
    have sps (p : ℕ) (pm : p∈S) := PF p (sf pm)
    have sn : 5∉S := fun z => n5 (sub (sf z))
    have pos : 0<half h side := by cases side <;> simp [half,term]
    have nd : ¬2∣half h side := by
      cases side <;> simp [half,term,pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    have vtwo := value sps Nat.prime_two pos (by positivity : 0<2^k*5^t) eq
    have vfive := value (fun p hp => ⟨(sps p hp).1,fun (z:p=5) => sn (z ▸ hp)⟩)
      (by decide : Nat.Prime 5) pos (by positivity : 0<2^k*5^t) eq
    rw [v2,Nat.factorization_eq_zero_of_not_dvd nd,zero_add] at vtwo
    rw [v5,add_comm] at vfive
    exact ⟨by simpa [←vtwo,←vfive] using eq,fun p hp => ancestor sps ⟨k,t,eq⟩ sn hp⟩
  exact ⟨C,D,dis,un,certify false C (un ▸ Finset.subset_union_left) X (xy ▸ dvd_mul_right X Y) ec,
    certify true D (un ▸ Finset.subset_union_right) Y (xy ▸ dvd_mul_left Y X) ed⟩

end SplitBudgetFloor
