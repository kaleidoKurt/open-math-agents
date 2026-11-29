import OddFivePrimeFactors

/-! A supplier of a majority of the valuation at five must lie in a binary-rooted component. -/
namespace FiveMirror
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

inductive Above (p:ℕ) : ℕ → Prop
| root : Above p p
| lift {r s m:ℕ} (prev:Above p r) (hm:2 ≤ m) (link:s+1=m*r) : Above p s

theorem Above.representation {p r:ℕ} (h:Above p r) :
    ∃M D:ℕ, 0<M ∧ M ≤ D ∧ D<2*M ∧ r+D=M*(p+1) := by
  induction h with
  | root => exact ⟨1,1,by decide,by decide,by decide,by ring⟩
  | @lift r s m prev hm link ih =>
    obtain ⟨M,D,mp,md,di,rep⟩:=ih
    have ml:=Nat.mul_le_mul_left m md
    have upper:=Nat.mul_le_mul_left m (show D+1 ≤ 2*M by omega)
    refine ⟨m*M,m*D+1,by positivity,by omega,?_,?_⟩
    · nlinarith
    · have z:=congrArg (fun x=>m*x) rep
      nlinarith

theorem mirror {X p B k e:ℕ} (big:X=p*B) (five:X=5^e+1) (sup:5^k∣p+1) (ke:k ≤ e) : 5^k∣B+1 := by
  have a:5^k∣B*(p+1):=sup.mul_left B
  have b:5^k∣5^e:=pow_dvd_pow _ ke
  have id:B*(p+1)=(B+1)+5^e := by nlinarith
  rw [id] at a
  exact (Nat.dvd_add_iff_left b).mpr a

theorem majority {p r e k:ℕ} (pp:p.Prime) (p2:p≠2) (supply:5^k∣p+1)
    (ke:k ≤ e) (h:Above p r) (seed:r∣5^e+1) : 2*k ≤ e := by
  by_contra! bad
  obtain ⟨u,ue⟩:=supply
  obtain ⟨B,be⟩:=seed
  obtain ⟨M,D,mp,md,di,rep⟩:=h.representation
  let x:ℕ:=5^k
  have kpos:0<k:=by omega
  have xl:5 ≤ x:=Nat.pow_le_pow_right (by decide : 0<5) kpos
  have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have oddpow:=Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).pow (n:=k))
  have us:2 ≤ u := by
    by_contra! low
    rcases (show u=0∨u=1 by omega) with rfl|rfl <;> simp at ue
    all_goals omega
  change p+1=x*u at ue
  have size:=Nat.mul_le_mul_left x us
  have lower : D*x ≤ M*(p+1) := calc
    D*x ≤ (2*M)*x := Nat.mul_le_mul_right x (by omega)
    _ = M*(x*2) := by ring
    _ ≤ M*(p+1) := Nat.mul_le_mul_left M (ue ▸ size)
  have whole : x∣(r+D)*B := by rw [rep,ue]; exact ⟨M*u*B,by ring⟩
  have ex:x∣5^e:=pow_dvd_pow 5 ke
  have rearr : (r+D)*B=(D*B+1)+5^e := by nlinarith
  rw [rearr] at whole
  have db:x∣D*B+1 := (Nat.dvd_add_iff_left ex).mpr whole
  have bot:=Nat.le_of_dvd (by omega : 0<D*B+1) db
  have trunc : D*(x-1) ≤ r := by
    have id:D*x=D*(x-1)+D := calc D*x=D*((x-1)+1) := by rw [Nat.sub_add_cancel (by omega)]
                                   _ = _ := by ring
    omega
  have low2:=Nat.mul_le_mul_right B trunc
  have low3:=Nat.mul_le_mul_right (x-1) (show x-1 ≤ D*B by omega)
  have square:(x-1)^2 ≤ 5^e+1:=by nlinarith [be]
  have exp: e+1 ≤ 2*k:=by omega
  have tp:=Nat.pow_le_pow_right (by decide : 0<5) exp
  rw [pow_succ,Nat.mul_comm 2 k,pow_mul,pow_two] at tp
  change 5^e*5 ≤ x*x at tp
  have sub:(x-1)+1=x:=Nat.sub_add_cancel (by omega)
  nlinarith

theorem Above.append {p r z:ℕ} (a:Above p r) (b:Above r z) : Above p z := by
  induction b with
  | root => exact a
  | lift prev hm link ih => exact Above.lift ih hm link

theorem Above.le {p r:ℕ} (pos:0<p) (a:Above p r) : p ≤ r := by
  induction a with
  | root => rfl
  | @lift q s m prev hm link ih => have m:=Nat.mul_le_mul_right q hm;omega

theorem reaches {a e:ℕ} {P:Finset ℕ} (hP:∀r∈P,r.Prime ∧ r≠2)
    (E:OddFiveSupply.balance a e P) (p:ℕ) (pm:p∈P) :
    ∃r∈P,Above p r ∧ (r∣2^a+1 ∨ r∣5^e+1) := by
  by_cases ba:p∣2^a+1
  · exact ⟨p,pm,Above.root,Or.inl ba⟩
  by_cases fe:p∣5^e+1
  · exact ⟨p,pm,Above.root,Or.inr fe⟩
  have d:p∣2^(a+1)*5^e*∏r∈P,r := (Finset.dvd_prod_of_mem id pm).mul_left _
  rw [←E] at d
  have pp:=(hP p pm).1
  rcases pp.dvd_mul.mp d with bad|prod
  · rcases pp.dvd_mul.mp bad with bad|bad
    · exact (ba bad).elim
    · exact (fe (by simpa only [Nat.add_comm 1] using bad)).elim
  · obtain ⟨q,qm,dv⟩:=(Prime.dvd_finsetProd_iff pp.prime _).mp prod
    obtain ⟨m,eq⟩:=dv
    have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two (hP p pm).2)
    have qodd:=Nat.odd_iff.mp ((hP q qm).1.odd_of_ne_two (hP q qm).2)
    have m2:2 ≤ m:=by
      by_contra! small
      rcases (show m=0∨m=1 by omega) with rfl|rfl <;> simp at eq
      all_goals omega
    have low:=Nat.mul_le_mul_left p m2
    have pos:=pp.two_le
    have lt:p<q:=by omega
    obtain ⟨r,rm,tree,root⟩:=reaches hP E q qm
    exact ⟨r,rm,(Above.lift Above.root m2 (by simpa only [Nat.mul_comm] using eq)).append tree,root⟩
termination_by (P.sup id)-p
decreasing_by have mx:=Finset.le_sup (f:=id) qm;change q ≤ _ at mx;omega

theorem heavy_forces_binary {a e k p:ℕ} {P:Finset ℕ} (hP:∀r∈P,r.Prime ∧ r≠2)
    (E:OddFiveSupply.balance a e P) (pm:p∈P) (sup:5^k∣p+1) (ke:k ≤ e) (heavy:e<2*k) :
    ∃r∈P,Above p r ∧ r∣2^a+1 := by
  obtain ⟨r,rm,tree,binary|five⟩:=reaches hP E p pm
  · exact ⟨r,rm,tree,binary⟩
  · have m:=majority (hP p pm).1 (hP p pm).2 sup ke tree five
    omega

theorem no_majority_if_e_ge_a {a e k p:ℕ} {P:Finset ℕ} (hP:∀r∈P,r.Prime ∧ r≠2)
    (E:OddFiveSupply.balance a e P) (pm:p∈P) (sup:5^k∣p+1) (ke:k ≤ e) (ae:a ≤ e) : 2*k ≤ e := by
  by_contra! heavy
  obtain ⟨r,_,tree,dr⟩:=heavy_forces_binary hP E pm sup ke heavy
  have pr:=tree.le (hP p pm).1.pos
  have bound:=Nat.le_of_dvd (by positivity : 0<2^a+1) dr
  have big:=Nat.pow_lt_pow_right (by decide : 1<2) (show a<2*k by omega)
  rw [pow_mul] at big
  have est:=Nat.pow_le_pow_left (by decide : 2^2 ≤ 5) k
  obtain ⟨u,eq⟩:=sup
  have odd:=Nat.odd_iff.mp ((hP p pm).1.odd_of_ne_two (hP p pm).2)
  have oddpow:=Nat.odd_iff.mp ((by decide : Odd (5:ℕ)).pow (n:=k))
  have us:2 ≤ u:=by
    by_contra! small
    rcases (show u=0∨u=1 by omega) with rfl|rfl <;> simp at eq
    all_goals omega
  have dbl:=Nat.mul_le_mul_left (5^k) us
  have lg:5 ≤ 5^k:=Nat.pow_le_pow_right (by decide : 0<5) (by omega : 1 ≤ k)
  omega

theorem near_half_cofactor {p r u k:ℕ} (kp:2 ≤ k) (sup:p+1=5^k*u)
    (tree:Above p r) (seed:r∣5^(2*k+1)+1) : u<12 := by
  by_contra! high
  obtain ⟨B,be⟩:=seed
  obtain ⟨M,D,mp,md,di,rep⟩:=tree.representation
  let x:ℕ:=5^k
  have xl:25 ≤ x:=Nat.pow_le_pow_right (by decide : 0<5) kp
  change p+1=x*u at sup
  have full : 5*x*x+1=r*B := by simpa only [x,pow_succ,Nat.mul_comm 2 k,pow_mul,pow_two,pow_zero,mul_one,one_mul,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using be
  have whole : x∣(r+D)*B := by rw [rep,sup];exact ⟨M*u*B,by ring⟩
  have sum:(r+D)*B=(D*B+1)+(5*x*x):=by nlinarith
  rw [sum] at whole
  have db : x∣D*B+1 := (Nat.dvd_add_iff_left (dvd_mul_left x (5*x))).mpr whole
  have lo := Nat.le_of_dvd (by omega : 0<D*B+1) db
  have pbig : 6*D*x ≤ M*(p+1) := calc
    6*D*x ≤ 6*(2*M)*x := Nat.mul_le_mul_right x (Nat.mul_le_mul_left 6 (by omega))
    _=M*(x*12) := by ring
    _ ≤ M*(p+1) := Nat.mul_le_mul_left M (sup ▸ Nat.mul_le_mul_left x high)
  have imp : D*(6*x-1) ≤ r := by
    have eq : D*(6*x)=D*(6*x-1)+D := calc D*(6*x)=D*((6*x-1)+1) := by rw [Nat.sub_add_cancel (by omega)]
                                           _=_ := by ring
    nlinarith
  have l2:=Nat.mul_le_mul_right B imp
  have l3:=Nat.mul_le_mul_right (6*x-1) (show x-1 ≤ D*B by omega)
  have h1:(x-1)+1=x:=Nat.sub_add_cancel (by omega)
  have h2:(6*x-1)+1=6*x:=Nat.sub_add_cancel (by omega)
  nlinarith [Nat.zero_le (x*(x-8)),Nat.sub_add_cancel (show 8 ≤ x by omega)]

end FiveMirror
#print axioms FiveMirror.mirror
#print axioms FiveMirror.majority
#print axioms FiveMirror.no_majority_if_e_ge_a
#print axioms FiveMirror.near_half_cofactor
