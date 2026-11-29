import RowConstants

/-! # The exact polynomial data behind the finite certificate

The two construction proofs below retain the data ordinarily hidden by the
existentials of CertificateAssembly.rawWindow_of_frozen_pencil and
RawWindow.certificate. Their arithmetic arguments are those of Certificate. -/
namespace Erdos396.CertificateAssembly
open Polynomial Finset Filter CyclotomicSupply
private theorem expose_raw_pencil {L c M d τ C₀ r V : ℕ} (g B : Fin L → ℕ)
    (b : Row g → ℕ) (hc : 0<c) (hM : 0<M) (hC₀ : 0<C₀) (hco : d.Coprime M)
    (halign : d∣c+M*(L+1)) (hbase : M∣C₀*τ^(∏ j,g j)+c)
    (hg : ∀ i, 0<g i) (ho : ∀ i, Odd (g i)) (hB : ∀ i,0<B i)
    (hC : ∀ i,C₀=siteCoefficient c M i*(B i)^(g i))
    (rows : ∀ j, 0<(rowPoly g B j).natDegree ∧ 0<(rowPoly g B j).leadingCoeff ∧
      Irreducible ((rowPoly g B j).map (Int.castRingHom ℚ)) ∧ (rowPoly g B j).eval 0=1)
    (w : WindowClass g B c M d τ r V b) : ∃ R : RawWindow L d (Row g), R.F = rowPoly g B ∧ R.b = b ∧
      (∀ x : ℕ, M*(R.E.eval (x:ℤ)).natAbs=C₀*(R.s.toNat+R.V*x)^(∏ j,g j)+c+M*L) ∧
      ∀ x : ℕ, 0≤R.E.eval (x:ℤ) := by
  classical
  let D := ∏ i,g i
  let a := @siteCoefficient L c M
  let P := ∏ i,a i
  let K := (P*∏ j,b j)/M^L
  have hD : 0<D := Finset.prod_pos fun i _ => hg i
  have hbase' : M∣C₀*r^D+c := by
    have he : C₀*r^D+c≡C₀*τ^D+c [MOD M] :=
      ((Nat.ModEq.refl C₀).mul (w.designated_class.pow D)).add (Nat.ModEq.refl c)
    exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr hbase))
  obtain ⟨E₀,hdE,hlE,hE⟩ := cyclic_endpoint hC₀ hD hM w.positive w.modulus_dvd
    hbase' hco w.align_dvd w.zero_class halign
  let n₀ (x : ℕ) := (E₀.eval (x:ℤ)).natAbs
  have hn₀ (x : ℕ) : M*n₀ x=C₀*(r+V*x)^D+c+M*L := by
    simpa only [n₀,add_comm (V*x) r] using (hE x).2.1
  have hmarks := pencil_marks g B b hM hg hB hC w n₀ hn₀
  obtain ⟨u,q,hq,hqS,hlift⟩ := refine_fixed_carries E₀ (hdE ▸ hD) (fun x => (hE x).1) V K
  let step := V*q
  let base := r+V*u
  let ξ (x : ℕ) := u+q*x
  let t (x : ℕ) := r+V*ξ x
  let E := E₀.comp (affine (u:ℤ) q)
  have hEcomp : E₀.comp (affine (u:ℤ) q)=C ((1:ℕ):ℤ)*E := by simp [E]
  have hev (x : ℕ) : E.eval (x:ℤ)=E₀.eval (ξ x:ℤ) := by
    change (E₀.comp (affine (u:ℤ) q)).eval (x:ℤ)=_
    rw [eval_comp,eval_affine]
    congr 1
    simp [ξ,add_comm]
  have hpar (x : ℕ) : (step:ℤ)*(x:ℤ)+base=(t x:ℤ) := by
    dsimp [base,step,t,ξ]
    ring
  have hP : 0<P := Finset.prod_pos fun i _ => Nat.add_pos_left hc _
  have hVstep : V∣step := dvd_mul_right _ _
  refine ⟨{
    E := E, F := rowPoly g B, s := (base:ℤ), V := step, M := M, A := P, b := b
    positiveV := Nat.mul_pos w.positive hq, positiveM := hM, positiveA := hP
    positiveB := w.cofactor_pos, modulus_dvd := w.modulus_dvd.trans hVstep
    fixed_support := fun p _ hp => (hp.trans w.fixed_dvd).trans hVstep
    cofactor_dvd := fun i => (w.cofactor_dvd i).trans hVstep
    cofactor_at_origin := fun i => w.cofactor_at u i
    exact_at_origin := fun p hp hd i => w.exact_at u i p hp (refined_support hp hqS hd)
    endpoint_degree := ?_, endpoint_lead := leadingCoeff_normalized_pos hq (by decide) hlE hEcomp
    row_degree := fun j => (rows j).1, row_lead := fun j => (rows j).2.1
    row_irreducible := fun j => (rows j).2.2.1, row_at_zero := fun j => (rows j).2.2.2
    distinct_rows := rows_injective g B hM ho hC (fun j => (rows j).1)
    numerator_identity := ?_, aligned := ?_, fixed_carry := ?_, moving_carry := ?_
  },rfl,rfl,?_,?_⟩
  · rw [natDegree_normalized hq (by decide) hEcomp,hdE]
    exact hD
  · intro x
    rw [hpar]
    apply ascending_site_product (E.eval (x:ℤ)) a
      (fun i k => (rowPoly g B ⟨i,k⟩).eval (t x:ℤ))
    intro i
    have h := site_eval_product g B i (t x:ℤ) (ho i) (hC i)
    change (M:ℤ)*(E.eval (x:ℤ)-(L:ℤ)+(i.val+1)) =
      ((c+M*(i.val+1):ℕ):ℤ)*∏ k : {h : ℕ // h∈(g i).divisors},(rowPoly g B ⟨i,k⟩).eval (t x:ℤ)
    rw [←h,hev]
    have haa := hn₀ (ξ x)
    have heint : (M:ℤ)*E₀.eval (ξ x:ℤ)=(C₀:ℤ)*(t x:ℤ)^D+c+(M:ℤ)*L := by
      have hn : ((n₀ (ξ x):ℕ):ℤ)=E₀.eval (ξ x:ℤ) := Int.natAbs_of_nonneg (hE _).1
      rw [←hn]
      exact_mod_cast haa
    change (M:ℤ)*(E₀.eval (ξ x:ℤ)-(L:ℤ)+(i.val+1)) =
      (C₀:ℤ)*(t x:ℤ)^D+((c+M*(i.val+1):ℕ):ℤ)
    rw [mul_add,mul_sub,heint]
    push_cast
    ring
  · exact Filter.Eventually.of_forall fun x => by rw [hev]; exact (hE (ξ x)).2.2
  · intro p hp _
    have hpp := Nat.mem_primeFactors.mp hp
    have hmem : p∈V.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hpp.1,refined_support hpp.1 hqS hpp.2.1,w.positive.ne'⟩
    exact Filter.Eventually.of_forall fun x => by rw [hev]; exact hlift x p hmem
  · intro j
    filter_upwards [(tendsto_natural_progression hq u).eventually (hmarks j)] with x hx
    rw [hpar,hev]
    exact hx

  · intro x
    change M*(E.eval (x:ℤ)).natAbs=C₀*((base:ℤ).toNat+step*x)^D+c+M*L
    rw [hev,Int.toNat_natCast]
    have he : base+step*x=r+V*(ξ x) := by dsimp [base,step,ξ]; ring
    rw [he]
    exact hn₀ (ξ x)
  · intro x
    change 0≤E.eval (x:ℤ)
    rw [hev]
    exact (hE (ξ x)).1
private theorem expose_normalized_rows {L d : ℕ} {ι : Type*} [Fintype ι] (R : RawWindow L d ι) :
    ∃ (F : Erdos396.BalancedRows.Family L d) (G : ι → ℤ[X]),
      F.E=R.E ∧ F.fs=Finset.univ.image G ∧
      ∀ j, (R.F j).comp (affine R.s R.V) = C (R.b j : ℤ) * G j := by
  classical
  choose G hG using (fun i => factor_affine (R.F i) (R.cofactor_dvd i) (R.cofactor_at_origin i))
  let fs := Finset.univ.image G
  have hi : Function.Injective G :=
    normalized_injective R.positiveV R.positiveB R.distinct_rows R.row_at_zero hG
  have hdeg i : 0<(G i).natDegree := by
    rw [natDegree_normalized R.positiveV (R.positiveB i) (hG i)]
    exact R.row_degree i
  have hlc i : 0<(G i).leadingCoeff :=
    leadingCoeff_normalized_pos R.positiveV (R.positiveB i) (R.row_lead i) (hG i)
  have hadm := normalized_common_avoidance R.F G R.b R.row_at_zero hG R.exact_at_origin
  have hfs : SchinzelCondition fs := by
    intro p hp
    obtain ⟨n,hn⟩ := hadm p hp
    refine ⟨n,?_⟩
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact hn i
  have hbun : ∀ f ∈ fs, BunyakovskyCondition f := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    have hprim : (G i).IsPrimitive := primitive_of_no_fixed_prime (fun p hp => by
      obtain ⟨n,hn⟩ := hadm p hp
      exact ⟨n,hn i⟩)
    have hg0 : G i≠0 := fun hz => (hlc i).ne' (leadingCoeff_eq_zero.mpr hz)
    refine ⟨?_, (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr
      (irreducible_normalized_map R.positiveV (R.positiveB i) (hG i) (R.row_irreducible i)),hlc i⟩
    rw [degree_eq_natDegree hg0]
    exact WithBot.coe_le_coe.mpr (hdeg i)
  let P (x : ℕ) := ∏ i, ((G i).eval (x:ℤ)).natAbs
  let W (x : ℕ) := windowAbs L (R.E.eval (x:ℤ))
  let A := R.A * ∏ i, R.b i
  have hap : 0<A := Nat.mul_pos R.positiveA (Finset.prod_pos (fun i _ => R.positiveB i))
  have hm : 0<R.M^L := pow_pos R.positiveM _
  have hcop : (R.M^L).Coprime (P 0) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro i _
    apply Nat.coprime_of_dvd
    intro p hp hd hpg
    have h0 := normalized_base_unit (hG i) (R.exact_at_origin p hp (hd.trans R.modulus_dvd) i)
    exact h0 (Int.natCast_dvd.mpr hpg)
  have hprod (x : ℕ) : R.M^L*W x=A*P x := by
    rw [show W x=windowAbs L (R.E.eval (x:ℤ)) from rfl,R.numerator_identity,
      abs_product_normalized hG]
    exact (mul_assoc _ _ _).symm
  obtain ⟨K,hK,hAK,hwindow⟩ := integral_fixed_content hm hap W P hcop hprod
  have hKvalue : A/R.M^L=K := by rw [hAK,Nat.mul_div_cancel_left _ hm]
  have hKsupport {p : ℕ} (hp : p.Prime) (hd : p∣K) : p∣R.V := by
    have hpa : p∣A := hAK ▸ (dvd_mul_of_dvd_right hd _)
    rcases hp.dvd_mul.mp hpa with hpa | hpb
    · exact R.fixed_support p hp hpa
    · obtain ⟨i,_,hpi⟩ := (hp.prime.dvd_finsetProd_iff R.b).mp hpb
      exact hpi.trans (R.cofactor_dvd i)
  have hbig : ∀ᶠ x : ℕ in atTop, ∀ i, (K:ℤ)<(G i).eval (x:ℤ) :=
    Filter.eventually_all.mpr (fun i => eventually_eval_gt _ (hdeg i) (hlc i) K)
  have hcarry : ∀ᶠ x : ℕ in atTop, ∀ i,
      let u := ((G i).eval (x:ℤ)).natAbs
      u^2 ≤ 2*((R.E.eval (x:ℤ)).natAbs%u^2) := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [R.moving_carry i] with x hx
    simpa only [eval_normalized (hG i),Int.natAbs_mul,Int.natAbs_natCast,
      Nat.mul_div_cancel_left _ (R.positiveB i)] using hx
  have hfc : ∀ᶠ x : ℕ in atTop, ∀ p ∈ R.V.primeFactors, L<p →
      let n := (R.E.eval (x:ℤ)).natAbs
      K.factorization p ≤ n.centralBinom.factorization p := by
    apply R.V.primeFactors.eventually_all.mpr
    intro p hp
    by_cases hL : L<p
    · exact (R.fixed_carry p hp hL).mono fun _ h _ => hKvalue ▸ h
    · exact Filter.Eventually.of_forall (fun _ hh => (hL hh).elim)
  have hall := (eventually_atTop.mp (by
    filter_upwards [eventually_eval_gt R.E R.endpoint_degree R.endpoint_lead L,
      eventually_injective_values G hi hdeg hlc,hbig,hcarry,hfc,R.aligned]
      with x he hinj hbound hc hf ha
    let n := (R.E.eval (x:ℤ)).natAbs
    let U := fs.image fun f => (f.eval (x:ℤ)).natAbs
    have hn : L≤n := by
      change L≤(R.E.eval (x:ℤ)).natAbs
      exact_mod_cast (he.le.trans Int.le_natAbs)
    have he0 : 0≤R.E.eval (x:ℤ) := le_trans (by exact_mod_cast (Nat.zero_le L)) he.le
    have hW : n.descFactorial L=K*P x :=
      (windowAbs_eq_descFactorial he0 hn).symm.trans (hwindow x)
    have hU : U.prod id=P x := by
      change ((Finset.univ.image G).image (fun f => (f.eval (x:ℤ)).natAbs)).prod id=P x
      rw [Finset.image_image]
      exact Finset.prod_image (f := id) (s := Finset.univ)
        (g := fun i => ((G i).eval (x:ℤ)).natAbs) hinj.injOn
    refine ⟨hn,ha,?_,?_,?_⟩
    · rw [hU,hW]
    · intro p hp hL
      obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
      have hmem : p∈R.V.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr,hKsupport hpr hpd,R.positiveV.ne'⟩
      exact hf p hmem hL
    · intro u hu
      obtain ⟨f,hf',rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf'
      refine ⟨?_,hc i⟩
      exact_mod_cast ((hbound i).trans_le Int.le_natAbs)
    : ∀ᶠ x : ℕ in atTop, let n := (R.E.eval (x:ℤ)).natAbs
                          let U := fs.image (fun f => (f.eval (x:ℤ)).natAbs)
                          L ≤ n ∧ d ∣ n+1 ∧ n.descFactorial L ∣ K * U.prod id ∧
                          (∀ p ∈ K.primeFactors, L<p → K.factorization p ≤ n.centralBinom.factorization p) ∧
                          ∀ u ∈ U, K<u ∧ u^2 ≤ 2*(n%u^2)))
  obtain ⟨T,hT⟩ := hall
  exact ⟨⟨R.E,fs,K,T,R.endpoint_degree,hK,hbun,hfs,hT⟩,G,rfl,rfl,hG⟩


/-- Distinct normalized rows have only bounded common prime divisors at every parameter. -/
def Separated {L d : ℕ} (F : Erdos396.BalancedRows.Family L d) : Prop :=
  ∃ B : ℕ, ∀ f ∈ F.fs, ∀ g ∈ F.fs, f≠g → ∀ t p : ℕ,
    p ∣ (f.eval (t:ℤ)).natAbs → p ∣ (g.eval (t:ℤ)).natAbs → p≤B

private theorem separated_of_rows {L d : ℕ} {F : Erdos396.BalancedRows.Family L d}
    {ι : Type*} [Fintype ι] (R : RawWindow L d ι) (G : ι → ℤ[X])
    (hfs : F.fs=Finset.univ.image G)
    (norm : ∀ j, (R.F j).comp (affine R.s R.V)=C (R.b j:ℤ)*G j)
    (sep : ∀ j k, j≠k → (R.F j).resultant (R.F k) (R.F j).natDegree (R.F k).natDegree≠0) :
    Separated F := by
  classical
  let val (j k : ι) := ((R.F j).resultant (R.F k) (R.F j).natDegree (R.F k).natDegree).natAbs
  refine ⟨Finset.univ.sup (fun j => Finset.univ.sup (val j)),?_⟩
  intro f hf g hg hne t p hpf hpg
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hfs ▸ hf)
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (hfs ▸ hg)
  have hit (i : ι) (h : p ∣ ((G i).eval (t:ℤ)).natAbs) :
      (p:ℤ) ∣ (R.F i).eval ((R.V:ℤ)*(t:ℤ)+R.s) := by
    rw [eval_normalized (norm i)]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h) _
  obtain ⟨_,_,_,_,bez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    (R.F j) (R.F k) le_rfl le_rfl (Or.inl (R.row_degree j).ne')
  have evalBez := congrArg (Polynomial.eval ((R.V:ℤ)*(t:ℤ)+R.s)) bez
  simp only [eval_add,eval_mul,eval_C] at evalBez
  have hd : p∣val j k := Int.natCast_dvd.mp (evalBez ▸ dvd_add
    (dvd_mul_of_dvd_left (hit j hpf) _) (dvd_mul_of_dvd_left (hit k hpg) _))
  have hpos : 0<val j k := Int.natAbs_pos.mpr (sep j k (fun he => hne (congrArg G he)))
  exact (Nat.le_of_dvd hpos hd).trans ((Finset.le_sup (s:=Finset.univ) (f:=val j) (Finset.mem_univ k)).trans
    (Finset.le_sup (s:=Finset.univ) (f:=fun i => Finset.univ.sup (val i)) (Finset.mem_univ j)))

/-- Both the endpoint and its rows are the explicitly normalized cyclotomic pencil. -/
def IsPencil {L d : ℕ} (F : Erdos396.BalancedRows.Family L d) : Prop :=
  ∃ (g B : Fin L → ℕ) (M C₀ c V : ℕ) (s : ℤ) (b : Row g → ℕ) (G : Row g → ℤ[X]),
    0<M ∧ 0<C₀ ∧ 0<V ∧ (∀ j, 0<b j) ∧ F.fs=Finset.univ.image G ∧
    (∀ j, (rowPoly g B j).comp (affine s V)=C (b j:ℤ)*G j) ∧
    (∀ x : ℕ, M*(F.E.eval (x:ℤ)).natAbs=C₀*(s.toNat+V*x)^(∏ j,g j)+c+M*L) ∧
    (∀ f ∈ F.fs, f.leadingCoeff.natAbs^F.E.natDegree < F.E.leadingCoeff.natAbs^f.natDegree) ∧ Separated F

theorem pencil_exists (L d : ℕ) (hL : 19≤L) (hd : 0<d) :
    ∃ F : Erdos396.BalancedRows.Family L d, IsPencil F := by
  obtain ⟨g,B,M,τ,C₀,c,t,V,b,hM,hMd,halign,hbase,hC,hc,ho,hp,hB,row,hf⟩ :=
    precertificate L d (by omega) hd
  obtain ⟨R,hrow,hb,heval,hnon⟩ := expose_raw_pencil g B b hc hM hC hMd halign hbase
    hp ho (fun i => (hB i).1) (fun i => (hB i).2.2) row hf
  obtain ⟨F,G,hE,hfs,hG⟩ := expose_normalized_rows R
  refine ⟨F,g,B,M,C₀,c,R.V,R.s,b,G,hM,hC,R.positiveV,hb ▸ R.positiveB,hfs,?_,hE ▸ heval,?_,?_⟩
  · intro j
    simpa only [hrow,hb] using hG j
  · intro f hf
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hfs ▸ hf)
    let D := ∏ i, g i
    have hD : 0<D := Finset.prod_pos fun i _ => hp i
    have hE' := endpoint_law hM hC hD R.positiveV hnon
      (h:=c+M*L) (fun x => by simpa [Nat.add_assoc] using heval x)
    obtain ⟨ed,lead⟩ := hE'
    have hbj : 0<b j := hb ▸ R.positiveB j
    have hgj : 0<(G j).natDegree := by
      rw [natDegree_normalized R.positiveV (R.positiveB j) (hG j)]
      exact R.row_degree j
    have hrownorm : (rowPoly g B j).comp (affine R.s R.V)=C (b j:ℤ)*G j := by
      simpa only [hrow,hb] using hG j
    obtain ⟨e,β⟩ := row_law g B j hp (hB j.1).1 R.positiveV hbj hrownorm
    rw [hE,ed]
    apply strict_coefficient hgj R.positiveV (hB j.1).1 hbj
      (a:=c+M*(j.1.val+1)) (M:=M) (by rw [Nat.mul_add,Nat.mul_one]; omega) e
      (full_degree g j.1).symm _ β
    rw [←(hB j.1).2.2]
    exact lead
  · apply separated_of_rows R G hfs hG
    intro j k hn
    rw [congrFun hrow j,congrFun hrow k]
    exact rows_resultant g B hM ho (fun i => (hB i).2.2) hn

noncomputable def pencil (L d : ℕ) (hL : 19≤L) (hd : 0<d) :=
  (pencil_exists L d hL hd).choose

theorem pencil_isPencil (L d : ℕ) (hL : 19≤L) (hd : 0<d) : IsPencil (pencil L d hL hd) :=
  (pencil_exists L d hL hd).choose_spec

theorem pencil_separated (L d : ℕ) (hL : 19≤L) (hd : 0<d) : Separated (pencil L d hL hd) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := pencil_isPencil L d hL hd
  exact h

/-- Product-compatible boxes exist on every normalized row of degree at least two. -/
theorem pencil_boxes (L d : ℕ) (hL : 19≤L) (hd : 0<d) (f : ℤ[X])
    (hf : f ∈ (pencil L d hL hd).fs) (he : 2≤f.natDegree) :
    let E := (pencil L d hL hd).E
    ∃ ss : List ℝ, ss.length=f.natDegree ∧ ss.prod=(f.leadingCoeff.natAbs:ℝ) ∧
      ∀ s∈ss, ∃ J : Erdos396.BalancedRows.Box E.natDegree (E.leadingCoeff.natAbs:ℝ), J.lo<s ∧ s<J.hi := by
  let F := pencil L d hL hd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := pencil_isPencil L d hL hd
  have hlt := hc f hf
  have hE : F.E.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun eq => by simpa [F,eq] using F.positiveDegree)
  have hF : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun eq => by simp [eq] at he)
  apply Erdos396.BalancedRows.product_compatible_boxes F.positiveDegree he
  · exact_mod_cast Int.natAbs_pos.mpr hE
  · exact_mod_cast Int.natAbs_pos.mpr hF
  · exact_mod_cast hlt

#print axioms pencil_boxes
#print axioms pencil_isPencil
end Erdos396.CertificateAssembly
