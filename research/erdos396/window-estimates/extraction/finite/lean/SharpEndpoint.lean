import SingleEndpoint

/-! A shorter modulus for the full single-endpoint theorem. The large-demand case
uses the existing p^(L/p) odd anchor of a truly deficient site. -/
namespace Erdos396.SingleEndpoint
open Finset Erdos396.AnchorCrossing Erdos396.Progression

/-- Least positive e with 2L < p^e+p for a prime p. -/
def sharpExponent (L p : ℕ) := Nat.log p (2*L-p)+1

theorem exponent_iff {p L e : ℕ} (hp : p.Prime) :
    sharpExponent L p ≤ e ↔ 0<e ∧ 2*L<p^e+p := by
  constructor
  · intro h
    have he := (Nat.lt_pow_succ_log_self hp.one_lt (2*L-p)).trans_le (Nat.pow_le_pow_right hp.pos h)
    unfold sharpExponent at h; omega
  · rintro ⟨he,h⟩
    by_cases hsmall : 2*L≤p
    · simp [sharpExponent,Nat.sub_eq_zero_of_le hsmall]; omega
    change Nat.log p (2*L-p)+1≤e
    exact Nat.succ_le_of_lt ((Nat.log_lt_of_lt_pow (by omega : 2*L-p≠0)) (by omega))

def sharpModulus (L : ℕ) :=
  ∏ p ∈ (Nat.primesLE (2*L-3)).erase 2, p^sharpExponent L p

theorem sharpModulus_pos (L : ℕ) : 0 < sharpModulus L :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).pos _

private theorem growth (p u : ℕ) (hp : 3≤p) : 2*(u+4)≤p^(u+2) := by
  induction u with
  | zero =>
    change 8≤p^2
    exact (by decide : 8 ≤ 3^2).trans (Nat.pow_le_pow_left hp 2)
  | succ u ih =>
    calc
      _ ≤ 2*(2*(u+4)) := by omega
      _ ≤ p*(p^(u+2)) := Nat.mul_le_mul (by omega) ih
      _ = _ := by rw [show u+1+2=(u+2)+1 by omega,pow_succ' p (u+2)]

private theorem floor_power {p L : ℕ} (hp : 3≤p) (hL : p^2≤L) : 2*L≤p^(L/p) := by
  let b := L/p
  have hb : p≤b := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by simpa [pow_two] using hL)
  have h3 : 3≤b := by omega
  have he : b=(b-3)+3 := by omega
  have hbig := growth p (b-3) hp
  have hmod := Nat.mod_lt L (by omega : 0<p)
  have hdiv := Nat.mod_add_div L p
  change L%p+p*b=L at hdiv
  have htop : L≤(b+1)*p := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm b p]; omega
  calc
    _ ≤ 2*((b+1)*p) := Nat.mul_le_mul_left _ htop
    _ = (2*((b-3)+4))*p := by rw [show b-3+4=b+1 by omega]; ring
    _ ≤ p^(b-3+2)*p := Nat.mul_le_mul_right _ hbig
    _ = _ := by rw [←pow_succ]; congr 1; change b-3+2+1=b; omega

/-- One aligned small shift suffices. For a one-copy demand the highest
aligned digit already supplies a carry. If the demand has two copies, the
odd anchor supplied by the long descending product is too far away. -/
theorem no_aligned_deficiency {p L n x s e : ℕ} (hp : p.Prime) (ho : p≠2)
    (hL : L≤n) (hx : n-L<x) (hxn : x≤n) (hupper : n≤x+s)
    (hs : 0<s) (hsL : s≤L) (hpdiv : p∣s)
    (he : 0<e) (hcut : 2*L<p^e+p) (hd : p^e∣x+s)
    (hw : n.descFactorial L ∣ n.centralBinom) :
    x.factorization p ≤ carries p x := by
  have hsep : 2*s≤p^e := by
    by_contra! hh
    have hgap := Nat.dvd_sub (dvd_mul_of_dvd_right hpdiv 2) (dvd_pow_self p he.ne')
    have := Nat.le_of_dvd (by omega : 0<2*s-p^e) hgap
    omega
  have hre := Erdos727.Aligned.reflected_valuation hp (by omega : 0<x+s) hd hs (by omega : s<p^e)
  rw [Nat.add_sub_cancel] at hre
  by_cases hsmall : s.factorization p≤1
  · have hm : x+s ≡ (p^e-s)+s [MOD p^e] := by
      rw [Nat.sub_add_cancel (by omega : s≤p^e)]
      exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
    have hr : x%p^e=(p^e-s)%p^e := Nat.ModEq.add_right_cancel' s hm
    rw [Nat.mod_eq_of_lt (by omega : p^e-s<p^e)] at hr
    rw [hre]
    apply hsmall.trans
    apply Erdos396.Relative.valuation_of_carry_interval (t:=e-1) hp
    intro k hk hk'
    rw [show e-1+k=e by omega,hr]; omega
  · by_contra! hbad
    obtain ⟨y,hxy,hyn,_,hy,_,_⟩ := all_deficiencies_anchor hp ho hL hx hxn hw hbad
    have hs2 : p^2 ≤ s := Nat.le_of_dvd hs ((hp.pow_dvd_iff_le_factorization hs.ne').mpr (by omega))
    have hbig := floor_power (by have := hp.two_le; omega : 3≤p) (hs2.trans hsL)
    let E := min e (L/p)
    have hbound : 2*s≤p^E := by
      by_cases h : e≤L/p
      · simpa [E,min_eq_left h] using hsep
      · simpa [E,min_eq_right (by omega : L/p≤e)] using (show 2*s≤p^(L/p) by omega)
    have h1 := (Nat.pow_dvd_pow p (min_le_left e (L/p))).trans hd
    have h2 := (Nat.pow_dvd_pow p (min_le_right e (L/p))).trans hy
    have hdist : p^E ∣ 2*(x+s)-(2*y-1) := Nat.dvd_sub (dvd_mul_of_dvd_right h1 2) h2
    have hle := Nat.le_of_dvd (by omega : 0<2*(x+s)-(2*y-1)) hdist
    omega

theorem sharp_all_sites {L n : ℕ} (hL : 6≤L) (hn : Descending L n)
    (hmod : sharpModulus L ∣ n*(n+1)) : ∀ j<L, n-j∣(n-j).centralBinom := by
  obtain ⟨hLn,hw⟩ := hn
  intro j hj
  let x := n-j
  have hleft : n-L<x := by dsimp [x]; omega
  by_contra hsite
  obtain ⟨p,_,hp,ho,hdef,hpx,_,_,_,_,hpm⟩ := failed_site_anchor hL hLn hleft (Nat.sub_le ..) hw hsite
  have he : n-x=j := Nat.sub_sub_self (by omega)
  rw [he] at hpm
  have hmem : p∈(Nat.primesLE (2*L-3)).erase 2 := mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
  let e := sharpExponent L p
  have hem := (exponent_iff hp (L:=L) (e:=e)).mp le_rfl
  have hprod : p^e∣sharpModulus L := dvd_prod_of_mem _ hmem
  have worker (s : ℕ) (hs : 0<s) (hsL : s≤L) (hu : n≤x+s) (hd : p^e∣x+s) : False := by
    have hps : p∣s := by simpa using Nat.dvd_sub ((dvd_pow_self p hem.1.ne').trans hd) hpx
    exact (Nat.not_le_of_gt hdef) (no_aligned_deficiency hp ho hLn hleft (Nat.sub_le ..) hu hs hsL hps hem.1 hem.2 hd hw)
  obtain hd|hd := split_power hp (by omega) (hprod.trans hmod)
  · have hf : x+j=n := Nat.sub_add_cancel (by omega)
    exact worker j (by have := hp.pos; omega) hj.le (by omega) (hf.symm ▸ hd)
  · have hf : x+(j+1)=n+1 := by dsimp [x]; omega
    exact worker (j+1) (Nat.succ_pos _) hj (by omega) (hf.symm ▸ hd)

theorem erdos727_iff_sharp_endpoint :
    (type_of% @Erdos727.erdos_727) ↔ ∀ L : ℕ, 6≤L → ∃ n : ℕ,
      Descending L n ∧ sharpModulus L ∣ n*(n+1) := by
  constructor
  · intro h L _
    obtain ⟨n,hn,hr⟩ := Erdos396.CongruenceSupply.all_residues h L (sharpModulus L) 0 (sharpModulus_pos L)
    exact ⟨n,hn,dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp hr) _⟩
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro L
    let K := max 6 L
    obtain ⟨n,hn,hm⟩ := h K (le_max_left ..)
    have htop := sharp_all_sites (le_max_left ..) hn hm
    have hLn := (le_max_right 6 L).trans hn.1
    refine ⟨n-L,?_⟩
    intro i hi
    simpa only [show n-(L-1-i)=n-L+i+1 by omega] using
      htop (L-1-i) (lt_of_lt_of_le (by omega : L-1-i<L) (le_max_right 6 L))

set_option maxRecDepth 6000 in
theorem modulus_nineteen : sharpModulus 19 =
    3^4*5^3*7^2*11^2*13^2*17^2*19^2*23*29*31 := by decide +kernel

end Erdos396.SingleEndpoint
#print axioms Erdos396.SingleEndpoint.no_aligned_deficiency
#print axioms Erdos396.SingleEndpoint.sharp_all_sites
#print axioms Erdos396.SingleEndpoint.erdos727_iff_sharp_endpoint
#print axioms Erdos396.SingleEndpoint.modulus_nineteen
