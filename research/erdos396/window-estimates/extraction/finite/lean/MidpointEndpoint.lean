import ConsecutiveSupply
import AnchorCrossing
import TopWindow

/-! A single ordinary endpoint at the same width can supply a full run.
At each odd prime a midpoint residue protects all offsets strictly less
than the prime power plus half the prime minus one half. -/
namespace Erdos396.Midpoint
open Finset Erdos396.AnchorCrossing Erdos396.Progression

private theorem small_half {n q : ℕ} (hq : 0<q) (hd : q∣2*n+1) :
    2*(n%q)<q := by
  have hm : 2*(n%q)+1 ≡ 2*n+1 [MOD q] :=
    ((Nat.mod_modEq n q).mul_left 2).add_right 1
  have hr : q∣2*(n%q)+1 := Nat.modEq_zero_iff_dvd.mp
    (hm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  obtain ⟨k,hk⟩ := hr
  have hb := Nat.mod_lt n hq
  have hk2 : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  rw [show k=1 by omega,Nat.mul_one] at hk
  omega

/-- The first offset that can both lose a carry and be a multiple of p
is at least p^e+(p−1)/2 when p^e divides 2n+1. -/
theorem first_possible_loss {p e n x : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hn : p^e∣2*n+1) (hx : p∣x) (hxn : x≤n)
    (hg : carries p x<carries p n) : p^e+(p-1)/2≤n-x := by
  obtain ⟨h,y,_,hxy,hyn,hy,_,hcarry⟩ := carry_gain_anchor hp hp2 hxn hg
  have heh : e<h := by
    by_contra! hle
    exact (Nat.not_le_of_lt (small_half (pow_pos hp.pos _)
      ((Nat.pow_dvd_pow p hle).trans hn))) hcarry
  have hq := (Nat.pow_dvd_pow p heh.le).trans hy
  have hsplit : (2*y-1)+2*(n-y+1)=2*n+1 := by omega
  have htwo : p^e∣2*(n-y+1) := (Nat.dvd_add_right hq).mp (hsplit ▸ hn)
  have hodd := (hp.odd_of_ne_two hp2).pow (n:=e)
  have hdiv : p^e∣n-y+1 := (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left htwo
  have hlen := Nat.le_of_dvd (by omega : 0<n-y+1) hdiv
  have hpy : p∣2*y-1 :=
    (show p∣p^h by simpa only [pow_one] using (Nat.pow_dvd_pow p (show 1≤h by omega))).trans hy
  have hx2 : p∣2*x := dvd_mul_of_dvd_right hx 2
  have hsep : 2*x+(2*(y-x)-1)=2*y-1 := by omega
  have hh := (Nat.dvd_add_right hx2).mp (hsep ▸ hpy)
  have hpbound := Nat.le_of_dvd (by omega : 0<2*(y-x)-1) hh
  omega

def exponent (L p : ℕ) := Nat.log p (L-(p-1)/2-1)+1

def modulus (L : ℕ) := ∏ p ∈ Erdos396.TopWindow.oddBand L, p^exponent L p

theorem reaches_width (L : ℕ) {p : ℕ} (hp : p.Prime) :
    L ≤ p^exponent L p+(p-1)/2 := by
  have he : L-(p-1)/2-1 < p^exponent L p :=
    Nat.lt_pow_succ_log_self hp.one_lt _
  omega

theorem modulus_odd (L : ℕ) : Odd (modulus L) := by
  apply prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by decide : Odd 1)
  intro p hp
  exact ((Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).odd_of_ne_two
    (ne_of_mem_erase hp)).pow

theorem all_sites {L n : ℕ} (hL : 6≤L) (hd : Descending L n)
    (hm : modulus L ∣ 2*n+1) : ∀ j<L, n-j ∣ (n-j).centralBinom := by
  obtain ⟨hn,hw⟩ := hd
  intro j hj
  let x := n-j
  change x ∣ x.centralBinom
  have hxn : x≤n := Nat.sub_le .. 
  have hleft : n-L<x := by dsimp [x]; omega
  have hjx : n-x=j := by dsimp [x]; omega
  by_contra hfail
  obtain ⟨p,y,hp,ho,hlo,hpx,_,_,_,_,hbound⟩ := failed_site_anchor hL hn hleft hxn hw hfail
  have hmem : p∈Erdos396.TopWindow.oddBand L := by
    apply mem_erase.mpr
    exact ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
  have hmod : p^exponent L p ∣ 2*n+1 :=
    (dvd_prod_of_mem (fun v => v^exponent L v) hmem).trans hm
  have hxd : x∣n.descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun j => n-j) (mem_range.mpr hj)
  have hval := (Nat.factorization_le_iff_dvd (by omega : x≠0) (Nat.centralBinom_ne_zero _)).mpr
    (hxd.trans hw) p
  have hdist := first_possible_loss hp ho hmod hpx hxn (hlo.trans_le hval)
  have := reaches_width L hp
  omega

/-- One true descending witness, at exactly the requested width and one
specified midpoint residue at each prime, suffices for the catalogue #727. -/
theorem erdos727_iff_midpoint :
    (type_of% @Erdos727.erdos_727) ↔ ∀ L : ℕ, 6≤L → ∃ n : ℕ,
      Descending L n ∧ modulus L ∣ 2*n+1 := by
  constructor
  · intro h L _
    obtain ⟨r,hr⟩ := modulus_odd L
    obtain ⟨n,hd,hm⟩ := Erdos396.CongruenceSupply.all_residues h L (modulus L) r (by omega)
    refine ⟨n,hd,Nat.modEq_zero_iff_dvd.mp ?_⟩
    have hc := (hm.mul_left 2).add_right 1
    rw [←hr] at hc
    exact hc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro L
    let K := max 6 L
    obtain ⟨n,hn,hm⟩ := h K (le_max_left ..)
    have hl : L≤n := (le_max_right ..).trans hn.1
    refine ⟨n-L,?_⟩
    intro i hi
    have ht := all_sites (le_max_left ..) hn hm (L-1-i)
      (lt_of_lt_of_le (by omega : L-1-i<L) (le_max_right 6 L))
    simpa only [show n-(L-1-i)=n-L+i+1 by omega] using ht

theorem modulus_nineteen : modulus 19 = 347471049150225 := by decide +kernel
theorem modulus_eighteen : modulus 18 = 347471049150225 := by decide +kernel
theorem modulus_seven : modulus 7 = 3465 := by decide +kernel

end Erdos396.Midpoint
#print axioms Erdos396.Midpoint.first_possible_loss
#print axioms Erdos396.Midpoint.all_sites
#print axioms Erdos396.Midpoint.erdos727_iff_midpoint
#print axioms Erdos396.Midpoint.modulus_nineteen
