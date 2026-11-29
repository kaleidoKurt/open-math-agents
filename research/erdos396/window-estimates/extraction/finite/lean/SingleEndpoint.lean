import ConsecutiveSupply
import RelativeWindow
import AnchorCrossing

/-! Same-width extraction from one endpoint. Every relevant odd prime independently
chooses between n and n+1. The proof uses the audited failed-site anchor, the
fixed-block Kummer count, and valuation reflection about a multiple. -/
namespace Erdos396.SingleEndpoint
open Finset Erdos396.AnchorCrossing Erdos396.Progression

/-- To reflect the valuation at offset s, one needs p^E>s. To cover the
required carries, the last level need only reach log_p(2s−1)+v_p(s). -/
def offsetExponent (p s : ℕ) :=
  max (Nat.log p s+1) (Nat.log p (2*s-1)+s.factorization p)

theorem offset_pass {p x s E : ℕ} (hp : p.Prime) (hs : 0<s)
    (he : offsetExponent p s≤E) (hd : p^E∣x+s) :
    x.factorization p ≤ x.centralBinom.factorization p := by
  have hsize : s<p^E := (Nat.lt_pow_succ_log_self hp.one_lt s).trans_le
    (Nat.pow_le_pow_right hp.pos ((le_max_left ..).trans he))
  have hval := Erdos727.Aligned.reflected_valuation hp (by omega : 0<x+s) hd hs hsize
  rw [Nat.add_sub_cancel] at hval
  rw [hval]
  apply Erdos396.Relative.valuation_of_carry_interval (t:=Nat.log p (2*s-1)) hp
  intro k hk hks
  let q := p^(Nat.log p (2*s-1)+k)
  have hlast : Nat.log p (2*s-1)+k≤E :=
    (Nat.add_le_add_left hks _).trans ((le_max_right ..).trans he)
  have hq : q∣x+s := (Nat.pow_dvd_pow p hlast).trans hd
  have hlarge : 2*s-1<q := (Nat.lt_pow_succ_log_self hp.one_lt (2*s-1)).trans_le
    (Nat.pow_le_pow_right hp.pos (by omega))
  have hc : x+s ≡ (q-s)+s [MOD q] := by
    rw [Nat.sub_add_cancel (by omega : s≤q)]
    exact (Nat.modEq_zero_iff_dvd.mpr hq).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).symm
  have hr : x%q=(q-s)%q := Nat.ModEq.add_right_cancel' s hc
  rw [Nat.mod_eq_of_lt (by omega : q-s<q)] at hr
  change q≤2*(x%q)
  omega

/-- For the small primes the uniform exponent has no extra top carry level. -/
def exponent (L p : ℕ) : ℕ := if p≤L then
  max (Nat.log p L+1) (Nat.log p (2*L-1)+Nat.log p L) else 1

def modulus (L : ℕ) := ∏ p ∈ (Nat.primesLE (2*L-3)).erase 2, p^exponent L p

theorem modulus_pos (L : ℕ) : 0 < modulus L :=
  prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).pos _

theorem split_power {p n k : ℕ} (hp : p.Prime) (hn : 0<n)
    (hd : p^k∣n*(n+1)) : p^k∣n ∨ p^k∣n+1 := by
  have h := (hp.pow_dvd_iff_le_factorization (Nat.mul_pos hn (Nat.succ_pos n)).ne').mp hd
  rw [Nat.factorization_mul hn.ne' (Nat.succ_ne_zero _),Finsupp.add_apply] at h
  by_cases ha : p∣n
  · have hb : ¬p∣n+1 := by
      intro hz
      have h1 : p∣1 := by simpa using Nat.dvd_sub hz ha
      exact hp.not_dvd_one h1
    rw [Nat.factorization_eq_zero_of_not_dvd hb,add_zero] at h
    exact Or.inl ((hp.pow_dvd_iff_le_factorization hn.ne').mpr h)
  · rw [Nat.factorization_eq_zero_of_not_dvd ha,zero_add] at h
    exact Or.inr ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr h)

theorem offset_le_exponent {p s L : ℕ} (hp : p.Prime) (hs : 0<s) (hL : s≤L) (hpL : p≤L) :
    offsetExponent p s ≤ exponent L p := by
  have hv := (hp.pow_dvd_iff_le_factorization hs.ne').mpr (le_refl (s.factorization p))
  have hl : s.factorization p ≤ Nat.log p L := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hs hv).trans hL)
  unfold exponent offsetExponent
  rw [if_pos hpL]
  exact max_le_max (Nat.succ_le_succ (Nat.log_mono_right hL))
    (Nat.add_le_add (Nat.log_mono_right (by omega)) hl)

/-- One width-L descending endpoint suffices to recover every one of its L sites. -/
theorem all_sites {L n : ℕ} (hL : 6≤L) (hn : Descending L n) (hmod : modulus L∣n*(n+1)) :
    ∀ j<L, n-j∣(n-j).centralBinom := by
  obtain ⟨hn,hw⟩ := hn
  intro j hj
  let x := n-j
  by_contra hf
  obtain ⟨p,_,hp,ho,hdef,hpx,_,_,_,_,hpm⟩ :=
    failed_site_anchor hL hn (by dsimp [x]; omega : n-L<x) (Nat.sub_le ..) hw hf
  have he : n-x=j := Nat.sub_sub_self (by omega)
  rw [he] at hpm
  have hmem : p∈(Nat.primesLE (2*L-3)).erase 2 := mem_erase.mpr
    ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
  have hprod : p^exponent L p∣modulus L :=
    dvd_prod_of_mem (fun q => q^exponent L q) hmem
  obtain h0 | h1 := split_power hp (by omega) (hprod.trans hmod)
  · have hj0 : 0<j := by have := hp.pos; omega
    have hsum : x+j=n := Nat.sub_add_cancel (by omega)
    by_cases hpL : p≤L
    · have hpass := offset_pass hp hj0 (offset_le_exponent hp hj0 hj.le hpL) (hsum.symm ▸ h0)
      exact (Nat.not_le_of_gt hdef) hpass
    · have hpn : p∣n := by simpa [exponent,hpL] using h0
      have hpjd : p∣j := by simpa [he] using Nat.dvd_sub hpn hpx
      have := Nat.le_of_dvd hj0 hpjd; omega
  · have hsum : x+(j+1)=n+1 := by dsimp [x]; omega
    by_cases hpL : p≤L
    · have hpass := offset_pass hp (Nat.succ_pos j)
        (offset_le_exponent hp (Nat.succ_pos j) hj hpL) (hsum.symm ▸ h1)
      exact (Nat.not_le_of_gt hdef) hpass
    · have hpn : p∣n+1 := by simpa [exponent,hpL] using h1
      have hpjd : p∣j+1 := by
        have hh := Nat.dvd_sub hpn hpx
        rwa [show n+1-x=j+1 by dsimp [x]; omega] at hh
      have := Nat.le_of_dvd (Nat.succ_pos j) hpjd; omega

/-- One congruence and one true witness at each same width is equivalent to
the original catalogue proposition. No distribution hypothesis enters. -/
theorem erdos727_iff_same_width_endpoint :
    (type_of% @Erdos727.erdos_727) ↔ ∀ L : ℕ, 6≤L → ∃ n : ℕ,
      Descending L n ∧ modulus L ∣ n*(n+1) := by
  constructor
  · intro h L _
    obtain ⟨n,hn,hr⟩ := Erdos396.CongruenceSupply.all_residues h L (modulus L) 0 (modulus_pos L)
    exact ⟨n,hn,dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.mp hr) _⟩
  · intro h
    apply Erdos727.Aligned.erdos727_iff_governor_runs.mpr
    intro L
    let K := max 6 L
    obtain ⟨n,hn,hm⟩ := h K (le_max_left ..)
    have ht := all_sites (le_max_left ..) hn hm
    have hL : L≤n := (le_max_right ..).trans hn.1
    refine ⟨n-L,?_⟩
    intro i hi
    have htop := ht (L-1-i) (lt_of_lt_of_le (by omega : L-1-i<L) (le_max_right 6 L))
    simpa only [show n-(L-1-i)=n-L+i+1 by omega] using htop

end Erdos396.SingleEndpoint
#print axioms Erdos396.SingleEndpoint.offset_pass
#print axioms Erdos396.SingleEndpoint.all_sites
#print axioms Erdos396.SingleEndpoint.erdos727_iff_same_width_endpoint
