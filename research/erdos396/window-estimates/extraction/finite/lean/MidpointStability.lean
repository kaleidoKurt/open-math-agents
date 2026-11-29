import MidpointNecessity
import IntervalDeficiency

/-! Exact stabilization of the local descending demand in the counterexample
family: it depends only on the chosen displacement and fixed window width. -/
namespace Erdos396.MidpointNecessity
open Finset

theorem demand_stabilizes {p n a T w L : ℕ} (hp : p.Prime) (ho : p≠2)
    (hn : L≤n) (he : 2*n=p^T+(2*a+1)) (hw : max (2*a+1) (2*L)<p^w) (hwT : w≤T) :
    (n.descFactorial L).factorization p =
      ∑ i ∈ range L, (Nat.dist (2*a+1) (2*i)).factorization p := by
  rw [Nat.descFactorial_eq_prod_range,Nat.factorization_prod_apply (by
    intro i hi; have := mem_range.mp hi; omega)]
  apply sum_congr rfl
  intro i hi
  have hil := mem_range.mp hi
  let d := Nat.dist (2*a+1) (2*i)
  have hd : 0<d := by dsimp [d,Nat.dist]; omega
  have hlt : d<p^w := by dsimp [d,Nat.dist]; omega
  have hpow := Nat.pow_dvd_pow p hwT
  have h2 : (2:ℕ).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have hdbl : (2*(n-i)).factorization p=(n-i).factorization p := by
    rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) (by omega : n-i≠0),Finsupp.add_apply,h2,zero_add]
  change (n-i).factorization p = d.factorization p
  rw [←hdbl]
  by_cases hb : 2*i≤2*a+1
  · have hsum : 2*(n-i)=p^T+d := by dsimp [d,Nat.dist]; omega
    have hm : 2*(n-i) ≡ d [MOD p^w] := by
      rw [hsum]; simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr hpow).add_right d
    have hr : 2*(n-i)%p^w=d := Eq.trans hm (Nat.mod_eq_of_lt hlt)
    have hx := Erdos396.IntervalDeficiency.order_low_word hp (by rw [hr]; omega : 2*(n-i)%p^w ≠ 0)
    rwa [hr,eq_comm] at hx
  · have hsub : 2*(n-i)=p^T-d := by dsimp [d,Nat.dist]; omega
    rw [hsub]; exact Erdos727.Aligned.reflected_valuation hp (pow_pos hp.pos _) hpow hd hlt

end Erdos396.MidpointNecessity
#print axioms Erdos396.MidpointNecessity.demand_stabilizes
