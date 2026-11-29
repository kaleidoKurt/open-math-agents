import RelativeBounds
import AnchorCrossing

namespace Erdos396.Relative
open Finset Erdos396.AnchorCrossing

/-- A truly deficient site cannot have large p-adic order when the factorials
on its two sides force an anchor power greater than the available distance. -/
theorem bounded_demand_of_puncture {M x n p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hm : M ≤ n) (hx : n-M < x) (hxn : x ≤ n)
    (hw : n.descFactorial M ∣ n.centralBinom)
    (hdef : x.centralBinom.factorization p < x.factorization p)
    (hs : Nat.log p (2*M) ≤ (M-1-(n-x)).factorial.factorization p + (n-x).factorial.factorization p) :
    x.factorization p ≤ Nat.log p (2*M) := by
  by_contra! hv
  let k := Nat.log p (2*M)+1
  have hdiv : p^k ∣ x := (hp.pow_dvd_iff_le_factorization (by omega : x≠0)).mpr hv
  obtain ⟨y,hxy,hyn,hy,_,_,_⟩ := all_deficiencies_anchor hp ho hm hx hxn hw hdef
  have ht : p^k ∣ 2*y-1 := (Nat.pow_dvd_pow p (by
    dsimp [k]; omega : k ≤ 1+(M-1-(n-x)).factorial.factorization p+(n-x).factorial.factorization p)).trans hy
  have hdiff := Nat.dvd_sub ht (dvd_mul_of_dvd_right hdiv 2)
  rw [show 2*y-1-2*x=2*(y-x)-1 by omega] at hdiff
  have hlow := Nat.le_of_dvd (by omega : 0<2*(y-x)-1) hdiff
  have hhigh : 2*M < p^k := Nat.lt_pow_succ_log_self hp.one_lt _
  omega

private theorem floor_le_factorial_order {p K : ℕ} (hp : p.Prime) : K/p ≤ K.factorial.factorization p := by
  let b := Nat.log p K + 2
  have hlog : Nat.log p K < b := by dsimp [b]; omega
  rw [Nat.factorization_factorial hp hlog]
  have h1 : 1 ∈ Ico 1 b := mem_Ico.mpr ⟨le_rfl,by dsimp [b]; omega⟩
  simpa using (single_le_sum (fun j _ => Nat.zero_le (K/p^j)) h1)

private theorem small_table (r : Fin 19) {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hsmall : p ≤ 7) :
    Nat.log p 38 ≤ (18-r.val).factorial.factorization p+r.val.factorial.factorization p := by
  have hp' : p=3 ∨ p=5 ∨ p=7 := (by decide : ∀ q : Fin 8, q.val.Prime →
    q.val≠2 → q.val=3 ∨ q.val=5 ∨ q.val=7) ⟨p,by omega⟩ hp ho
  apply Nat.le_trans _ (Nat.add_le_add (floor_le_factorial_order (K:=18-r.val) hp)
    (floor_le_factorial_order (K:=r.val) hp))
  rcases hp' with rfl|rfl|rfl
  all_goals revert r; decide

def exponent19 (d p : ℕ) := if p ≤ 7 then Nat.log p 19+1+Nat.log p 38 else bandExponent 19 d p
def oddBand19 := (Nat.primesLE 35).erase 2
def period19 (d : ℕ) := ∏ p ∈ oddBand19, p^(exponent19 d p)

/-- At width nineteen only the valuations of d at 11, 13, 17, 19, 23, 29, 31
can increase the required progression length. -/
theorem width_nineteen_class (a d : ℕ) (hd : 0 < d) :
    ∃ u < period19 d, ∀ s : ℕ, let n := a+d*(u+period19 d*s)
      19 ≤ n → n.descFactorial 19 ∣ n.centralBinom → ∀ j < 19, n-j ∣ (n-j).centralBinom := by
  have hP : ∀ p ∈ oddBand19, p.Prime := fun p h => Nat.prime_of_mem_primesLE (mem_of_mem_erase h)
  obtain ⟨u,hu,hb⟩ := force_quotients oddBand19 d.factorization (exponent19 d) hP a d hd (by simp)
  refine ⟨u,hu,?_⟩
  intro s n hn hw j hj
  by_contra hno
  have hlow : n-19 < n-j := by omega
  have htop : n-j ≤ n := Nat.sub_le ..
  obtain ⟨p,_,hp,ho,hdef,_,_,_,_,_,hmax⟩ :=
    failed_site_anchor (by decide : 6 ≤ 19) hn hlow htop hw hno
  have hmem : p ∈ oddBand19 := mem_erase.mpr ⟨ho,Nat.mem_primesLE.mpr ⟨by omega,hp⟩⟩
  have hblock := hb s p hmem
  let e := d.factorization p
  let k := Nat.log p 19+1
  have hsize : 19 < p^k := Nat.lt_pow_succ_log_self hp.one_lt _
  change p^(exponent19 d p) ∣ n/p^e+1 at hblock
  change (n-j).centralBinom.factorization p < (n-j).factorization p at hdef
  by_cases hsmall : p ≤ 7
  · rw [exponent19,if_pos hsmall] at hblock
    have ⟨hc,_⟩ := protected_block hp hsize hblock j hj
    have hsum := small_table (⟨j,hj⟩:Fin 19) hp ho hsmall
    have hneed : Nat.log p (2*19) ≤ (19-1-(n-(n-j))).factorial.factorization p +
        (n-(n-j)).factorial.factorization p := by simpa only [Nat.sub_sub_self (show j ≤ n by omega)] using hsum
    have hv := bounded_demand_of_puncture hp ho hn hlow htop hw hdef hneed
    change (n-j).factorization p ≤ Nat.log p 38 at hv
    omega
  · let b := e+Nat.log p 19
    rw [exponent19,if_neg hsmall] at hblock
    have he : bandExponent 19 d p = k+b := by dsimp [bandExponent,k,b,e]; omega
    rw [he] at hblock
    have ⟨hc,hv⟩ := protected_block hp hsize hblock j hj
    dsimp only [k,b] at hc hv
    omega

/-- Exact width-19 cost for an arbitrary step. Only seven primes can enlarge it. -/
theorem period19_value (d : ℕ) : period19 d =
    318423324906302421625194375 * ∏ p ∈ ({11,13,17,19,23,29,31} : Finset ℕ), p^(d.factorization p) := by
  have hbase : period19 1 = 318423324906302421625194375 := by
    simp only [period19,exponent19,bandExponent,Nat.factorization_one,Finsupp.zero_apply,zero_add]
    decide
  have hset : oddBand19.filter (fun p => 7 < p) = ({11,13,17,19,23,29,31} : Finset ℕ) := by decide
  rw [←hbase,←hset,prod_filter]
  unfold period19
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases hp : p ≤ 7
  · simp [exponent19,hp,not_lt_of_ge hp]
  · have hlt : 7 < p := by omega
    simp only [exponent19,if_neg hp,bandExponent,Nat.factorization_one,Finsupp.zero_apply,
      zero_add,if_pos hlt,←pow_add]
    congr 1
    omega

end Erdos396.Relative
#print axioms Erdos396.Relative.bounded_demand_of_puncture
#print axioms Erdos396.Relative.width_nineteen_class
#print axioms Erdos396.Relative.period19_value
