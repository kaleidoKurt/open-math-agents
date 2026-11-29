import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1

/-! Odd multiples of 422 and 446 are impossible five-exponents for a unitary
perfect number whose only repeated odd prime is five.

The factors come from the Cunningham Project, 5+ table, rows 422 and 446.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
The balance and forced-prime propagation come from @adammcarter's registered
reductions H2.R1 and H3.R1. The binary modular exponentiation
proof is adapted from the team's EvenFastBlock. All numerical claims are checked below.
-/
namespace FiveIndexPair
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]


private theorem mod_power {p b t fuel : ℕ} (ht : t<2^fuel) :
    (b : ZMod p)^t = (modPow p b fuel t : ℕ) := by
  rw [←Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (modPow_modEq p b fuel t ht).symm

private theorem certified {p b fuel : ℕ} (fs : List ℕ) (ht : p-1<2^fuel)
    (hp : 1<p) (fac : fs.prod=p-1) (pr : ∀q∈fs, Nat.Prime q)
    (full : modPow p b fuel (p-1)=1)
    (parts : fs.all (fun q => modPow p b fuel ((p-1)/q) != 1) = true) : Nat.Prime p := by
  apply lucas_primality p (b:ZMod p)
  · rw [mod_power ht,full,Nat.cast_one]
  · intro q prime divides
    rw [←fac] at divides
    obtain ⟨t,tm,dt⟩ := (Prime.dvd_prod_iff prime.prime).mp divides
    have qt := (Nat.prime_dvd_prime_iff_eq prime (pr t tm)).mp dt
    subst t
    have check :=  List.all_eq_true.mp parts q tm
    have short := (Nat.div_le_self (p-1) q).trans_lt ht
    rw [mod_power short,←Nat.cast_one (R:=ZMod p)]
    intro bad
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mp bad
    change _%p=1%p at eq
    rw [Nat.mod_eq_of_lt (modPow_lt _ _ _ _ (by omega)),Nat.mod_eq_of_lt hp] at eq
    simp [eq] at check

private theorem prime33785736526908173 : Nat.Prime 33785736526908173 := by
  apply certified (b:=2) (fuel:=55) [2, 2, 17, 28927, 65629, 261713] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · decide +kernel
  · decide +kernel

private theorem prime49701926718842398034917 : Nat.Prime 49701926718842398034917 := by
  apply certified (b:=2) (fuel:=76) [2, 2, 3, 7, 83, 211, 33785736526908173] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime33785736526908173 | norm_num
  · decide +kernel
  · decide +kernel

private theorem prime27788792431 : Nat.Prime 27788792431 := by
  apply certified (b:=3) (fuel:=35) [2, 3, 5, 7, 139, 951997] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · decide +kernel
  · decide +kernel

private theorem prime267185900167 : Nat.Prime 267185900167 := by
  apply certified (b:=3) (fuel:=38) [2, 3, 138869, 320669] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    all_goals first | norm_num
  · decide +kernel
  · decide +kernel

private theorem prime166730714170299504155099513 : Nat.Prime 166730714170299504155099513 := by
  apply certified (b:=3) (fuel:=88) [2, 2, 2, 7, 401, 27788792431, 267185900167] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime27788792431 | exact prime267185900167 | norm_num
  · decide +kernel
  · decide +kernel

private theorem prime16682721313249361967072668559607434769 : Nat.Prime 16682721313249361967072668559607434769 := by
  apply certified (b:=17) (fuel:=124) [2, 2, 2, 2, 3, 3, 7, 31, 83, 173, 223, 166730714170299504155099513] (by decide) (by decide) (by decide)
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact prime166730714170299504155099513 | norm_num
  · decide +kernel
  · decide +kernel


theorem excluded_balance {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1) * (1+5^e) * ∏ p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p) :
    e%844≠422 ∧ e%892≠446 := by
  obtain ⟨next,_,unique,_,_,_,seed,disjoint⟩ := facts hP (hK5 e) E
  constructor
  · intro h
    have d := one_add_pow_dvd_of_odd_mul (z:=5) (e0:=422) h
    have p := seed 49701926718842398034917 prime49701926718842398034917 (by decide) (by decide)
      ((by decide +kernel : 49701926718842398034917 ∣ 1+5^422).trans d)
    exact disjoint 13 (by decide) (by decide) (by decide)
      ((by decide +kernel : 13∣1+5^422).trans d) _ p (by decide)
  · intro h
    have d := one_add_pow_dvd_of_odd_mul (z:=5) (e0:=446) h
    have p := seed 16682721313249361967072668559607434769 prime16682721313249361967072668559607434769 (by decide) (by decide)
      ((by decide +kernel : 16682721313249361967072668559607434769 ∣ 1+5^446).trans d)
    have u := next 884003 (by norm_num) (by decide) (by decide) _ p (by decide)
    have v := next 11 (by decide) (by decide) (by decide) _ u (by decide)
    exact (by decide : 884003≠11) (unique 3 (by decide) (by decide) (by decide) 884003 u 11 v (by decide) (by decide))

theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    n.factorization 5%844≠422 ∧ n.factorization 5%892≠446 := by
  obtain ⟨hp,_,eq⟩ := setup hn hs
  exact excluded_balance hp eq

end FiveIndexPair

/- Every odd prime factor of half the five-exponent is at least 337 in the
two-modulo-four family. The proved sieve through 283 is by adammcarter.
The 207 additional classes and their registration are by b-ionut-r.
The seed residue result is by PianothShaveck. Seven further factor witnesses
come from the Cunningham Project 5+ table. The remaining two forced paths
are proved above. All numerical claims are checked by the kernel.
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt -/
namespace EvenTwoSieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def old : List ℕ := [298,302,314,326,346,362,382,386,394,398,454,482,502,526,538,542,554,562,586,614,622,626,634,662]
private def witnesses : List (ℕ × ℕ) := [(334,8100833605910528579098552256792313716093),(358,12227975198457533),(458,58478290641569),(466,402540984648503528488454011551383318201),(478,267916133),(514,957628423318361),(566,13231340117)]
private def extra : List ℕ := [334,358,458,466,478,514,566]

private theorem new_classes {e : ℕ}
    (residue : ∀p : ℕ, p.Prime → p≠2 → p∣1+5^e → p%3=1) :
    ∀d∈extra, e%(2*d)≠d := by
  have data : ∀ row∈witnesses, row.2 ∣ 1+5^row.1 ∧ row.2%2=1 ∧ row.2%3=2 := by decide +kernel
  have cover : ∀d∈extra, ∃row∈witnesses, row.1=d := by decide
  intro d member hm
  obtain ⟨row,hr,rd⟩ := cover d member
  obtain ⟨hd,ho,ht⟩ := data row hr
  obtain ⟨p,hp,pd,p3⟩ := exists_prime_mod3 row.2 ht
  have ne : p≠2 := by rintro rfl; omega
  rw [rd] at hd
  have lift : 1+5^d∣1+5^e := one_add_pow_dvd_of_odd_mul hm
  have := residue p hp ne (pd.trans (hd.trans lift))
  omega

theorem prime_divisors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : n.factorization 5 % 4 = 2) {p : ℕ} (hp : p.Prime) (hd : p∣n.factorization 5/2) :
    337≤p := by
  let e := n.factorization 5
  change e%4=2 at he
  change p∣e/2 at hd
  obtain ⟨hP,_,eqn⟩ := setup hn hs
  have even_e : Even e := ⟨e/2, by omega⟩
  have res := fun q hq h2 hqf => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue hP eqn even_e (p:=q) hq h2 hqf
  have half : e% (2*(2*p))=2*p := by
    calc
      e%(2*(2*p)) = (2*(e/2))%(2*(2*p)) := by congr 1; omega
      _ = 2*((e/2)%(2*p)) := Nat.mul_mod_mul_left _ _ _
      _ = 2*p := by rw [mod_of_dvd_odd hd (by omega)]
  by_contra! small
  have cases : ∀q∈List.range 337, q.Prime →
      q=2 ∨ (3≤2*q ∧ 2*q≤283 ∧ 2*q≠4) ∨ 2*q∈old ∨ 2*q∈extra ∨ q=211 ∨ q=223 := by decide +kernel
  rcases cases p (List.mem_range.mpr small) hp with two|low|reg|extraCase|a|b
  · subst p; omega
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1.esieve hP eqn _ low.1 low.2.1 low.2.2 half
  · have down : ∀d∈old, d∈(([298, 302, 314, 326, 346, 362, 382, 386, 394, 398, 454, 482, 502, 526, 538, 542, 554, 562, 586, 614, 622, 626, 634, 662, 694] : List ℕ) ++
    ([734, 746, 758, 766, 778, 794, 802, 818, 838, 866, 878, 886, 898, 914, 922, 926, 934, 958, 974, 982, 998, 1006, 1094, 1138, 1154] : List ℕ) ++
    ([1198, 1238, 1262, 1286, 1306, 1318, 1322, 1346, 1354, 1382, 1418, 1438, 1478, 1486, 1514, 1522, 1574, 1618, 1658, 1706, 1714, 1718, 1726, 1754, 1774] : List ℕ) ++
    ([1822, 1838, 1966, 1994, 2018, 2026, 2038, 2042, 2062, 2066, 2078, 2122, 2126, 2174, 2182, 2186, 2194, 2206, 2246, 2258, 2302, 2306, 2326, 2362, 2434] : List ℕ) ++
    ([2458, 2474, 2554, 2566, 2578, 2606, 2614, 2638, 2642, 2746, 2762, 2846, 2858, 2866, 2894, 2902, 2906, 2918, 2942, 2962, 2974, 2978, 2998, 3022, 3062] : List ℕ) ++
    ([3086, 3098, 3106, 3118, 3142, 3158, 3194, 3202, 3214, 3254, 3274, 3326, 3338, 3386, 3394, 3482, 3494, 3506, 3518, 3566, 3574, 3734, 3742, 3746, 3754] : List ℕ) ++
    ([3758, 3778, 3814, 3866, 3898, 3974, 3998, 4006, 4022, 4034, 4054, 4058, 4162, 4166, 4174, 4178, 4198, 4222, 4274, 4282, 4286, 4322, 4406, 4426, 4474] : List ℕ) ++
    ([4478, 4502, 4534, 4546, 4562, 4586, 4594, 4618, 4678, 4682, 4702, 4714, 4754, 4762, 4766, 4778, 4822, 4874, 4882, 4894, 4934, 5042, 5062, 5086, 5114] : List ℕ) ++
    ([5182, 5234, 5266, 5314, 5366, 5374, 5378] : List ℕ)) := by decide +kernel
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.w9_sieve hP eqn _ (down _ reg) half
  · exact new_classes res _ extraCase half
  · subst p; exact (FiveIndexPair.excluded_balance hP eqn).1 half
  · subst p; exact (FiveIndexPair.excluded_balance hP eqn).2 half

theorem lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : n.factorization 5%4=2) (hnon : 2<n.factorization 5) :
    674≤n.factorization 5 := by
  let t:=n.factorization 5/2
  have ht : 1<t := by dsimp [t]; omega
  have p := Nat.minFac_prime (by omega : t≠1)
  have bound := prime_divisors hn hs he p (Nat.minFac_dvd t)
  have le := Nat.le_of_dvd (by omega : 0<t) (Nat.minFac_dvd t)
  have big : 337≤t := bound.trans le
  dsimp [t] at big
  omega
end EvenTwoSieve


namespace ComponentOrder
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mod_four_of_dvd_one_add_pow_even)

theorem index_prime {b u p : ℕ} (hu : Odd u) (hp : p.Prime)
    (hp2 : p≠2) (hd : p∣b^u+1) (hf : ¬p∣b+1) :
    ∃q:ℕ,q.Prime ∧ q≠2 ∧ q∣u ∧ q∣p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have pos : 0<u := by obtain ⟨j,h⟩ := hu; omega
  have hm := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hm
  have power : (b : ZMod p)^u = -1 := eq_neg_of_add_eq_zero_left hm
  have nz : (b:ZMod p)≠0 := by
    intro z
    rw [z,zero_pow (by omega : u≠0)] at power
    simpa using power
  have h2 : (2:ZMod p)≠0 := by
    intro z
    have div := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp div)
  let m := orderOf ((b:ZMod p)^2)
  have powu : ((b:ZMod p)^2)^u=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,power]; norm_num
  have md : m∣u := orderOf_dvd_of_pow_eq_one powu
  have nontriv : m≠1 := by
    intro h
    have sq : (b:ZMod p)^2=1 := orderOf_eq_one_iff.mp h
    have fac : ((b:ZMod p)-1)*(b+1)=0 := by linear_combination sq
    rcases mul_eq_zero.mp fac with one|neg
    · have one' := sub_eq_zero.mp one
      rw [one',one_pow] at power
      apply h2
      linear_combination power
    · apply hf
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      push_cast
      exact neg
  have qprime := Nat.minFac_prime nontriv
  have qd := Nat.minFac_dvd m
  have qodd : m.minFac≠2 := by
    have t:=qd.trans md
    have odd := Nat.odd_iff.mp hu
    rintro h
    rw [h] at t
    omega
  exact ⟨m.minFac,qprime,qodd,qd.trans md,qd.trans (ZMod.orderOf_dvd_card_sub_one (pow_ne_zero 2 nz))⟩

end ComponentOrder

namespace EvenTwoSieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem seed_prime {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=5)
    (ev : n.factorization 5%4=2) (hp : p.Prime)
    (hd : p∣5^(n.factorization 5)+1) (h2 : p≠2) (h13 : p≠13) :
    ∃q : ℕ, q.Prime ∧ q∣n.factorization 5/2 ∧ 337≤q ∧ 12*q∣p-1 ∧ 4045≤p := by
  let e:=n.factorization 5
  let t:=e/2
  change e%4=2 at ev
  change p∣5^e+1 at hd
  have et : e=2*t := by dsimp [t]; omega
  have odd : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have power : (5:ℕ)^e=25^t := by rw [et,pow_mul]; rfl
  have seed : p∣25^t+1 := power ▸ hd
  have non : ¬p∣25+1 := by
    intro pp
    have di : p∣2*13 := pp
    rcases hp.dvd_mul.mp di with hi|hi
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hi)
    · exact h13 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp hi)
  obtain ⟨q,hq,_,qt,qp⟩ := ComponentOrder.index_prime odd hp h2 seed non
  have lo := prime_divisors hn hs ev hq qt
  obtain ⟨hP,_,eqn⟩ := setup hn hs
  have ee : Even e := ⟨t, by omega⟩
  have plus : p∣1+5^e := by simpa [Nat.add_comm 1] using hd
  have three := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue hP eqn ee hp h2 plus
  have four := mod_four_of_dvd_one_add_pow_even hp h2 ee plus
  have twelve : 12∣p-1 := by omega
  have cp : Nat.Coprime (2^2*3) q :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left 2 |>.mul_left
      ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
  have total : 12*q∣p-1 := cp.mul_dvd_of_dvd_of_dvd twelve qp
  have pos := hp.two_le
  have bound := Nat.le_of_dvd (by omega : 0<p-1) total
  exact ⟨q,hq,qt,lo,total,by omega⟩
end EvenTwoSieve

#print axioms EvenTwoSieve.prime_divisors
#print axioms EvenTwoSieve.lower_bound
#print axioms EvenTwoSieve.seed_prime
