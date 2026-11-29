import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-! Extend adammcarter's odd-exponent sieve, using the ordinary divisors in
the Cunningham Project Table 5+ (https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt).
Each proposed integer divisor and each required primality claim is checked below.
The proof uses adammcarter's squarefree balance and uniqueness of each supplier. -/
namespace OddFive600
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

abbrev Balance (a e : ℕ) (P : Finset ℕ) :=
  (2^a+1)*(1+5^e)*∏p∈P,(p+1) = 2^(a+1)*5^e*∏p∈P,p

private theorem all_simple {a e : ℕ} {P : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : Balance a e P) (ho : Odd e) {r : ℕ} (hr : r∈P) : r%3 ≠ 2 := by
  obtain ⟨_,_,_,_,_,_,_,occupied⟩ := facts hP (hK5 e) E
  have div := ho.nat_add_dvd_pow_add_pow 5 1
  have six : 6 ∣ 1+5^e := by simpa only [one_pow,add_comm 1] using div
  intro hmod
  exact occupied 3 Nat.prime_three (by decide) (by decide) ((by decide : 3∣6).trans six) r hr (by omega)

private theorem ruled {a e d : ℕ} {P : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : Balance a e P) (ho : Odd e) (hd : d ∣ e) {v : ℕ} (hv : v∣5^d+1)
    (hodd : v%2=1) (h3 : v%3=2) : False := by
  obtain ⟨p,hp,hpv,hp3⟩ := exists_prime_mod3 v h3
  have seed : p ∣ 1+5^e := by
    apply (hpv.trans hv).trans
    simpa only [Nat.add_comm (5^d)] using one_add_pow_dvd_of_odd_mul (z:=5) (mod_of_dvd_odd hd (Nat.odd_iff.mp ho))
  have hp2 : p≠2 := by rintro rfl; omega
  have hp5 : p≠5 := by
    rintro rfl
    have h5 : 5∣5^e := dvd_pow_self 5 (Odd.pos ho).ne'
    have h1 := (Nat.dvd_add_left h5).mp seed
    norm_num at h1
  obtain ⟨_,_,_,_,_,_,simple,_⟩ := facts hP (hK5 e) E
  exact all_simple hP E ho (simple p hp hp2 (by simpa using hp5) seed) hp3

private theorem chain {a e d : ℕ} {P : Finset ℕ} (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (E : Balance a e P) (ho : Odd e) (hd : d ∣ e) {r c : ℕ} (hr : r.Prime)
    (hr2 : r≠2) (hr5 : r≠5) (hrd : r∣5^d+1) (hc : c.Prime) (hc2 : c≠2)
    (hc5 : c≠5) (hcd : c∣r+1) (hmod : c%3=2) : False := by
  have seed : r ∣ 1+5^e := by
    apply hrd.trans
    simpa only [Nat.add_comm (5^d)] using one_add_pow_dvd_of_odd_mul (z:=5) (mod_of_dvd_odd hd (Nat.odd_iff.mp ho))
  obtain ⟨child,_,_,_,_,_,simple,_⟩ := facts hP (hK5 e) E
  have hrP := simple r hr hr2 (by simpa using hr5) seed
  exact all_simple hP E ho (child c hc hc2 (by simpa using hc5) r hrP hcd) hmod

-- Primality certificates.
private theorem pr_10473667 : Nat.Prime 10473667 := by
  refine lucas_primality 10473667 (3 : ZMod 10473667) ?_ (fun q hq hd => ?_)
  · rw [show 10473667-1=10473666 from by norm_num]
    reduce_mod_char
  · have he : 10473667-1 = [2^1,3^1,7^1,17^1,14669^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/2=5236833 from by norm_num]
      have hpow : (3 : ZMod 10473667)^5236833 = ((10473666 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/3=3491222 from by norm_num]
      have hpow : (3 : ZMod 10473667)^3491222 = ((2866684 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/7=1496238 from by norm_num]
      have hpow : (3 : ZMod 10473667)^1496238 = ((125389 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/17=616098 from by norm_num]
      have hpow : (3 : ZMod 10473667)^616098 = ((668238 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (10473667-1)/14669=714 from by norm_num]
      have hpow : (3 : ZMod 10473667)^714 = ((2069650 : ℕ) : ZMod 10473667) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_1445366047 : Nat.Prime 1445366047 := by
  refine lucas_primality 1445366047 (3 : ZMod 1445366047) ?_ (fun q hq hd => ?_)
  · rw [show 1445366047-1=1445366046 from by norm_num]
    reduce_mod_char
  · have he : 1445366047-1 = [2^1,3^1,23^1,10473667^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (1445366047-1)/2=722683023 from by norm_num]
      have hpow : (3 : ZMod 1445366047)^722683023 = ((1445366046 : ℕ) : ZMod 1445366047) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (1445366047-1)/3=481788682 from by norm_num]
      have hpow : (3 : ZMod 1445366047)^481788682 = ((1072360315 : ℕ) : ZMod 1445366047) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (1445366047-1)/23=62842002 from by norm_num]
      have hpow : (3 : ZMod 1445366047)^62842002 = ((601368920 : ℕ) : ZMod 1445366047) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_10473667).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (1445366047-1)/10473667=138 from by norm_num]
      have hpow : (3 : ZMod 1445366047)^138 = ((119602438 : ℕ) : ZMod 1445366047) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_567508524694081 : Nat.Prime 567508524694081 := by
  refine lucas_primality 567508524694081 (7 : ZMod 567508524694081) ?_ (fun q hq hd => ?_)
  · rw [show 567508524694081-1=567508524694080 from by norm_num]
    reduce_mod_char
  · have he : 567508524694081-1 = [2^6,3^1,5^1,409^1,1445366047^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/2=283754262347040 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^283754262347040 = ((567508524694080 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/3=189169508231360 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^189169508231360 = ((234473313740314 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/5=113501704938816 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^113501704938816 = ((17261262629866 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/409=1387551405120 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^1387551405120 = ((359018699241551 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_1445366047).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (567508524694081-1)/1445366047=392640 from by norm_num]
      have hpow : (7 : ZMod 567508524694081)^392640 = ((91064406648553 : ℕ) : ZMod 567508524694081) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_53777 : Nat.Prime 53777 := by
  refine lucas_primality 53777 (3 : ZMod 53777) ?_ (fun q hq hd => ?_)
  · rw [show 53777-1=53776 from by norm_num]
    reduce_mod_char
  · have he : 53777-1 = [2^4,3361^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (53777-1)/2=26888 from by norm_num]
      have hpow : (3 : ZMod 53777)^26888 = ((53776 : ℕ) : ZMod 53777) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (53777-1)/3361=16 from by norm_num]
      have hpow : (3 : ZMod 53777)^16 = ((25121 : ℕ) : ZMod 53777) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_321801569 : Nat.Prime 321801569 := by
  refine lucas_primality 321801569 (3 : ZMod 321801569) ?_ (fun q hq hd => ?_)
  · rw [show 321801569-1=321801568 from by norm_num]
    reduce_mod_char
  · have he : 321801569-1 = [2^5,11^1,17^1,53777^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (321801569-1)/2=160900784 from by norm_num]
      have hpow : (3 : ZMod 321801569)^160900784 = ((321801568 : ℕ) : ZMod 321801569) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (321801569-1)/11=29254688 from by norm_num]
      have hpow : (3 : ZMod 321801569)^29254688 = ((178146712 : ℕ) : ZMod 321801569) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (321801569-1)/17=18929504 from by norm_num]
      have hpow : (3 : ZMod 321801569)^18929504 = ((54765126 : ℕ) : ZMod 321801569) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_53777).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (321801569-1)/53777=5984 from by norm_num]
      have hpow : (3 : ZMod 321801569)^5984 = ((166720844 : ℕ) : ZMod 321801569) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_58199 : Nat.Prime 58199 := by
  refine lucas_primality 58199 (7 : ZMod 58199) ?_ (fun q hq hd => ?_)
  · rw [show 58199-1=58198 from by norm_num]
    reduce_mod_char
  · have he : 58199-1 = [2^1,7^1,4157^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (58199-1)/2=29099 from by norm_num]
      have hpow : (7 : ZMod 58199)^29099 = ((58198 : ℕ) : ZMod 58199) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (58199-1)/7=8314 from by norm_num]
      have hpow : (7 : ZMod 58199)^8314 = ((29890 : ℕ) : ZMod 58199) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (58199-1)/4157=14 from by norm_num]
      have hpow : (7 : ZMod 58199)^14 = ((36966 : ℕ) : ZMod 58199) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_50411 : Nat.Prime 50411 := by
  refine lucas_primality 50411 (2 : ZMod 50411) ?_ (fun q hq hd => ?_)
  · rw [show 50411-1=50410 from by norm_num]
    reduce_mod_char
  · have he : 50411-1 = [2^1,5^1,71^2].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (50411-1)/2=25205 from by norm_num]
      have hpow : (2 : ZMod 50411)^25205 = ((50410 : ℕ) : ZMod 50411) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (50411-1)/5=10082 from by norm_num]
      have hpow : (2 : ZMod 50411)^10082 = ((22379 : ℕ) : ZMod 50411) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (50411-1)/71=710 from by norm_num]
      have hpow : (2 : ZMod 50411)^710 = ((37602 : ℕ) : ZMod 50411) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_11735479157 : Nat.Prime 11735479157 := by
  refine lucas_primality 11735479157 (2 : ZMod 11735479157) ?_ (fun q hq hd => ?_)
  · rw [show 11735479157-1=11735479156 from by norm_num]
    reduce_mod_char
  · have he : 11735479157-1 = [2^2,58199^1,50411^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (11735479157-1)/2=5867739578 from by norm_num]
      have hpow : (2 : ZMod 11735479157)^5867739578 = ((11735479156 : ℕ) : ZMod 11735479157) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_58199).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (11735479157-1)/58199=201644 from by norm_num]
      have hpow : (2 : ZMod 11735479157)^201644 = ((11209668086 : ℕ) : ZMod 11735479157) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_50411).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (11735479157-1)/50411=232796 from by norm_num]
      have hpow : (2 : ZMod 11735479157)^232796 = ((8636593788 : ℕ) : ZMod 11735479157) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_2112386248261 : Nat.Prime 2112386248261 := by
  refine lucas_primality 2112386248261 (2 : ZMod 2112386248261) ?_ (fun q hq hd => ?_)
  · rw [show 2112386248261-1=2112386248260 from by norm_num]
    reduce_mod_char
  · have he : 2112386248261-1 = [2^2,3^2,5^1,11735479157^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (2112386248261-1)/2=1056193124130 from by norm_num]
      have hpow : (2 : ZMod 2112386248261)^1056193124130 = ((2112386248260 : ℕ) : ZMod 2112386248261) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (2112386248261-1)/3=704128749420 from by norm_num]
      have hpow : (2 : ZMod 2112386248261)^704128749420 = ((549013253071 : ℕ) : ZMod 2112386248261) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (2112386248261-1)/5=422477249652 from by norm_num]
      have hpow : (2 : ZMod 2112386248261)^422477249652 = ((901040765824 : ℕ) : ZMod 2112386248261) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_11735479157).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (2112386248261-1)/11735479157=180 from by norm_num]
      have hpow : (2 : ZMod 2112386248261)^180 = ((629754708181 : ℕ) : ZMod 2112386248261) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem pr_19858777672439210774563927 : Nat.Prime 19858777672439210774563927 := by
  refine lucas_primality 19858777672439210774563927 (3 : ZMod 19858777672439210774563927) ?_ (fun q hq hd => ?_)
  · rw [show 19858777672439210774563927-1=19858777672439210774563926 from by norm_num]
    reduce_mod_char
  · have he : 19858777672439210774563927-1 = [2^1,3^3,541^1,321801569^1,2112386248261^1].prod := by norm_num
    rw [he] at hd
    obtain ⟨x,hx,hxq⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/2=9929388836219605387281963 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^9929388836219605387281963 = ((19858777672439210774563926 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/3=6619592557479736924854642 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^6619592557479736924854642 = ((18045234493393039888191421 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/541=36707537287318319361486 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^36707537287318319361486 = ((18592653356675717531179942 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_321801569).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/321801569=61711251856696854 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^61711251856696854 = ((8429724943078583571808626 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)
    · have hq' := (Nat.prime_dvd_prime_iff_eq hq pr_2112386248261).mp (hq.dvd_of_dvd_pow hxq)
      subst hq'
      rw [show (19858777672439210774563927-1)/2112386248261=9401111036766 from by norm_num]
      have hpow : (3 : ZMod 19858777672439210774563927)^9401111036766 = ((11973904843418019158431384 : ℕ) : ZMod 19858777672439210774563927) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact zmod_ne_one (by norm_num)

private theorem candidates : ∀ i : Fin 601, 283 < i.val → i.val.Prime → i.val%6=1 →
    i.val ∈ ([307,313,331,337,349,367,373,379,397,409,421,433,439,457,463,487,499,523,541,547,571,577] : List ℕ) := by decide +kernel

/-- The first surviving prime factor above the published cutoff is at least 601. -/
theorem bound {a e q : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : Balance a e P) (ho : Odd e) (hd : q∣e) (hq : q.Prime)
    (h283 : 283<q) (hmod : q%6=1) : 601≤q := by
  by_contra! small
  have listed := candidates ⟨q,by omega⟩ h283 hq hmod
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ruled hP E ho hd (v:=1229) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=90107330782710173585723984396630473536745919968792358417711960610369521) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=48989) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=99347042703101) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=8942070323) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=73219364069) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=11154375543111756821332089996502714524028241938815715700967871500680683519826453861993140068830879201) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=37850067509) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=37372787) (by decide +kernel) (by decide) (by decide)
  · exact chain hP E ho hd pr_567508524694081 (by decide) (by decide) (by decide +kernel) (c:=41) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=205114040909) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=137082542813711740361) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=662755721911092119744737643749343823193619423487281) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=117220108378126490381762151218816684092066444528511689043053528260965023351980155831635995424109) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=64249516403) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=661750709145526762982572000157367120136361) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=1783427) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=2438031578522051897525216049164414381) (by decide +kernel) (by decide) (by decide)
  · exact chain hP E ho hd pr_19858777672439210774563927 (by decide) (by decide) (by decide +kernel) (c:=83) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=4544685586647174925709) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=673781) (by decide +kernel) (by decide) (by decide)
  · exact ruled hP E ho hd (v:=420694163) (by decide +kernel) (by decide) (by decide)

end OddFive600

namespace OddFiveResult
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- Replace the 283 cutoff in either child of the registered odd-exponent branch by 600. -/
theorem large_divisor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5))
    (cong : ∀d, d ∣ n.factorization 5 → d%6=1)
    (sieve : ∀d, 3≤d → d≤283 → ¬d ∣ n.factorization 5) {d : ℕ}
    (hd : d ∣ n.factorization 5) (hne : 1<d) : 601 ≤ d := by
  obtain ⟨hp,_,E⟩ := setup hn hs
  let q:=d.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ d := Nat.minFac_dvd d
  have hqe := hqd.trans hd
  have hqmod := cong _ hqe
  have hq2 := hq.two_le
  have h283 : 283<q := by
    by_contra! small
    exact sieve q (by omega) small hqe
  exact (OddFive600.bound hp E ho hqe hq h283 hqmod).trans (Nat.le_of_dvd (by omega) hqd)
end OddFiveResult

namespace OddFiveGlobal
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1 hiding H1 H2 main

theorem odd_sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    (∀d, d∣n.factorization 5 → d%6=1) ∧
    (∀d, 3≤d → d≤283 → ¬d∣n.factorization 5) := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  have he := Nat.odd_iff.mp ho
  exact ⟨fun d hd => odd_divisor_mod_six hP E (odd_of_dvd_odd hd he)
      (one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd he)),
    fun d lo hi hd => esieve hP E d lo hi (fun h4 => by subst h4; omega) (mod_of_dvd_odd hd he)⟩

theorem odd_large_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (ho : Odd (n.factorization 5)) :
    601≤n.factorization 5 := by
  have he2 : 2≤n.factorization 5 :=
    ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 5).2 rfl).2.2
  obtain ⟨cong,sieve⟩ := odd_sieve hn hs ho
  exact OddFiveResult.large_divisor hn hs ho cong sieve (dvd_refl _) (by omega)
end OddFiveGlobal
#print axioms OddFiveGlobal.odd_large_five
