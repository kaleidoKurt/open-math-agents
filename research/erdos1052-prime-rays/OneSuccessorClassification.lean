import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! # A one-successor test for unitary perfect numbers

Write `a` for the exponent of 2 in `n`. Among the prime divisors `p` of
`2^a+1`, select one with largest full prime power in `2^a+1`. Add one to
the full power of that same `p` in `n`. The test asks whether every odd
prime power in this last integer is at most `B`.

* `OneSuccessor.original_iff` identifies the original Erdős conjecture
  with the existence of one such `B` across all unitary perfect numbers.
* `SuccessorClassification.classified` gives the entire set at `B=11`:
  6, 60, 90, 87360, and Wall's number 146361946186458562560000.
* `CensusFamilies.at_eighteen` with `CensusNumbers.last` also classifies
  the case where the exponent of 2 is 18 and 109 divides exactly once,
  without the test assumption.

The first registered reduction by Adam M. Carter supplies the divisor
product and finiteness at a fixed prime count, due to Subbarao and Warren
(1966), https://doi.org/10.4153/CMB-1966-018-4. The finite search below
uses increasing odd prime-power factors and an upper estimate for their
smallest member. All numerical certificates are decided by the Lean kernel.
-/

namespace OneSuccessor
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul card_primeFactors_le finite_card_primeFactors)

def seed (n : ℕ) := 2^(n.factorization 2)+1
def part (x p : ℕ) := p^(x.factorization p)
def Largest (x p : ℕ) : Prop :=
  p∈x.primeFactors ∧ ∀r∈x.primeFactors,part x r≤part x p
def Test (n B : ℕ) : Prop :=
  ∃p, Largest (seed n) p ∧
    ∀q∈(part n p+1).primeFactors, q≠2 → part (part n p+1) q≤B

def oddLCM (B : ℕ) := ((Finset.Icc 1 B).filter Odd).lcm id
def common (M : ℕ) := (Finset.Icc 1 M).lcm id

theorem largest_exists {x : ℕ} (big : 1<x) : ∃p,Largest x p := by
  obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd (by omega : x≠1)
  have mem := Nat.mem_primeFactors.mpr ⟨pp,pd,(by omega : x≠0)⟩
  exact Finset.exists_max_image x.primeFactors (part x) ⟨p,mem⟩

/-- A prime which divides a power of two plus one cannot be seven modulo eight. -/
theorem residue {p a : ℕ} (prime : p.Prime) (divides : p∣2^a+1) : p%8≠7 := by
  intro seven
  let : Fact p.Prime:=⟨prime⟩
  have two := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inr seven)
  have vanishes := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr divides
  push_cast at vanishes
  have neg : (2:ZMod p)^a= -1 := by linear_combination vanishes
  have square : IsSquare (-1:ZMod p) := neg ▸ two.pow a
  exact (ZMod.exists_sq_eq_neg_one_iff.mp square) (by omega)

theorem small_two_part {p a : ℕ} (prime : p.Prime) (ap : 0<a)
    (divides : p∣2^a+1) (v : ℕ) : ¬8∣p^v+1 := by
  have not2 : p≠2 := by
    rintro rfl
    have even:=dvd_pow_self 2 ap.ne'
    exact (by decide : ¬(2:ℕ)∣1) ((Nat.dvd_add_right even).mp divides)
  have odd:=Nat.odd_iff.mp (prime.odd_of_ne_two not2)
  have not7:=residue prime divides
  have classes : p%8=1 ∨ p%8=3 ∨ p%8=5 := by omega
  have sq : (p*p)%8=1 := by rw [Nat.mul_mod]; rcases classes with h|h|h <;> rw [h]
  have powers (k : ℕ) : p^k%8=1 ∨ p^k%8=p%8 := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h
      · exact Or.inr (by simp [h])
      · exact Or.inl (by rw [h,←Nat.mul_mod,sq])
  have h:=powers v
  omega

/-- A bound on the odd prime powers in the successor controls the entire successor. -/
theorem successor_dvd {p a v B : ℕ} (pp : p.Prime) (ap : 0<a) (root : p∣2^a+1)
    (bounds : ∀q∈(p^v+1).primeFactors,q≠2 → part (p^v+1) q≤B) :
    p^v+1∣4*oddLCM B := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k qp qk
  by_cases zero : k=0
  · simp [zero]
  by_cases two : q=2
  · subst q
    have no:=small_two_part pp ap root v
    have cap : k≤2 := by
      by_contra! bad
      exact no ((pow_dvd_pow 2 (by omega : 3≤k)).trans qk)
    exact (pow_dvd_pow 2 cap).trans (dvd_mul_right 4 _)
  · have divides := (dvd_pow_self q zero).trans qk
    have mem := Nat.mem_primeFactors.mpr ⟨qp,divides,Nat.succ_ne_zero _⟩
    have le:= (qp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp qk
    have lim:=(Nat.pow_le_pow_right qp.pos le).trans (bounds q mem two)
    have member : q^k∈(Finset.Icc 1 B).filter Odd := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.pow_pos qp.pos,lim⟩,(qp.odd_of_ne_two two).pow⟩
    exact (Finset.dvd_lcm (f:=id) member).trans (dvd_mul_left _ _)

/-- If the largest primary component of x is at most M, x divides lcm(1,...,M). -/
theorem seed_cover {x p M : ℕ} (pos : 0<x) (largest : Largest x p) (bound : part x p≤M) :
    x∣common M := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k qp divides
  by_cases zero : k=0
  · simp [zero]
  have mem := Nat.mem_primeFactors.mpr ⟨qp,(dvd_pow_self q zero).trans divides,pos.ne'⟩
  have exp := (qp.pow_dvd_iff_le_factorization pos.ne').mp divides
  have le:=(Nat.pow_le_pow_right qp.pos exp).trans ((largest.2 q mem).trans bound)
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨Nat.pow_pos qp.pos,le⟩)

theorem seed_dvd_number {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ap : 0<n.factorization 2) :
    seed n∣n := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos ap.ne',hn.2.ne'⟩
  have divides := (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) two).trans
    (dvd_of_eq (prod_eq_two_mul hn))
  have odd : Odd (seed n) := Nat.odd_iff.mpr (by
    have z:=dvd_pow_self 2 ap.ne'
    dsimp [seed]; omega)
  exact (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left
    (by simpa only [seed,Nat.add_comm 1] using divides)

theorem oddLCM_pos (B : ℕ) : 0<oddLCM B := by
  exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ m => by
    have h:=(Finset.mem_Icc.mp (Finset.mem_filter.mp m).1).1
    simpa only [id_eq] using (Nat.ne_of_gt h))

theorem common_pos (M : ℕ) : 0<common M :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ m => Nat.ne_of_gt (Finset.mem_Icc.mp m).1)

theorem seed_limit {n B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ap : 0<n.factorization 2) (test : Test n B) : seed n∣common (4*oddLCM B-1) := by
  obtain ⟨p,largest,bounds⟩:=test
  obtain ⟨pp,root,_⟩:=Nat.mem_primeFactors.mp largest.1
  have cap:=Nat.le_of_dvd (Nat.mul_pos (by decide) (oddLCM_pos B)) (successor_dvd pp ap root bounds)
  have vals:=(Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) hn.2.ne').mpr (seed_dvd_number hn ap) p
  have parts : part (seed n) p≤part n p:=Nat.pow_le_pow_right pp.pos vals
  change part n p+1≤4*oddLCM B at cap
  exact seed_cover (Nat.succ_pos _) largest (by omega)

theorem finite_at (B : ℕ) : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ Test n B}.Finite := by
  let A:=common (4*oddLCM B-1)
  apply ((Set.finite_Iic (A+2)).biUnion (fun k _=>finite_card_primeFactors k)).subset
  intro n h
  have exponent : n.factorization 2≤A := by
    by_cases zero : n.factorization 2=0
    · simp [zero]
    have lim:=Nat.le_of_dvd (common_pos _) (seed_limit h.1 (Nat.pos_of_ne_zero zero) h.2)
    have grow : n.factorization 2<2^n.factorization 2:=Nat.lt_two_pow_self
    change 2^n.factorization 2+1≤A at lim
    omega
  have count:=card_primeFactors_le h.1
  rw [←Nat.factorization_def _ Nat.prime_two] at count
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,by change n.primeFactors.card≤A+2;omega,h.1,rfl⟩

/-- The literal original finiteness conjecture is equivalent to one bound
on the odd prime powers in a single successor, across all solutions. -/
theorem original_iff : (type_of% @_root_.Erdos1052.erdos_1052) ↔
    ∃ B : ℕ, ∀n,Erdos1052.IsUnitaryPerfect n → Test n B := by
  constructor
  · intro finite
    obtain ⟨M,cap⟩:=(finite.image (fun n : ℕ=>n+1)).bddAbove
    refine ⟨M,fun n hn => ?_⟩
    obtain ⟨p,largest⟩:=largest_exists (x:=seed n) (by
      have h : 0<2^n.factorization 2:=by positivity
      dsimp [seed]; omega)
    refine ⟨p,largest,?_⟩
    intro q mem _
    have h:=Nat.le_of_dvd (Nat.succ_pos _) (Nat.ordProj_dvd (part n p+1) q)
    have small:=Nat.le_of_dvd hn.2 (Nat.ordProj_dvd n p)
    exact h.trans ((Nat.succ_le_succ small).trans (cap ⟨n,hn,rfl⟩))
  · rintro ⟨B,cap⟩
    exact (finite_at B).subset fun n hn=>⟨hn,cap n hn⟩

end OneSuccessor

/-! Finite certificates for the largest binary prime-power component. -/
namespace SmallSuccessor
open OneSuccessor
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def checkInterval (f : ℕ→Bool) : ℕ→ℕ→Bool
  | 0,lo => f lo
  | depth+1,lo => checkInterval f depth lo && checkInterval f depth (lo+2^depth)

private theorem interval_sound {f : ℕ→Bool} {depth lo : ℕ} (h : checkInterval f depth lo=true)
    {x : ℕ} (low : lo≤x) (high : x<lo+2^depth) : f x=true := by
  induction depth generalizing lo with
  | zero =>
    simp only [pow_zero] at high
    have eq : x=lo := by omega
    simpa only [eq,checkInterval] using h
  | succ depth ih =>
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp h
    rw [pow_succ] at high
    by_cases below : x<lo+2^depth
    · exact ih left low below
    · exact ih right (by omega) (by omega)

-- A common multiple of 1 through 13859, certified by interval_sound.
private def multiple : ℕ := 0xa5ef6036263232f0cad85e5f067c0ddbaf05c84d7c0ef60a9aafc950f4d8ceaf9907a76e5b34dd9deaf8adb25d8e8e907de4df35e6fb5c1825791d513ef36ab384774fbdc553fbebbe190326bc9fa2a3d9d28825a260704a8a83eb64f33381e10c0caba019fa38b6c08ca207130280936296b290a2ff2a8a8edb5d5f261eb4bb466a5ff55928832c9b579c90d827f93ae24c1cf36b58b6efc1370bf26cae1aa948ab08e9761e009f2c4610c1acc279979a2e0ba9956f626e99d6ae4dcb589bf2c4b087089cad8b539ac248aa6507d28b198d99969fd26ca2baa4f2d391ff25d64ecd20f474afe04f896f2520b8525bd5e75768faa9aec3fa04d5a0b7d877b9a7e0feeb6d5a8f5b788c5e1be22327c53df1e0022b45572966c7edfd517c466f09b1ef5ee17e75aba09a8384615e8d6b503912f37643e373838a85c96ca4896c7937095e5192a5fb2ba4f9f5714a65583f06f09fbf3fa4f6dfc1f0d7a3dcc50333a97ca7e91c1234573592410399d4c07f499375737157692b3c64a97fb953faf961865b1e0da0929335469449db615d68d107eae34689dd65b46398cad412e583fee3e18d200649be8f2104dcc129473a5c44ca23a7518103f37e87f94967fb9fbf2c5aa987529d8b4cbb74ca4337b82d806a5ba497ae14fc9c680f7f5ee9298bd8fe06fbd8e07e37ba2d23388709697e6788e5cf9cbcc1ac8d2b6050b592d3aeb1fa21a54ee1378ffd4d47e051fcea2c82e2869ce7bc86168d217db4d01fab56fe3c433b63ebb0f4ba3d243ebe2322e45919fd83ec6ed8e317d103a703d84fd24dc86ccf573737931ec6c4ee71c48b4a8b815f3e9a2d8e1e76ebcef938f2d7e4b0bb325ad1e064b380d50c9ce9d307a0190c6b299d21ed58b02108ad826d956535efc89664b4806bf2d9e05b19e94172590260b9940f0567e8eec21f9356c036a3bbd88627d442fe644d59bdfe55757fd47602604e2fbd28e0cfd97f4a3ccc7f6c5cf860c9ae14b2e4665368a4a7d8861121d51a9d99b966f591c6c866c00e605b222fa3a527bdc0c61d53ede5edc4cff1e14caedb162ddb8cda2e3f47129e9072c9bd772331f8fd59fc7e3ce94acf63dc4b0cba60c11644d6211e71aebfcac12ff8f3f89f6d831a73026f500878a2af2b2fb7778943a801bbbec361988ba40389b952138b90345e9ed1e9881d8e42bc8eb0554ce73ae230e10a9aa0d49632940d654c6a140f0a5a0bcab68c1d0e2ac252092f2d8daadb0f04716b40025918f087a0783815fd8c1750cc5053c5b5daff608a3f98eab323733795260d07e58d0f2d47edca793233b65692a36bd27ab025569867ee3761dc411a5d8fb0f7d791b271bb52e82519fb2618601a60b65c279596563b29b93e4db4d4464d7b9f971bcd5ef22b1be581123997990dc67a80b1ebb7a91858454e1af38ce612aa5778d7c28e4c309308a7fb69998bfda342b93a6a672bf8d238f022c557f507d438f7dc93aabd870807d0ce1ca1104c1fc58cbdf7ebf5c7f67f4d66c957037e40704f0202da4adaf5810e5a11e92163d7d4c928657f6cf6fd37901ce96121c648d65f180a609767f0d4cabf2f199c055f10e294b494caf082669e7a2a2064decabb3e90ee5ea801a4a6a2201fb46e8ed25e9483b92b8ca2c36639bcb1c492b511e737864c3883d0b5d6e909ee0352f2e00ecb1b3bfcc6f9957d7d543e9db2c114e9db2dd8414f93c4ab67300d3b1e5369734bb2a9ffd4083eb4a5683f0d2930e9a1a9e6e979f45a89e85c31084937611d6af797f82afb6288701871795e1c38239a179f7b94dfa3a11ac23a033a68d56484ab5fd5b64d1803b6cf3cda8a1e082b0e079fe77ce4a2dcc6f2962a90284dc029f452bc8ad9374dca4361cccbc35dccbfedf8e8e9d41c1cb3ffd1ad0b49bc0c417a209fd0876dff12b95ba388cc498d5c5fbcbec77d30ba43877a9b2de3abc7ed97c7a8136a6d5e1b9bae6d2b9b340454fc5784b4cc3fdfa556f0f9ec3fb980471a449eb1fcadc9dfbb83bacb93e38c5b0c8aad13d7a75037b0b72df453cc2e3bf26da6e65177808dc2c3e5c46f2b622689bc2f93156a6115716b07e4e15f6a0c39962c982f81c43c25bad3f32c79cee338c5a97c10326e1e5194ffedca938d6dc7cf70a873d52769859dd18468bf7926455b716f07591042d65f831b58bf16a77a34432c74c386e8563fad702758b006a5e1386c594c535866e49780fdf2c03ac9d2d73ccb67e74e33d474867ff00ad4e4a5d13bec5f8febfbd7a503199cd2d3a26c256a2d6025e08a010a0eeedec582ce6f1256849bd68db9ed8f0d86f182e88d766a8c3b329adb7be1d296e18d4f9a645aedb17d485cb791af1c7581552111865af6616affbde69cf22c2e08af1452364adf2d142194dca7c32c497f0790b994e7553c041705d54e51055c80e4ce0b753b32f83b0e5f18d5b8c3356f051a1e62679f9d2f92b6a20849bbfdfc6f6cc370525a3ec3c5c419aa605e5b12f4b620082ffb9a6d2676528789c73bb3ac82e9893330c2b9267bdc33891248021a9a7365c4d252bf5a774be5bef258bd5d01ab34769c00297701641331c6f6a4d0405674c7c87b7fcc93e97023e7f6dd758516d562a1a1bcb81fe8cd1985915d374a137746d2b7d39344c6ad9392f9fc8fa97a40f4a2b45cacf97c52fbfbf54657bc2ad7b6518215759b761df5d234b16cd5f8f2c3c32143f7193e0dbe1252639eca1789a0e7ecb5607c8e461e7fe95da14248f47656ddc410fe06ee438e9c9a300d16743207c10f3634b5f4535ed4c9a0f55ef4db8bc2931c5c8a4b210ba419a2d928061e7bbd85d0119629a7152d0f79cc721123961b43d52d9d0d04e6b647a7b17b2999de3af0013135fbaff5c6b3cd20884ad8fa01877b8b84caa62c6525d248c179c8c882d0a5781b284149c751d85ae078c4d48de271149007360d4800986cc0e7aa80846535f9aed0a9244ed3549563f633a7981ddd588d44e605e2dc019dd86c39be349b2f8fcb959b9e613ecbeba4ab81d90a2133342714b917a82c5e3c6e91c019af2b623f900e48f00d1719fff6a77ab22d68b7de45e0d67260b968acbd046d71896638e56cca7df607da46fbcfd8cad037e64a3777b3fd31c24604e9913c6188117ba499fc8b9b34e94ee83cb89aeaddbc126b16a64942537ce544407e4a056a20ab818e604a06482e9f9fa107a46276d0b433c10f964208e6c88c32e82773ce16c7ccaf5504be882a52e3b8ecd6cb171a9351a9eb53c89ee6ea1baca6b96b832a736aaecbfd79132a9a03faac1e69146dac8343b7f0594910efe0b0c79bc2f63d70cbbc47f38def485b2bb4859748da73b44e8b29c739482884ff3909311021acecfa93c3d2dbe8dbddb3eb5d468da6f2b85821d9e034193b3a613b83751f858b022524d52e2024146ec8860fa68782385c46141b373ef8bc6559c440c449199d322e3e569c8f185856dab34c7831ebd04e13c24d06e3b15ed36667d2ee4056ba34298d65de402eda96427a3426c2b43315196000

private def seeds : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,18,21,22,24,25,26,30]
def exponents : List ℕ := [1,2,3,4,5,6,7,9,10,18]

private theorem small_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ap : 0<n.factorization 2) (test : Test n 11) : n.factorization 2∈seeds := by
  let a:=n.factorization 2
  have limit:=seed_limit hn ap test
  have value : 4*oddLCM 11-1=13859 := by decide +kernel
  rw [value] at limit
  have all : checkInterval (fun i=>decide (i=0 ∨ (13859 < i) ∨ i∣multiple)) 14 0=true := by decide +kernel
  have commonDiv : common 13859∣multiple := by
    apply Finset.lcm_dvd
    intro i mem
    obtain ⟨pos,le⟩:=Finset.mem_Icc.mp mem
    have r:=of_decide_eq_true (interval_sound all (Nat.zero_le i) (by norm_num; omega))
    simpa [show i≠0 by omega,Nat.not_lt.mpr le] using r
  have xv : 2^a+1∣multiple:=limit.trans commonDiv
  have up:=Nat.le_of_dvd (show 0 < multiple by decide +kernel) xv
  have high : multiple < 2^20008 := by decide +kernel
  have al : a<20008 := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (by omega)
  have table : checkInterval (fun j=>decide (j=0 ∨ 20008≤j ∨ ¬2^j+1∣multiple ∨ j∈seeds)) 15 0=true := by decide +kernel
  have row:=of_decide_eq_true (interval_sound table (Nat.zero_le a) (by norm_num; omega))
  simpa [show a≠0 from ap.ne',Nat.not_le.mpr al,xv] using row

private instance (x p : ℕ) : Decidable (Largest x p) := by unfold Largest; infer_instance

private def allowed (a : ℕ) : Bool :=
  let x:=2^a+1
  decide (∃p∈x.primeFactors, Largest x p ∧
    ∃v∈List.range 14, 0<v ∧ p^v+1∣13860)


private theorem allowed_of_test {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ap : 0<n.factorization 2) (test : Test n 11) : allowed (n.factorization 2)=true := by
  obtain ⟨p,largest,bounds⟩:=test
  obtain ⟨pp,root,_⟩:=Nat.mem_primeFactors.mp largest.1
  have dv:=successor_dvd pp ap root bounds
  rw [show 4*oddLCM 11=13860 by decide +kernel] at dv
  let v:=n.factorization p
  have small:=Nat.le_of_dvd (by decide : 0<13860) dv
  have pv : 0<v:=pp.factorization_pos_of_dvd hn.2.ne' (root.trans (seed_dvd_number hn ap))
  have le:=Nat.pow_le_pow_left pp.two_le v
  have high : v<14 := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (show 2^v<2^14 by norm_num; change p^v+1≤13860 at small; omega)
  exact decide_eq_true ⟨p,largest.1,largest,v,List.mem_range.mpr high,pv,dv⟩

/-- Across every odd core, a successor bound of eleven permits just ten
positive binary exponents. -/
theorem ten_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ap : 0<n.factorization 2) (test : Test n 11) : n.factorization 2∈exponents := by
  have mem:=small_seed hn ap test
  have ok:=allowed_of_test hn ap test
  have cert : seeds.filter allowed=exponents := by decide +kernel
  rw [←cert]
  exact List.mem_filter.mpr ⟨mem,ok⟩

theorem eighteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (high : 10<n.factorization 2) (test : Test n 11) : n.factorization 2=18 ∧ n.factorization 109=1 := by
  have mem:=ten_exponents hn (by omega) test
  have eq : n.factorization 2=18 := (by decide +kernel : ∀j∈exponents,10<j → j=18) _ mem high
  obtain ⟨p,largest,bounds⟩:=test
  have actual : (2^18+1:ℕ).primeFactors.filter (Largest (2^18+1)) = {109} := by decide +kernel
  have sp : seed n=2^18+1 := by rw [seed,eq]
  have prim:=largest.1
  rw [sp] at largest prim
  have is109:=Finset.mem_filter.mpr ⟨prim,largest⟩
  rw [actual,Finset.mem_singleton] at is109
  subst p
  have root : 109∣seed n := sp ▸ (by decide)
  have pp : Nat.Prime 109 := by decide
  have dv:=successor_dvd pp (by omega : 0<n.factorization 2) root bounds
  rw [show 4*oddLCM 11=13860 by decide +kernel] at dv
  have pos:=pp.factorization_pos_of_dvd hn.2.ne' (root.trans (seed_dvd_number hn (by omega)))
  have le:=Nat.le_of_dvd (by decide : 0<13860) dv
  have three : n.factorization 109<3 := (Nat.pow_lt_pow_iff_right (by decide : 1<(109:ℕ))).mp
    (show 109^n.factorization 109<109^3 by norm_num; omega)
  have ne : n.factorization 109≠2 := by intro ex;rw [ex] at dv;exact (by decide : ¬109^2+1∣(13860:ℕ)) dv
  exact ⟨eq,by omega⟩

end SmallSuccessor

/-! A finite verifier for the remaining odd prime-power components in a
unitary divisor product. The estimate for the smallest remaining component
follows the product bound of Subbarao and Warren and Wall. -/
namespace ComponentCensus

def mass (S : Finset ℕ) := ∏x∈S,x
def up (S : Finset ℕ) := ∏x∈S,(x+1)
def Candidate (S : Finset ℕ) := ∀x∈S,1<x ∧ Odd x ∧ IsPrimePow x

private theorem positive {S : Finset ℕ} (info : Candidate S) : 0 < mass S :=
  Finset.prod_pos (fun x m=>by have := (info x m).1; omega)

private theorem strict_mass {S : Finset ℕ} (ne : S.Nonempty) (info : Candidate S) : mass S<up S := by
  exact Finset.prod_lt_prod_of_nonempty (fun x m=>by have := (info x m).1; omega)
    (fun x _=>Nat.lt_succ_self x) ne

private theorem shortfall (S : Finset ℕ) (x : ℕ) (small : ∀y∈S,x≤y) :
    (x+1)*up S ≤ (x+1)*mass S + S.card*up S := by
  induction S using Finset.induction_on with
  | empty => simp [up,mass]
  | insert y S absent ih =>
    have childBound:=ih (fun z m=>small z (Finset.mem_insert_of_mem m))
    have xy:=small y (Finset.mem_insert_self y S)
    have first:=Nat.mul_le_mul_left y childBound
    have second:=Nat.mul_le_mul_right (up S) (show x+1≤y+1 by omega)
    simp only [up,mass,Finset.prod_insert absent,Finset.card_insert_of_notMem absent]
    change (x+1)*((y+1)*up S) ≤ (x+1)*(y*mass S)+(S.card+1)*((y+1)*up S)
    nlinarith only [first,second,Nat.zero_le (S.card*up S)]

private theorem denominator_count (S : Finset ℕ) (info : Candidate S) :
    (mass S).primeFactors.card ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | insert x S absent ih =>
    have child : Candidate S:=fun y m=>info y (Finset.mem_insert_of_mem m)
    have hx:=info x (Finset.mem_insert_self x S)
    have n:=(isPrimePow_iff_card_primeFactors_eq_one.mp hx.2.2)
    have prod : mass (insert x S)=x*mass S := by simp [mass,absent]
    rw [prod,Nat.primeFactors_mul (by omega) (positive child).ne',Finset.card_insert_of_notMem absent]
    have c:=Finset.card_union_le x.primeFactors (mass S).primeFactors
    have old:=ih child
    omega

private theorem budget {S : Finset ℕ} (info : Candidate S) {N D : ℕ}
    (np : 0<N) (bal : N*mass S=D*up S) : S.card≤N.factorization 2 := by
  have two : 2^S.card∣up S := by
    rw [up,←Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun x m=>even_iff_two_dvd.mp (info x m).2.1.add_one)
  have cop : (mass S).Coprime 2 := Nat.coprime_prod_left_iff.mpr
    (fun x m=>Nat.coprime_two_right.mpr (info x m).2.1)
  have inN : 2^S.card∣N := (cop.pow_right S.card).symm.dvd_of_dvd_mul_right
    (bal ▸ dvd_mul_of_dvd_right two D)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization np.ne').mp inN

private theorem next_bound {S : Finset ℕ} (ne : S.Nonempty) (info : Candidate S) {N D : ℕ}
    (dp : 0<D) (bal : N*mass S=D*up S) :
    D<N ∧ (S.min' ne+1)*(N-D)≤S.card*N := by
  let x:=S.min' ne
  have short:=shortfall S x (fun y m=>Finset.min'_le S y m)
  have strict:=strict_mass ne info
  have np : D<N := by
    by_contra! h
    have low:=Nat.mul_le_mul_right (mass S) h
    have high:=Nat.mul_lt_mul_of_pos_left strict dp
    omega
  refine ⟨np,?_⟩
  have h:=Nat.mul_le_mul_left D short
  have lifted : (x+1)*N*mass S≤((x+1)*D+S.card*N)*mass S := by
    calc (x+1)*N*mass S = D*((x+1)*up S) := by rw [Nat.mul_assoc,bal]; ring
         _ ≤ _ := h
         _ = ((x+1)*D)*mass S+S.card*(D*up S) := by ring
         _ = _ := by rw [←bal]; ring
  have plain:=Nat.le_of_mul_le_mul_right lifted (positive info)
  change (x+1)*(N-D)≤S.card*N
  rw [Nat.mul_sub_left_distrib]
  omega

def choices (b N D lo hi : ℕ) : List ℕ :=
  if b=1 then [D/(N-D)]
  else if b=D.primeFactors.card then
    D.primeFactorsList.eraseDups.flatMap (fun p=>(List.range (Nat.log 2 hi+1)).map (p^·))
  else List.range' lo (hi+1-lo)

private theorem choice_mem {S : Finset ℕ} (ne : S.Nonempty) (info : Candidate S)
    {N D b lo hi : ℕ} (np : D<N) (bal : N*mass S=D*up S) (dvd : D∣mass S)
    (count : S.card≤b) (low : lo≤S.min' ne) (high : S.min' ne≤hi) :
    S.min' ne∈choices b N D lo hi := by
  let x:=S.min' ne
  have xm : x∈S:=Finset.min'_mem _ _
  have xp:=(info x xm).1
  let T:=S.erase x
  have tc:=Finset.card_erase_add_one xm
  have mx : x*mass T=mass S:=Finset.mul_prod_erase _ id xm
  have ux : (x+1)*up T=up S:=Finset.mul_prod_erase _ (fun y : ℕ=>y+1) xm
  unfold choices
  split
  next one =>
    have empty : T=∅:=Finset.card_eq_zero.mp (by dsimp [T]; omega)
    rw [empty] at mx ux
    simp only [mass,Finset.prod_empty,mul_one] at mx
    simp only [up,Finset.prod_empty,mul_one] at ux
    change x=mass S at mx
    change x+1=up S at ux
    rw [←mx,←ux] at bal
    have step : D=x*(N-D) := by
      have sub : N-D+D=N := by omega
      nlinarith only [bal,congrArg (x*·) sub]
    exact List.mem_singleton.mpr ((Nat.div_eq_of_eq_mul_left (by omega) step).symm)
  next _ =>
    split
    next saturated =>
      obtain ⟨p,k,prime,positiveK,repr⟩:=(isPrimePow_nat_iff x).mp (info x xm).2.2
      have must : p∣D := by
        by_contra bad
        have cop:=prime.coprime_iff_not_dvd.mpr bad
        have dt : D∣mass T:= (cop.pow_left k).symm.dvd_of_dvd_mul_left
          (by rw [repr,mx];exact dvd)
        have it : Candidate T:=fun y m=>info y (Finset.mem_of_mem_erase m)
        have size:= (Finset.card_le_card (Nat.primeFactors_mono dt (positive it).ne')).trans
          (denominator_count T it)
        change (S.erase x).card+1=S.card at tc
        dsimp [T] at size
        omega
      have pp : p∈D.primeFactorsList.eraseDups := List.mem_eraseDups.mpr
        (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (Nat.mem_primeFactors.mpr
          ⟨prime,must,fun z=>by rw [z] at dvd;exact (positive info).ne' (zero_dvd_iff.mp dvd)⟩))
      have limit : k≤Nat.log 2 hi := Nat.le_log_of_pow_le (by decide)
        ((Nat.pow_le_pow_left prime.two_le k).trans (repr ▸ high : p^k≤hi))
      exact List.mem_flatMap.mpr ⟨p,pp,List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),repr⟩⟩
    next _ =>
      exact List.mem_range'.mpr ⟨x-lo,by omega,by simp;omega⟩

def verify (ends : List ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | 0,z,_,N,D => decide (N≠D ∨ z∈ends)
  | depth+1,z,lo,N,D =>
    if N=D then decide (z∈ends)
    else if N<D ∨ ¬D.Coprime z then true
    else
      let b:=N.factorization 2
      if b<D.primeFactors.card then true
      else
        let hi:=b*N/(N-D)-1
        (choices b N D lo hi).all fun x=>
          if lo≤x ∧ x≤hi ∧ x%2=1 ∧ x.Coprime z ∧ x.primeFactors.card=1 then
            let v:=N*x
            let w:=D*(x+1)
            let g:=v.gcd w
            verify ends depth (z*x) (x+1) (v/g) (w/g)
          else true

private theorem reduce_balance {V W X Y : ℕ} (vp : 0<V) (eq : V*X=W*Y) :
    (V/V.gcd W)*X=(W/V.gcd W)*Y := by
  let g:=V.gcd W
  have gp : 0<g:=Nat.gcd_pos_of_pos_left _ vp
  apply Nat.eq_of_mul_eq_mul_left gp
  calc g*(V/g*X)=(V/g*g)*X := by ring
       _ =V*X := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left V W)]
       _ =W*Y := eq
       _ =(W/g*g)*Y := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right V W)]
       _ = _ := by ring

/-- A successful certificate lists every possible completed odd part. -/
theorem sound (ends : List ℕ) (depth z lo N D : ℕ) (S : Finset ℕ)
    (info : Candidate S) (pair : (S:Set ℕ).Pairwise Nat.Coprime)
    (initial : z.Coprime (mass S)) (floor : ∀x∈S,lo≤x)
    (np : 0<N) (dp : 0<D) (cop : N.Coprime D) (size : S.card≤depth)
    (bal : N*mass S=D*up S) (checked : verify ends depth z lo N D=true) :
    z*mass S∈ends := by
  induction depth generalizing z lo N D S with
  | zero =>
    have empty:=Finset.card_eq_zero.mp (show S.card=0 by omega)
    subst S
    simp [mass,up] at bal ⊢
    simpa [verify,bal] using checked
  | succ depth ih =>
    rcases S.eq_empty_or_nonempty with empty|ne
    · subst S
      simp [mass,up] at bal ⊢
      simpa [verify,bal] using checked
    obtain ⟨strict,bound⟩:=next_bound ne info dp bal
    have dv : D∣mass S := cop.symm.dvd_of_dvd_mul_left (bal ▸ dvd_mul_right D _)
    have dz : D.Coprime z := initial.symm.coprime_dvd_left dv
    let b:=N.factorization 2
    have sc : S.card≤b:=budget info np bal
    have dc:= (Finset.card_le_card (Nat.primeFactors_mono dv (positive info).ne')).trans
      (denominator_count S info)
    let x:=S.min' ne
    have xm : x∈S:=Finset.min'_mem _ _
    let hi:=b*N/(N-D)-1
    have lim:=bound.trans (Nat.mul_le_mul_right N sc)
    have upx:= (Nat.le_div_iff_mul_le (by omega : 0<N-D)).mpr lim
    have inside : x≤hi := by dsimp [x,hi]; omega
    have minChoice:=choice_mem ne info strict bal dv sc (floor x xm) inside
    let T:=S.erase x
    have mx : x*mass T=mass S:=Finset.mul_prod_erase _ id xm
    have ux : (x+1)*up T=up S:=Finset.mul_prod_erase _ (fun y : ℕ=>y+1) xm
    have zFactors:=Nat.coprime_mul_iff_right.mp (mx.symm ▸ initial : z.Coprime (x*mass T))
    have xTail : x.Coprime (mass T):=Nat.coprime_prod_right_iff.mpr (fun y m=>
      pair xm (Finset.mem_of_mem_erase m) (Finset.ne_of_mem_erase m).symm)
    have tailCop:=(Nat.coprime_mul_iff_left.mpr ⟨zFactors.2,xTail⟩ : (z*x).Coprime (mass T))
    have lower : ∀y∈T,x+1≤y := fun y m=>lt_of_le_of_ne (Finset.min'_le S y
      (Finset.mem_of_mem_erase m)) (Finset.ne_of_mem_erase m).symm
    have test : lo≤x ∧ x≤hi ∧ x%2=1 ∧ x.Coprime z ∧ x.primeFactors.card=1 :=
      ⟨floor x xm,inside,Nat.odd_iff.mp (info x xm).2.1,zFactors.1.symm,
        isPrimePow_iff_card_primeFactors_eq_one.mp (info x xm).2.2⟩
    simp only [verify,if_neg strict.ne',if_neg (show ¬(N<D ∨ ¬D.Coprime z) by omega),
      if_neg (show ¬N.factorization 2<D.primeFactors.card by dsimp [b] at sc;omega)] at checked
    have step:=List.all_eq_true.mp checked x minChoice
    change (if lo≤x ∧ x≤hi ∧ x%2=1 ∧ x.Coprime z ∧ x.primeFactors.card=1 then
      verify ends depth (z*x) (x+1) ((N*x)/((N*x).gcd (D*(x+1))))
        ((D*(x+1))/((N*x).gcd (D*(x+1)))) else true)=true at step
    rw [if_pos test] at step
    have vx : 0<N*x:=Nat.mul_pos np (by have := (info x xm).1;omega)
    have wy : 0<D*(x+1):=Nat.mul_pos dp (Nat.succ_pos _)
    have gpos:=Nat.gcd_pos_of_pos_left (D*(x+1)) vx
    have newBal : (N*x)*mass T=(D*(x+1))*up T := by
      simpa only [Nat.mul_assoc,mx,ux] using bal
    have nt:=Finset.card_erase_add_one xm
    have finish:=ih (z*x) (x+1) _ _ T (fun y m=>info y (Finset.mem_of_mem_erase m))
      (pair.mono (Finset.erase_subset x S)) tailCop lower
      (Nat.div_pos (Nat.le_of_dvd vx (Nat.gcd_dvd_left _ _)) gpos)
      (Nat.div_pos (Nat.le_of_dvd wy (Nat.gcd_dvd_right _ _)) gpos)
      (Nat.coprime_div_gcd_div_gcd gpos) (by dsimp [T];omega) (reduce_balance vx newBal) step
    simpa only [Nat.mul_assoc,mx] using finish

end ComponentCensus

/-! Apply the finite component verifier to the odd part of a unitary perfect number. -/
namespace CensusFamilies
open ComponentCensus
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_odd_primeFactors_le)

def parts (n : ℕ) := (n.primeFactors.erase 2).image (OneSuccessor.part n)

theorem exponent_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 0<n.factorization 2 := by
  by_contra! h
  have eq : n.factorization 2=0 := by omega
  have two : 2∉n.primeFactors := by
    intro m
    have pos:=Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors m)
    omega
  have same : n.primeFactors.filter (fun p=>p≠2)=n.primeFactors := by
    apply Finset.filter_true_of_mem
    intro p m r
    exact two (r ▸ m)
  have card:=card_odd_primeFactors_le hn
  rw [same,←Nat.factorization_def _ Nat.prime_two,eq] at card
  have prod:=prod_primeFactors_pow_self hn.2.ne'
  have bal:=prod_eq_two_mul hn
  rcases n.primeFactors.eq_empty_or_nonempty with none|ne
  · rw [none,Finset.prod_empty] at prod bal
    omega
  · have one : n.primeFactors.card=1 := by have := Finset.card_pos.mpr ne;omega
    obtain ⟨p,hp⟩:=Finset.card_eq_one.mp one
    rw [hp,Finset.prod_singleton] at prod bal
    have pm : p∈n.primeFactors:=hp ▸ Finset.mem_singleton_self p
    have bound:=Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors pm)
    have min:=(Nat.prime_of_mem_primeFactors pm).two_le
    omega

theorem data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    Candidate (parts n) ∧ ((parts n:Set ℕ).Pairwise Nat.Coprime) ∧
    n=2^n.factorization 2*mass (parts n) ∧
    2^(n.factorization 2+1)*mass (parts n)=(2^n.factorization 2+1)*up (parts n) ∧
    (parts n).card≤n.factorization 2+1 := by
  let B:=n.primeFactors.erase 2
  let F:=OneSuccessor.part n
  have inPrimes {p : ℕ} (m : p∈B) : p∈n.primeFactors:=Finset.mem_of_mem_erase m
  have prime {p : ℕ} (m : p∈B) := Nat.prime_of_mem_primeFactors (inPrimes m)
  have pos {p : ℕ} (m : p∈B) := (prime m).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors (inPrimes m))
  have dis {p q : ℕ} (m : p∈B) (j : q∈B) (diff : p≠q) : (F p).Coprime (F q):=
    (((Nat.coprime_primes (prime m) (prime j)).mpr diff).pow_left _).pow_right _
  have inj : Set.InjOn F B := by
    intro p m q j eq
    by_contra diff
    have c:=dis m j diff
    rw [eq,Nat.coprime_self] at c
    have big:=Nat.one_lt_pow (pos j).ne' (prime j).one_lt
    change q^n.factorization q=1 at c
    omega
  have info : Candidate (parts n) := by
    rintro x hx
    obtain ⟨p,m,rfl⟩:=Finset.mem_image.mp hx
    exact ⟨Nat.one_lt_pow (pos m).ne' (prime m).one_lt,
      ((prime m).odd_of_ne_two (Finset.ne_of_mem_erase m)).pow,
      (isPrimePow_nat_iff _).mpr ⟨p,n.factorization p,prime m,pos m,rfl⟩⟩
  have pair : (parts n:Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy ne
    obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp hy
    exact dis pm qm (fun e=>ne (congrArg F e))
  have primeTwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (exponent_pos hn).ne',hn.2.ne'⟩
  have mx : mass (parts n)=∏p∈B,F p := Finset.prod_image inj
  have ux : up (parts n)=∏p∈B,(F p+1) := Finset.prod_image inj
  have prod:=Finset.mul_prod_erase n.primeFactors F primeTwo
  change F 2*(∏p∈B,F p)=_ at prod
  rw [←mx,show (∏p∈n.primeFactors,F p)=n from prod_primeFactors_pow_self hn.2.ne'] at prod
  have left:=Finset.mul_prod_erase n.primeFactors (fun p=>F p+1) primeTwo
  change (F 2+1)*(∏p∈B,(F p+1))=_ at left
  have full : (∏p∈n.primeFactors,(F p+1))=2*n := by
    simpa only [F,OneSuccessor.part,Nat.add_comm 1] using prod_eq_two_mul hn
  rw [←ux,full] at left
  have balance : 2^(n.factorization 2+1)*mass (parts n)=(2^n.factorization 2+1)*up (parts n) := by
    change (2^n.factorization 2+1)*up (parts n)=2*n at left
    calc _ = 2*(F 2*mass (parts n)) := by dsimp only [F,OneSuccessor.part];rw [pow_succ];ring
         _ = 2*n := congrArg (2*·) prod
         _ = _ := left.symm
  have len:=card_odd_primeFactors_le hn
  rw [←Nat.factorization_def _ Nat.prime_two] at len
  have bEq : B=n.primeFactors.filter (fun p=>p≠2) := by ext p;simp [B,and_comm]
  have cardB : B.card≤n.factorization 2+1 := by rw [bEq];exact len
  exact ⟨info,pair,prod.symm,balance,Finset.card_image_le.trans cardB⟩

theorem all_exponents {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (exp : n.factorization 2=a)
    {ends : List ℕ} (check : verify ends (a+1) 1 3 (2^(a+1)) (2^a+1)=true) :
    ∃m∈ends,n=2^a*m := by
  obtain ⟨info,pair,prod,bal,len⟩:=data hn
  rw [exp] at prod bal len
  have ap : 0<a:=exp ▸ exponent_pos hn
  have odd : Odd (2^a+1) := Nat.odd_iff.mpr (by have dv:=dvd_pow_self 2 ap.ne';omega)
  have cop := (Nat.coprime_two_left.mpr odd).pow_left (a+1)
  have finish:=sound ends (a+1) 1 3 (2^(a+1)) (2^a+1) (parts n) info pair (Nat.coprime_one_left _)
    (fun x m=>by have big:=(info x m).1;have o:=Nat.odd_iff.mp (info x m).2.1;omega)
    (by positivity) (Nat.succ_pos _) cop len bal check
  exact ⟨mass (parts n),by simpa using finish,prod⟩

theorem at_eighteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (exp : n.factorization 2=18)
    (once : n.factorization 109=1)
    (check : verify [558326515909036875] 18 109 3 262144 132275=true) :
    n=146361946186458562560000 := by
  obtain ⟨info,pair,prod,bal,len⟩:=data hn
  rw [exp] at prod bal len
  have mem : 109∈(parts n) := by
    apply Finset.mem_image.mpr
    have pr : Nat.Prime 109 := by decide
    have divides:=Nat.dvd_of_factorization_pos (p:=109) (n:=n) (by omega)
    exact ⟨109,Finset.mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨pr,divides,hn.2.ne'⟩⟩,
      by simp [OneSuccessor.part,once]⟩
  let S:=(parts n).erase 109
  have mx : 109*mass S=mass (parts n):=Finset.mul_prod_erase _ id mem
  have ux : 110*up S=up (parts n):=Finset.mul_prod_erase _ (fun x : ℕ=>x+1) mem
  have smaller : Candidate S:=fun x m=>info x (Finset.mem_of_mem_erase m)
  have dis : Nat.Coprime 109 (mass S):=Nat.coprime_prod_right_iff.mpr (fun x m=>
    pair mem (Finset.mem_of_mem_erase m) (Finset.ne_of_mem_erase m).symm)
  have count:=Finset.card_erase_add_one mem
  rw [←mx,←ux] at bal
  norm_num at bal
  have normalized : 262144*mass S=132275*up S := by omega
  have finish:=sound [558326515909036875] 18 109 3 262144 132275 S smaller
    (pair.mono (Finset.erase_subset _ _)) dis
    (fun x m=>by have big:=(smaller x m).1;have o:=Nat.odd_iff.mp (smaller x m).2.1;omega)
    (by decide) (by decide) (by decide) (by dsimp [S];omega) normalized check
  rw [mx,List.mem_singleton] at finish
  rw [prod,finish]
  decide

end CensusFamilies

namespace CensusNumbers
open ComponentCensus

def knownOdd (a : ℕ) : List ℕ :=
  if a=1 then [3,45] else if a=2 then [15] else if a=6 then [1365] else []

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem through_ten : ∀a∈List.range' 1 10,verify (knownOdd a) (a+1) 1 3 (2^(a+1)) (2^a+1)=true := by
  decide +kernel

theorem last : verify [558326515909036875] 18 109 3 262144 132275=true := by
  decide +kernel

end CensusNumbers

/-! Exact classification of all unitary perfect numbers passing the test at eleven. -/
namespace SuccessorClassification
open OneSuccessor CensusFamilies CensusNumbers
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def five : List ℕ := [6,60,90,87360,146361946186458562560000]

private def witnesses : List (ℕ×ℕ) :=
  [(6,3),(60,5),(90,3),(87360,13),(146361946186458562560000,109)]

private theorem of_product {n : ℕ} (pos : 0<n)
    (prod : (∏p∈n.primeFactors,(1+p^n.factorization p))=2*n) :
    Erdos1052.IsUnitaryPerfect n := by
  have eq:=sum_udiv_eq_prod pos.ne'
  rw [sum_udiv_eq_sum_proper_add pos.ne',prod] at eq
  exact ⟨by omega,pos⟩

/-- The five known examples exhaust the cap at eleven, without any restriction
on the number of repeated odd primes, the odd core, or the size of the number. -/
theorem classified (n : ℕ) : Erdos1052.IsUnitaryPerfect n ∧ Test n 11 ↔ n∈five := by
  constructor
  · rintro ⟨hn,test⟩
    let a:=n.factorization 2
    by_cases small : a≤10
    · have pos:=exponent_pos hn
      have mem : a∈List.range' 1 10 := List.mem_range'.mpr ⟨a-1,by dsimp [a] at *;omega,by simp;dsimp [a] at *;omega⟩
      obtain ⟨m,listed,eq⟩:=all_exponents hn (a:=a) rfl (through_ten a mem)
      have table : ∀j∈List.range' 1 10,∀v∈knownOdd j,2^j*v∈five := by decide +kernel
      rw [eq]; exact table a mem m listed
    · obtain ⟨exp,once⟩:=SmallSuccessor.eighteen hn (by change 10<a;omega) test
      rw [at_eighteen hn exp once last];decide +kernel
  · intro listed
    have rows : witnesses.map Prod.fst=five := rfl
    rw [←rows] at listed
    obtain ⟨⟨m,p⟩,row,rfl⟩:=List.mem_map.mp listed
    have checked : ∀w∈witnesses, 0<w.1 ∧
        (∏r∈w.1.primeFactors,(1+r^w.1.factorization r))=2*w.1 ∧
        Largest (seed w.1) w.2 ∧
        ∀q∈(part w.1 w.2+1).primeFactors,q≠2 → part (part w.1 w.2+1) q≤11 := by
      unfold Largest
      decide +kernel
    obtain ⟨pos,product,largest,bound⟩:=checked (m,p) row
    exact ⟨of_product pos product,p,largest,bound⟩

end SuccessorClassification

#print axioms OneSuccessor.original_iff
#print axioms SmallSuccessor.ten_exponents
#print axioms ComponentCensus.sound
#print axioms CensusFamilies.at_eighteen
#print axioms CensusNumbers.last
#print axioms SuccessorClassification.classified
