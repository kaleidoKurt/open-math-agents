import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! Checked restrictions on the jump patterns of a hypothetical infinite prime ray.
The arithmetic method for long runs and its original search are due to the structure
worker. The block certificate uses the five-prime labelled-graph method of the
certificate worker. The increasing affine periodic-word exclusion is by the lead,
extending the constant-jump predecessor of @ubuwaits. This file checks both finite
certificates in the ordinary Lean kernel. -/

/-! # Periodic jumps on an increasing chain of primes

For a chain with p(i+1)+1 = 2^u(i) p(i), no positive jump word can
repeat forever. On one period the affine maps compose to a permutation
modulo the prime at the start of the tail. Its orbit returns to zero,
which would make that prime divide a larger prime.

This extends the constant-jump argument used by @ubuwaits in the event
reduction Erdos1052.erdos_1052.R2.H2.R3 to an arbitrary repeating word.
-/
namespace PrimeRayPeriod

theorem grows (p u : ℕ → ℕ) (oddPrime : ∀ i, 2<p i) (pos : ∀ i, 0<u i)
    (step : ∀ i, p (i+1)+1=2^(u i)*p i) : StrictMono p := by
  apply strictMono_nat_of_lt_succ
  intro i
  have two : 2≤(2:ℕ)^(u i) := Nat.le_pow (pos i)
  have := Nat.mul_le_mul_right (p i) two
  have := step i
  have := oddPrime i
  omega

private theorem return_to_start {α : Type*} [Finite α]
    (z : ℕ → α) (g : α → α) (inj : Function.Injective g)
    (next : ∀ n, z (n+1) = g (z n)) : ∃ t, 0<t ∧ z t=z 0 := by
  have undo (n t : ℕ) (h : z (n+t)=z n) : z t=z 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      apply ih
      apply inj
      simpa only [Nat.succ_add,Nat.succ_eq_add_one,next] using h
  obtain ⟨i,j,hij,eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f:=z) (fun n => Set.mem_univ (z n)) (Set.toFinite Set.univ)
  exact ⟨j-i,by omega,undo i (j-i) (by rwa [show i+(j-i)=j by omega,eq_comm])⟩

theorem no_eventually_periodic (p u : ℕ → ℕ) (prime : ∀ i, (p i).Prime)
    (oddPrime : ∀ i, 2<p i) (pos : ∀ i, 0 < u i)
    (step : ∀ i, p (i+1)+1=2^(u i)*p i)
    (per : ∃ N T, 0<T ∧ ∀ i, u (N+i+T)=u (N+i)) : False := by
  obtain ⟨N,T,Tpos,hper⟩ := per
  let v (i : ℕ) := u (N+i)
  let a (i : ℕ) := p (N+i)
  have period (i : ℕ) : v (i+T)=v i := by simpa [v,Nat.add_assoc] using hper i
  have repeatPeriod (k i : ℕ) : v (k*T+i)=v i := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,show k*T+T+i=k*T+i+T by omega,period,ih]
  have s (i : ℕ) : a (i+1)+1=2^(v i)*a i := by simpa [a,v,Nat.add_assoc] using step (N+i)
  have grow : StrictMono a := grows a v (fun i => oddPrime _) (fun i => pos _) s
  let q := a 0
  have qp : q.Prime := prime _
  let : Fact q.Prime := ⟨qp⟩
  have nq : (2 : ZMod q) ≠ 0 := by
    intro eq
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using eq)
    have bound := Nat.le_of_dvd (by decide : 0<2) hd
    exact (Nat.not_le_of_lt (oddPrime _)) bound
  let b (i : ℕ) : ZMod q := a i
  have modstep (i : ℕ) : b (i+1)=2^(v i)*b i-1 := by
    apply eq_sub_iff_add_eq.mpr
    simpa [b] using congrArg (fun h : ℕ => (h : ZMod q)) (s i)
  let block : ℕ → ZMod q → ZMod q := Nat.rec id
    (fun i f x => 2^(v i)*f x-1)
  have blk (i : ℕ) (x : ZMod q) : block (i+1) x=2^(v i)*block i x-1 := rfl
  have inj (i : ℕ) : Function.Injective (block i) := by
    induction i with
    | zero => exact Function.injective_id
    | succ i ih =>
      intro x y h
      rw [blk,blk] at h
      exact ih (mul_left_cancel₀ (pow_ne_zero _ nq) (sub_left_inj.mp h))
  have advance (k i : ℕ) : b (k*T+i)=block i (b (k*T)) := by
    induction i with
    | zero => simp [block]
    | succ i ih =>
      rw [←Nat.add_assoc,modstep,repeatPeriod,ih,blk]
  have walk (k : ℕ) : b ((k+1)*T)=block T (b (k*T)) := by
    simpa [Nat.add_mul] using advance k T
  obtain ⟨t,tp,back⟩ := return_to_start (fun k => b (k*T)) _ (inj T) walk
  have zero : b (t*T)=0 := by
    simpa only [Nat.zero_mul,b,show a 0=q by rfl,ZMod.natCast_self] using back
  have hd := (ZMod.natCast_eq_zero_iff (a (t*T)) q).mp zero
  have same := (prime (N+t*T)).dvd_iff_eq qp.ne_one |>.mp hd
  exact (grow (Nat.mul_pos tp Tpos)).ne same.symm

end PrimeRayPeriod

/-! A local certificate for binary jumps 1 and 5. A long run of 1 restricts
the last value modulo each small prime. Subsequent jumps act on the remaining
residues until one prime divides a visited value. -/
namespace OneFiveRun

def mult (b : Bool) : ℕ := if b then 32 else 2

def transition (q r : ℕ) (b : Bool) : ℕ := (mult b*r+(q-1))%q

theorem transition_correct {f : ℕ→Bool} {p : ℕ→ℕ}
    (step : ∀ i,p (i+1)+1=mult (f i)*p i) (i q : ℕ) (hq : 0<q) :
    transition q (p i%q) (f i)=p (i+1)%q := by
  have h : mult (f i)*p i+(q-1)=p (i+1)+q := by have := step i;omega
  have ce := ((Nat.ModEq.refl (mult (f i))).mul (Nat.mod_modEq (p i) q)).add_right (q-1)
  change _ = _ at ce
  unfold transition
  rw [ce,h,Nat.add_mod_right]

theorem run_eq {p : ℕ→ℕ} (start d : ℕ)
    (h : ∀ i,i<d → p (start+i+1)+1=2*p (start+i)) :
    p (start+d)+(2^d-1)=2^d*p start := by
  induction d with
  | zero => simp
  | succ d ih =>
    have r := ih (fun i hi => h i (by omega))
    have z := h d (by omega)
    have pos : 0 < 2^d := by positivity
    rw [show start+(d+1)=start+d+1 by omega, pow_succ,Nat.mul_right_comm (2^d) 2]
    omega

def anchorOK (q R : ℕ) (good : List ℕ) (witness : ℕ→ℕ) : Bool :=
  (List.range q).all fun r => decide (r∈good ∨
    (witness r ≤ R ∧ (r+(2^(witness r)-1))%q=0))

theorem anchor_sound {f : ℕ→Bool} {p : ℕ→ℕ} {q R : ℕ} {good : List ℕ}
    {witness : ℕ→ℕ} (cert : anchorOK q R good witness=true) (hp : q.Prime)
    (odd : q≠2) (safe : ∀i,p i%q≠0) (step : ∀ i,p (i+1)+1=mult (f i)*p i)
    (run : ∀i,i<R → f i=false) : p R%q∈good := by
  let r := p R%q
  have h := of_decide_eq_true (List.all_eq_true.mp cert r (List.mem_range.mpr (Nat.mod_lt _ hp.pos)))
  rcases h with ok|⟨le,zero⟩
  · exact ok
  let d := witness r
  have hd : R-d+d=R := by dsimp [d];omega
  have eq := run_eq (p:=p) (R-d) d (fun i hi => by
    simpa [mult,run (R-d+i) (by omega)] using step (R-d+i))
  rw [hd] at eq
  have ce := (Nat.mod_modEq (p R) q).add_right (2^d-1)
  change _=_ at ce
  have div : q ∣ 2^d * p (R-d) := Nat.dvd_of_mod_eq_zero (by rw [←eq,←ce];exact zero)
  rcases hp.dvd_mul.mp div with a|a
  · exact (odd ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow a) |>.resolve_left hp.ne_one)).elim
  · exact (safe _ (Nat.mod_eq_zero_of_dvd a)).elim

/-- Test whether a word, starting at a given residue, stays away from zero. -/
def survives (q r : ℕ) : List Bool → Bool
  | [] => decide (r≠0)
  | b::w => decide (r≠0) && survives q (transition q r b) w

def Matches (f : ℕ→Bool) (i : ℕ) (w : List Bool) : Prop :=
  ∀j : Fin w.length, f (i+j.val)=w[j.val]

theorem survives_sound {f : ℕ→Bool} {p : ℕ→ℕ} {q : ℕ} (hq : 0<q)
    (safe : ∀i,p i%q≠0) (step : ∀i,p (i+1)+1=mult (f i)*p i)
    {w : List Bool} {i : ℕ} (h : Matches f i w) : survives q (p i%q) w=true := by
  induction w generalizing i with
  | nil => simpa [survives] using safe i
  | cons b w ih =>
    have hb := h ⟨0,by simp⟩
    simp at hb
    have child : Matches f (i+1) w := by
      intro ⟨j,hj⟩
      have z := h ⟨j+1,by simpa using hj⟩
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using z
    simp [survives,safe i,←hb,transition_correct step i q hq,ih child]

theorem leaf {f : ℕ→Bool} {p : ℕ→ℕ} {q R : ℕ} {w : List Bool} {good : List ℕ}
    (hq : 0<q) (safe : ∀i,p i%q≠0) (step : ∀i,p (i+1)+1=mult (f i)*p i)
    (allowed : p R%q∈good) (h : Matches f R w)
    (cert : good.all (fun r => !(survives q r w))=true) : False := by
  have a := List.all_eq_true.mp cert _ allowed
  rw [survives_sound hq safe step h] at a
  contradiction

theorem fork {f : ℕ→Bool} {R : ℕ} {w : List Bool} (h : Matches f R w)
    (a : Matches f R (w++[false]) → False) (b : Matches f R (w++[true]) → False) : False := by
  have hb : Matches f R (w++[f (R+w.length)]) := by
    intro ⟨j,hj⟩
    by_cases lt : j<w.length
    · simpa [List.getElem_append_left lt] using h ⟨j,lt⟩
    · have e : j=w.length := by simp at hj;omega
      subst j
      simp
  cases z : f (R+w.length)
  · rw [z] at hb;exact a hb
  · rw [z] at hb;exact b hb

inductive Tree where
  | cut (q : ℕ) : Tree
  | node (x y : Tree) : Tree

def check (primes : List ℕ) (good : ℕ→List ℕ) : Tree → List Bool → Bool
  | .cut q,w => primes.contains q && (good q).all (fun r => !(survives q r w))
  | .node x y,w => check primes good x (w++[false]) && check primes good y (w++[true])

theorem close {f : ℕ→Bool} {p : ℕ→ℕ} {primes : List ℕ} {good : ℕ→List ℕ}
    {R : ℕ} (step : ∀i,p (i+1)+1=mult (f i)*p i)
    (safe : ∀q∈primes, 0<q ∧ (∀i,p i%q≠0) ∧ p R%q∈good q)
    (t : Tree) (w : List Bool) (h : Matches f R w) (ck : check primes good t w=true) : False := by
  induction t generalizing w with
  | cut q =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem] at ck
    obtain ⟨hq,hs,allowed⟩ := safe q ck.1
    exact leaf hq hs step allowed h ck.2
  | node x y hx hy =>
    simp only [check,Bool.and_eq_true] at ck
    exact fork h (fun z => hx _ z ck.1) (fun z => hy _ z ck.2)

end OneFiveRun
/-! A long consecutive run of jump 1 forces jump 1 for the rest of a coprime
trajectory with jumps 1 and 5. The residue-cover approach was introduced by
the team's structure worker. Every finite table is checked in the ordinary kernel. -/
namespace OneFiveRun
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def runPrimes : List ℕ := [7, 11, 13, 17, 19, 29, 37, 53, 59, 61, 67, 83, 101, 107, 131, 139, 149, 163, 173, 179, 181]
private def allowed : ℕ → List ℕ
  | 7 => [1, 2, 3, 5]
  | 11 => [1]
  | 13 => [1]
  | 17 => [1, 4, 6, 7, 8, 11, 12, 13, 15]
  | 19 => [1]
  | 29 => [1]
  | 37 => [1]
  | 53 => [1]
  | 59 => [1]
  | 61 => [1]
  | 67 => [1]
  | 83 => [1]
  | 101 => [1]
  | 107 => [1]
  | 131 => [1]
  | 139 => [1]
  | 149 => [1]
  | 163 => [1]
  | 173 => [1]
  | 179 => [1]
  | 181 => [1]
  | _ => []
private def witnesses : ℕ → ℕ → ℕ
  | 7,i => ((0x1000200000000:ℕ) >>> (8*i)) &&& 255
  | 11,i => ((0x108020409070306050000:ℕ) >>> (8*i)) &&& 255
  | 13,i => ((0x1040209050b03080a07060000:ℕ) >>> (8*i)) &&& 255
  | 17,i => ((0x100020000000307000000060005040000:ℕ) >>> (8*i)) &&& 255
  | 19,i => ((0x10d02100e060308110c0f05070b040a090000:ℕ) >>> (8*i)) &&& 255
  | 29,i => ((0x1050216060c030a171907120d1b04150b0918111a140810130f0e0000:ℕ) >>> (8*i)) &&& 255
  | 37,i => ((0x11a02171b200310181e1c0b210d0407112319161f0f1d0a0c0622150e0905140813120000:ℕ) >>> (8*i)) &&& 255
  | 53,i => ((0x111022f120e0322300613180f0c040a2325311f0727142a1933102e0d2105170b09241e2629322d2016081d282c151c2b1b1a0000:ℕ) >>> (8*i)) &&& 255
  | 59,i => ((0x13202063312032a0719342d133804282b26080a1a0f350c2e22141c3931051129182c372725090e0b211b30101736240d202f16231f151e1d0000:ℕ) >>> (8*i)) &&& 255
  | 61,i => ((0x10602160731030c170f0828321c042f0d1a18371039092c291233231d3b0515300b0e271b2e1936382b11223a140a262d352a2113253420241f1e0000:ℕ) >>> (8*i)) &&& 255
  | 67,i => ((0x127020f2817030c103b2913183604400d0a113e3c1c2a1e1433192c372f052041260e160b3a12353f093d1b1d322b2e1f25153934081a312d24380730230622210000:ℕ) >>> (8*i)) &&& 255
  | 83,i => ((0x148021b4908033e1c184a4d091104383f2f1d50193c4b364e340a0c1226050e3923401430431e2851471a073d174c10372e4f3b35330b250d221342274606160f2d3a3224214145152c3120442b1f2a290000:ℕ) >>> (8*i)) &&& 255
  | 101,i => ((0x145021846090326190d47420a5d041e27601a4e0e56483043070b5b5e5405521f21283861231b2d4f2a0f3e573a49123163441708250c415c1d5f4d552f065a53512037222c293d3911621624401c4c2e5950362b3c10153f4b58353b144a341333320000:ℕ) >>> (8*i)) &&& 255
  | 107,i => ((0x146022f472b03223016480e2c0b041d234e3107173e495e0f682d200c1b055c1e5a24264f543228083b18513f424a565f63103469452e2a21150d0a1c4d063d5d671f1a5b592553273a5041556233442914094c3c6619585239406143134b655738601264371136350000:ℕ) >>> (8*i)) &&& 255
  | 131,i => ((0x148022e4960030e2f384a126176042b0f23302639174b5c13566233771d05802c0c1029245a317e277c3a3c18694c3e5d73141a5766636b3452784e1e6e064081472d5f0d3711752a2225165b55321c7f0b28597d7b3b683d7219656a514d6d3f465e36742115541b0a587a677164506c453520530979704f441f086f430742410000:ℕ) >>> (8*i)) &&& 255
  | 139,i => ((0x12902562a320352574c2b40337f046b533d585b4d1b2c22417b345e803805756c8854503e6959205c734e1e1c622d64230a422f7c1835665f1581253984060c76106d4489285531514b3f7e6a3c5a1a217a5d3774874f681f721d6163092e17651424830b0f4327304a7d3b19793686677160081613820e26493a78857007120d48776f11476e46450000:ℕ) >>> (8*i)) &&& 255
  | 149,i => ((0x1570268588e031a696d59358f2b047c1b546a516e5f5a3c367190782c8405307d621c48558c6b29525d6f82608a5b883d3f37127241911779392d268514060931747e2263431d0c499356678d196c342a7b53505e3b7077832f61478b285c8189873e114016382513087321420b926618337a4f3a762e4627808610152407200a65324e75457f0f231f644d440e1e4c0d4b4a0000:ℕ) >>> (8*i)) &&& 255
  | 163,i => ((0x165020f66490328102f67334a740439297d110c3009681e348d4b6b754505943a582a217e9812a00d2631370a1c69921f9e35908e3e4c406c87764e4671064295193b6e595c2b8922837f78995f1350a1640e48272e3273387c0b081d8c6a44935720979f25361b919d8f3d3f864d7041186d5b8882775e4f63472d727b078b435696241a9c3c856f175a815d622c7a8a55239b8416806179549a1560531452510000:ℕ) >>> (8*i)) &&& 255
  | 173,i => ((0x11b02271c5f033628171d82604204493721297a18141e4e83516190436605324a8638a2229d2a8a7b54195d15401f124f64849b523e623c9193440d679506a933464b2f870f39a6a36923769e972b6c8b087c7055ab1a265e35168141482079134d508f653185a19c89535c3f11639a3d3b920c94a8452e0ea56875966b076faa25348047784c8e30a0885b10993a0ba72da4746a6e247f778d9f5a980a2c736d7e8c5909727d587157560000:ℕ) >>> (8*i)) &&& 255
  | 179,i => ((0x16c028a6dab03268b0f6e72ac4404a627368c6510876f627392ad76453e057ba7832895372c8d9b665011b0882470a4636074799399aea277a046483f1f064a7c56a841843b2921961c38082d0b8e4c9c18677e51301258b16b89aa250e7143a53564866191753d7a82942b9a4faf23a35f7898a19f471e4955403a201b070a4b177d2f576aa90d423485903c812a4e225e979e1d54391a09162e690c338f804d5d9d53191568327f5c5214315b135a590000:ℕ) >>> (8*i)) &&& 255
  | 181,i => ((0x138029c390f03709d3e3aa4102004af71879e473f353b84a5a8113021630576b0ab721a88289f5348144058360d3c1e8533a661a926120b3124227d647f068c7766b16dac8173501b08894d298ea02c547949971568419159b3379b0e6f3da31fae86463483a72f6275aa19275213570c1d3260250a237c7e8b656c804f074c8d2b78966790b29a6ea2ad45822e741851561c5f097b8a6b4e4b2a958f99a1442d17555e7a6a4a949843165d6993425c925b5a0000:ℕ) >>> (8*i)) &&& 255
  | _,_ => 0
private def tree : Tree := (.node (.cut 61) (.node (.node (.node (.node (.node (.cut 13) (.node (.cut 19) (.node (.cut 7) (.cut 13)))) (.node (.node (.cut 11) (.node (.node (.node (.cut 13) (.node (.cut 7) (.node (.node (.node (.node (.cut 149) (.node (.node (.cut 13) (.node (.node (.cut 11) (.cut 7)) (.cut 59))) (.node (.cut 7) (.cut 19)))) (.cut 181)) (.cut 83)) (.cut 13)))) (.cut 7)) (.node (.cut 11) (.cut 53)))) (.node (.cut 13) (.node (.node (.cut 11) (.cut 19)) (.node (.node (.node (.node (.node (.node (.cut 59) (.node (.cut 7) (.node (.node (.node (.cut 29) (.node (.cut 29) (.node (.cut 7) (.node (.cut 29) (.node (.cut 29) (.cut 13)))))) (.node (.node (.cut 11) (.node (.node (.node (.node (.cut 13) (.cut 17)) (.cut 19)) (.cut 7)) (.node (.cut 11) (.node (.node (.cut 13) (.cut 7)) (.node (.cut 11) (.cut 53)))))) (.cut 37))) (.node (.node (.cut 11) (.node (.node (.cut 53) (.cut 7)) (.cut 17))) (.node (.cut 7) (.node (.cut 37) (.cut 19))))))) (.node (.node (.cut 11) (.cut 7)) (.node (.node (.cut 13) (.cut 7)) (.cut 17)))) (.cut 19)) (.node (.cut 7) (.cut 13))) (.node (.cut 59) (.cut 17))) (.cut 13)))))) (.node (.node (.cut 11) (.cut 19)) (.node (.node (.node (.node (.cut 13) (.cut 19)) (.node (.cut 163) (.node (.cut 7) (.node (.node (.cut 11) (.node (.node (.cut 13) (.node (.node (.node (.node (.cut 11) (.cut 83)) (.node (.cut 7) (.node (.node (.cut 11) (.cut 67)) (.cut 19)))) (.cut 7)) (.node (.node (.node (.node (.cut 179) (.node (.node (.cut 13) (.cut 7)) (.node (.cut 131) (.node (.cut 13) (.node (.cut 17) (.cut 29)))))) (.cut 37)) (.cut 7)) (.cut 13)))) (.node (.cut 7) (.cut 29)))) (.node (.node (.node (.node (.cut 67) (.node (.cut 7) (.node (.node (.cut 107) (.node (.node (.cut 11) (.node (.node (.node (.node (.node (.node (.node (.cut 11) (.node (.cut 37) (.node (.cut 11) (.cut 17)))) (.cut 61)) (.cut 7)) (.cut 19)) (.cut 13)) (.cut 7)) (.node (.cut 11) (.node (.node (.cut 173) (.cut 7)) (.node (.cut 11) (.cut 13)))))) (.node (.cut 7) (.node (.node (.cut 11) (.cut 19)) (.node (.node (.node (.node (.cut 37) (.cut 19)) (.cut 7)) (.node (.node (.cut 11) (.cut 7)) (.cut 61))) (.node (.cut 7) (.node (.node (.node (.node (.node (.node (.node (.node (.cut 67) (.cut 19)) (.node (.node (.cut 11) (.node (.node (.node (.cut 17) (.node (.cut 7) (.cut 29))) (.cut 7)) (.node (.cut 11) (.node (.cut 37) (.node (.cut 11) (.cut 59)))))) (.cut 17))) (.cut 179)) (.node (.node (.cut 11) (.cut 59)) (.cut 13))) (.cut 53)) (.cut 13)) (.cut 173)) (.node (.cut 13) (.cut 19))))))))) (.node (.cut 13) (.node (.cut 7) (.node (.node (.cut 11) (.node (.node (.node (.node (.node (.node (.node (.cut 11) (.node (.cut 7) (.node (.cut 11) (.cut 13)))) (.cut 7)) (.node (.node (.cut 139) (.cut 7)) (.node (.node (.node (.cut 11) (.node (.cut 7) (.cut 29))) (.cut 7)) (.node (.node (.node (.cut 11) (.node (.cut 7) (.node (.cut 11) (.node (.node (.node (.cut 29) (.cut 7)) (.node (.node (.cut 107) (.cut 7)) (.node (.node (.cut 13) (.cut 7)) (.cut 19)))) (.node (.cut 7) (.node (.cut 37) (.cut 19))))))) (.cut 7)) (.cut 19))))) (.node (.cut 7) (.cut 59))) (.cut 7)) (.node (.cut 149) (.cut 13))) (.node (.cut 7) (.cut 19)))) (.cut 13))))))) (.cut 7)) (.node (.node (.cut 11) (.cut 7)) (.node (.node (.node (.node (.cut 19) (.cut 163)) (.cut 59)) (.cut 7)) (.cut 101)))) (.cut 13)))))) (.node (.cut 37) (.node (.cut 7) (.node (.node (.cut 11) (.cut 139)) (.cut 61))))) (.node (.cut 173) (.node (.node (.cut 13) (.node (.node (.cut 11) (.cut 7)) (.node (.node (.node (.node (.node (.node (.cut 101) (.node (.cut 7) (.node (.node (.node (.node (.cut 13) (.node (.node (.cut 11) (.node (.node (.cut 13) (.cut 7)) (.cut 19))) (.node (.cut 7) (.cut 13)))) (.node (.node (.cut 11) (.node (.node (.node (.cut 13) (.node (.cut 7) (.node (.node (.node (.node (.node (.cut 11) (.node (.cut 179) (.node (.cut 7) (.cut 17)))) (.node (.node (.cut 13) (.cut 67)) (.node (.cut 7) (.node (.cut 13) (.cut 19))))) (.node (.node (.node (.cut 11) (.cut 7)) (.node (.cut 59) (.cut 19))) (.cut 13))) (.node (.cut 17) (.cut 37))) (.cut 13)))) (.cut 7)) (.cut 67))) (.node (.cut 7) (.node (.cut 59) (.node (.node (.node (.node (.node (.node (.node (.cut 181) (.cut 19)) (.cut 7)) (.node (.node (.cut 11) (.cut 7)) (.cut 17))) (.node (.cut 7) (.node (.node (.node (.node (.cut 61) (.node (.node (.cut 11) (.node (.node (.cut 29) (.cut 7)) (.cut 13))) (.cut 59))) (.cut 13)) (.node (.node (.cut 11) (.node (.node (.cut 29) (.cut 7)) (.cut 67))) (.cut 37))) (.node (.cut 13) (.cut 19))))) (.cut 7)) (.node (.node (.cut 11) (.cut 7)) (.node (.cut 19) (.node (.cut 61) (.cut 37))))) (.cut 13)))))) (.node (.node (.cut 11) (.node (.node (.node (.cut 67) (.node (.cut 7) (.node (.cut 13) (.cut 19)))) (.cut 7)) (.node (.cut 11) (.node (.cut 37) (.cut 19))))) (.cut 29))) (.node (.cut 37) (.cut 19))))) (.cut 7)) (.node (.cut 61) (.cut 83))) (.node (.cut 7) (.cut 13))) (.cut 7)) (.cut 13)))) (.cut 37)))))) (.node (.node (.cut 11) (.cut 53)) (.node (.cut 7) (.node (.cut 19) (.node (.cut 13) (.node (.cut 7) (.node (.node (.cut 107) (.cut 29)) (.cut 13)))))))) (.cut 19)))
private theorem table : runPrimes.all (fun q => decide (q.Prime ∧ q≠2 ∧ q≤181) && anchorOK q 179 (allowed q) (witnesses q))=true := by decide +kernel
private theorem covered : check runPrimes allowed tree [true]=true := by decide +kernel
theorem forced_next {f : ℕ→Bool} {p : ℕ→ℕ}
    (step : ∀i,p (i+1)+1=mult (f i)*p i)
    (safe : ∀q∈runPrimes,∀i,p i%q≠0)
    (ones : ∀i,i<179 → f i=false) : f 179=false := by
  by_contra ne
  have switch : f 179=true := by cases h : f 179 <;> simp_all
  apply close (p:=p) (R:=179) step (primes:=runPrimes) (good:=allowed) ?_ tree [true] ?_ covered
  · intro q hq
    have H := List.all_eq_true.mp table q hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at H
    exact ⟨H.1.1.pos,safe q hq,anchor_sound H.2 H.1.1 H.1.2.1 (safe q hq) step ones⟩
  · intro ⟨j,hj⟩
    have e : j=0 := by simpa using hj
    subst j
    simpa using switch

theorem forced_tail {f : ℕ→Bool} {p : ℕ→ℕ}
    (step : ∀i,p (i+1)+1=mult (f i)*p i)
    (safe : ∀q∈runPrimes,∀i,p i%q≠0)
    (ones : ∀i,i<179 → f i=false) : ∀i,f i=false := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases lt : i<179
    · exact ones i lt
    let d := i-179
    have z := forced_next (f:=fun j=>f (d+j)) (p:=fun j=>p (d+j))
      (fun j=>by simpa [Nat.add_assoc] using step (d+j))
      (fun q hq j=>safe q hq (d+j))
      (fun j hj=>ih (d+j) (by dsimp [d];omega))
    have hi : 179 ≤ i := by omega
    simpa [d,Nat.sub_add_cancel hi] using z

theorem forced_prime_tail (p u : ℕ→ℕ) (prime : ∀i,(p i).Prime)
    (large : ∀i,181<p i) (jumps : ∀i,u i=1 ∨ u i=5)
    (step : ∀i,p (i+1)+1=2^(u i)*p i) (ones : ∀i,i<179→u i=1) :
    ∀i,u i=1 := by
  let f (i : ℕ) := decide (u i=5)
  have hm (i : ℕ) : p (i+1)+1=mult (f i)*p i := by
    rcases jumps i with hh|hh <;> simpa [f,hh,mult] using step i
  have safe (q : ℕ) (hq : q∈runPrimes) (i : ℕ) : p i%q≠0 := by
    have H := List.all_eq_true.mp table q hq
    simp only [Bool.and_eq_true,decide_eq_true_eq] at H
    intro hz
    have div := (Nat.dvd_prime (prime i)).mp (Nat.dvd_of_mod_eq_zero hz)
    rcases div with a|a
    · exact H.1.1.ne_one a
    · have := H.1.2.2;have := large i;omega
  have tail := forced_tail hm safe (fun i hi=>by simp [f,ones i hi])
  intro i
  rcases jumps i with hh|hh
  · exact hh
  · have := tail i;simp [f,hh] at this

end OneFiveRun

/-! Finite labelled graphs tracking the two affine jumps. A rank certificate
removes every vertex outside the recurrent part of an infinite path. -/
namespace OneFiveBlock

structure Graph where
  size : ℕ
  edge : ℕ → Bool → ℕ

def Traces (g : Graph) (f : ℕ → Bool) : Prop :=
  ∃ x : ℕ→ℕ, ∃ N, ∀i, N ≤ i → x i<g.size ∧ g.edge (x i) (f i)=x (i+1)

def initial : Graph := ⟨1,fun _ _ => 0⟩
theorem initial_trace (f : ℕ→Bool) : Traces initial f :=
  ⟨fun _ => 0,0,fun _ _ => ⟨by change 0<1;decide,rfl⟩⟩

def multiplier (b : Bool) : ℕ := if b then 32 else 2
def nextMod (m r : ℕ) (b : Bool) := (multiplier b*r+(m-1))%m

def lift (g : Graph) (m : ℕ) : Graph :=
  ⟨g.size*m,fun v b =>
    let r := v%m
    let w := g.edge (v/m) b
    let t := nextMod m r b
    if r=0 ∨ t=0 ∨ g.size ≤ w then g.size*m else w*m+t⟩

theorem lift_trace {g : Graph} {f : ℕ→Bool} {p : ℕ→ℕ} {m : ℕ}
    (old : Traces g f) (mp : 0<m) (safe : ∀i,p i%m≠0)
    (step : ∀i,p (i+1)+1=multiplier (f i)*p i) : Traces (lift g m) f := by
  obtain ⟨x,N,hx⟩ := old
  let v (i : ℕ) := x i*m+p i%m
  refine ⟨v,N,?_⟩
  intro i hi
  have cur := hx i hi
  have later := hx (i+1) (by omega)
  have rem := Nat.mod_lt (p i) mp
  have nxt : nextMod m (p i%m) (f i)=p (i+1)%m := by
    have eq : multiplier (f i)*p i+(m-1)=p (i+1)+m := by have := step i;omega
    have congr := ((Nat.ModEq.refl (multiplier (f i))).mul (Nat.mod_modEq (p i) m)).add_right (m-1)
    change _ = _ at congr
    unfold nextMod
    rw [congr,eq,Nat.add_mod_right]
  have vdiv : v i/m=x i := by
    dsimp [v];rw [Nat.mul_comm (x i) m,Nat.mul_add_div mp, Nat.div_eq_of_lt rem,add_zero]
  have vmod : v i%m=p i%m := by simp [v,Nat.mul_comm (x i) m]
  have first : v i<g.size*m := by
    have hi' := Nat.mul_le_mul_right m (show x i+1 ≤ g.size by omega)
    rw [Nat.add_mul,one_mul] at hi'
    dsimp [v];omega
  refine ⟨first,?_⟩
  change (if v i%m=0 ∨ nextMod m (v i%m) (f i)=0 ∨ g.size ≤ g.edge (v i/m) (f i)
    then g.size*m else g.edge (v i/m) (f i)*m+nextMod m (v i%m) (f i))=_
  rw [vmod,vdiv,nxt,cur.2,if_neg (by have := safe i;have := safe (i+1);omega)]

def rank (g : Graph) (mid code : ℕ) := if code<g.size then mid else code-g.size

def checkEdge (g h : Graph) (tag : ℕ→ℕ) (mid x : ℕ) (b : Bool) : Bool :=
  let y := g.edge x b
  decide (g.size ≤ y ∨ rank h mid (tag y)<rank h mid (tag x) ∨
    (tag x<h.size ∧ tag y<h.size ∧ h.edge (tag x) b=tag y))

def check (g h : Graph) (tag : ℕ→ℕ) (mid : ℕ) : Bool :=
  (List.range g.size).all fun x => checkEdge g h tag mid x false && checkEdge g h tag mid x true

theorem compress {g h : Graph} {f : ℕ→Bool} {tag : ℕ→ℕ} {mid : ℕ}
    (cert : check g h tag mid=true) (old : Traces g f) : Traces h f := by
  classical
  obtain ⟨x,N,hx⟩ := old
  have edges (i : ℕ) (hi : N ≤ i) :
      rank h mid (tag (x (i+1))) < rank h mid (tag (x i)) ∨
        tag (x i)<h.size ∧ tag (x (i+1))<h.size ∧ h.edge (tag (x i)) (f i)=tag (x (i+1)) := by
    have ab := List.all_eq_true.mp cert _ (List.mem_range.mpr (hx i hi).1)
    simp only [Bool.and_eq_true] at ab
    obtain ⟨a,b⟩ := ab
    have ck : checkEdge g h tag mid (x i) (f i)=true := by cases f i <;> assumption
    unfold checkEdge at ck
    rw [decide_eq_true_eq,(hx i hi).2] at ck
    exact ck.resolve_left (by have := (hx (i+1) (by omega)).1;omega)
  have ex : ∃r,∃i,N ≤ i ∧ rank h mid (tag (x i))=r := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨k,nk,hk⟩ := Nat.find_spec ex
  have mins (i : ℕ) (hi : N ≤ i) : Nat.find ex  ≤  rank h mid (tag (x i)) :=
    Nat.find_min' ex ⟨i,hi,rfl⟩
  have fixed (i : ℕ) (hi : k ≤ i) : rank h mid (tag (x i))=Nat.find ex := by
    induction i, hi using Nat.le_induction with
    | base => exact hk
    | succ i hi ih =>
      rcases edges i (by omega) with lt|keep
      · have := mins (i+1) (by omega);omega
      · rw [rank,if_pos keep.2.1]
        rwa [rank,if_pos keep.1] at ih
  refine ⟨fun i => tag (x i), k,fun i hi => ?_⟩
  have keep := (edges i (by omega)).resolve_left (by rw [fixed i hi,fixed (i+1) (by omega)];omega)
  exact ⟨keep.1,keep.2.2⟩

def deterministic (g : Graph) : Bool :=
  (List.range g.size).all fun x => decide (g.size  ≤  g.edge x false ∨ g.size  ≤  g.edge x true)

theorem trace_periodic {g : Graph} {f : ℕ→Bool} (det : deterministic g=true) (tr : Traces g f) :
    ∃N T, 0<T ∧ ∀i,f (N+i+T)=f (N+i) := by
  obtain ⟨x,N,hx⟩ := tr
  have nogap (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (eq : x i=x j) : f i=f j := by
    have d := of_decide_eq_true (List.all_eq_true.mp det _ (List.mem_range.mpr (hx i hi).1))
    have ai := (hx i hi).2
    have aj := (hx j hj).2
    have ci := (hx (i+1) (by omega)).1
    have cj := (hx (j+1) (by omega)).1
    rw [←eq] at aj
    cases h : f i <;> cases k : f j <;> simp_all
    all_goals omega
  let v (i : Fin (g.size+1)) : Fin g.size := ⟨x (N+i.val),(hx _ (by omega)).1⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt v (by simp)
  have eqv : x (N+i.val)=x (N+j.val) := congrArg Fin.val eq
  have ds : i.val≠j.val := fun h => ne (Fin.ext h)
  have finish (a b : ℕ) (ab : a<b) (e0 : x (N+a)=x (N+b)) :
      ∃M T,0<T ∧ ∀k,f (M+k+T)=f (M+k) := by
    have same (k : ℕ) : x (N+a+k)=x (N+b+k) := by
      induction k with
      | zero => simpa using e0
      | succ k ih =>
        have z := nogap _ _ (by omega) (by omega) ih
        rw [←Nat.add_assoc,←Nat.add_assoc,←(hx (N+a+k) (by omega)).2,←(hx (N+b+k) (by omega)).2,ih,z]
    refine ⟨N+a,b-a,by omega,fun k => ?_⟩
    rw [show N+a+k+(b-a)=N+b+k by omega]
    exact (nogap _ _ (by omega) (by omega) (same k)).symm
  rcases lt_or_gt_of_ne ds with h|h
  · exact finish i.val j.val h eqv
  · exact finish j.val i.val h eqv.symm


def span (g h : Graph) (tag : ℕ→ℕ) (mid lo hi : ℕ) : Prop :=
  ∀x, lo ≤ x → x<hi → (checkEdge g h tag mid x false && checkEdge g h tag mid x true) = true

def window (g h : Graph) (tag : ℕ→ℕ) (mid lo len : ℕ) : Bool :=
  (List.range len).all fun i => checkEdge g h tag mid (lo+i) false && checkEdge g h tag mid (lo+i) true

theorem window_sound {g h tag mid lo len} (w : window g h tag mid lo len=true) :
    span g h tag mid lo (lo+len) := by
  intro x hx hy
  have y := List.all_eq_true.mp w (x-lo) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hx] using y

theorem join {g h tag mid lo k hi} (l : span g h tag mid lo k) (r : span g h tag mid k hi) :
    span g h tag mid lo hi := by
  intro x hx hy
  by_cases small : x<k
  · exact l x hx small
  · exact r x (by omega) hy

theorem span_check {g h tag mid} (ok : span g h tag mid 0 g.size) : check g h tag mid=true :=
  List.all_eq_true.mpr (fun x hx => ok x (Nat.zero_le _) (List.mem_range.mp hx))


private def prefixGraph : Graph := ⟨4,fun x b => match x,b with
  | 0,false => 1 | 0,true => 0 | 1,false => 2 | 1,true => 0
  | 2,false => 2 | 2,true => 3 | 3,false => 1 | _,_ => 4⟩

private def recent (a b c : Bool) : ℕ :=
  if !c then (if !b then 2 else 1) else (if !a && !b then 3 else 0)

private theorem prefix_succ (a b c d : Bool)
    (no : ¬(a=false ∧ b=false ∧ c=true ∧ d=true)) :
    prefixGraph.edge (recent a b c) d=recent b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [prefixGraph,recent]

private theorem prefix_trace (f : ℕ→Bool)
    (missing : ∀i,¬(f i=false ∧ f (i+1)=false ∧ f (i+2)=true ∧ f (i+3)=true)) :
    Traces prefixGraph f := by
  let x i := recent (f (i-3)) (f (i-2)) (f (i-1))
  refine ⟨x,3,fun i hi => ⟨?_,?_⟩⟩
  · dsimp [x,prefixGraph,recent]
    split <;> split <;> decide
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
    convert prefix_succ (f k) (f (k+1)) (f (k+2)) (f (k+3)) (missing k) using 1 <;>
      simp [x,Nat.add_comm,Nat.add_left_comm]

end OneFiveBlock



/-! A five-prime obstruction to aperiodic unary paths with exponent steps
1 and 5 avoiding the block 1,1,5,5. Rank arrays witness finite descent for each projected graph.
The finite readback checks both labels independently at every vertex. -/
namespace OneFiveBlock
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def graphOf (size : ℕ) (entries : ℕ → ℕ) : Graph :=
  ⟨size,fun x b => entries (2*x+b.toNat)⟩

private def tags1 (i : ℕ) : ℕ := ((0x931cb8c1d2545283ba468c0a4748620c40e:ℕ) >>> (5*i)) &&& 31

private def edges1 (i : ℕ) : ℕ := ((0xd5d6c8dad9b738d917350d2614:ℕ) >>> (4*i)) &&& 15

private def graph1 : Graph := graphOf 13 edges1

private theorem checked1 : check (lift prefixGraph 7) graph1 tags1 2=true := by decide +kernel

private def tags2 (i : ℕ) : ℕ := ((0x196d57bf66dd6c38ead9cb529d2b34684fc73ace59b9314cb98e5ca93672c8c91ecc6c7762c4b396d648766163837a059caff23e7af31bb74e6ce57191bb66ad19b263672dac8c2caf5cb6f2cb3955e454a54274c95259ca8d121407cf1d386ecd93464c172c54a132567291203c70d182c509b3944070c142030404059:ℕ) >>> (7*i)) &&& 127

private def edges2 (i : ℕ) : ℕ := ((0xb0bac30b0b2c36b0d2c32b0e2c37b0d6c31ab62b58b10abc1b102c4cb12ac4db12ec49b116c48b11ac449cf67baa1628bfa4f29bba8e4dd83b60f583f6104343091414702c45b122c47b11ac4412f45ba19606bf1cf87bc20ec8b93760e2e3b60f583f6103042bd12d46b0058036015807602580b603580f6045824d89b428c8ad82ce0bb730d4cb334c44a9149c5a519606ab1ca87a820988a4:ℕ) >>> (7*i)) &&& 127

private def graph2 : Graph := graphOf 88 edges2

private theorem checked2 : check (lift graph1 11) graph2 tags2 8=true := by decide +kernel

private def tags3 (i : ℕ) : ℕ := ((0x8cc861f1387446850d89432170a88c66471c89c7623228a44a2b168dc4637188d44e2f118cc5225158b4262327844b63d2588c4a4518904a657118ec1e47288bc46492c934aa3f2188d0e0d05a041223179dc0e05018044638ff914723511894ea311e8f482231a7f482471888c4a4f2192c723d118abf6371689c46251a8a4622f1988c6df8fb8ec5e231990c6e3f1d7d4463511893e631178a45a37138cc56232388c4a391e8bc522d1d89c922b118a45a43138cc464f1a894823f1888d0e2d1b7c3dded1c7abd23d3f79c4637188d44e2f118cc5225158b3ca23138fc563d2588c4a3b188bc522d118e3c63af0a04462eef773b63eec88c4e33158e46a231275c622f148b446451a9444e41118bc52251b90c66231b8c46a271788c6629128ac59d51194c86311391446371489456391a88c5a4d138cc5623208fc4a3d188bc462d1b89c662b118d47624e98c45e231b8c46a271788c6629128ac59d1118d46a4ae77347a3d2072c9dc92988d0e6b4271d0231419c485c4e19f44627118947e331d9249a4322704a223266fc7dbcdd8fc75b92390b6e77119036a3cd96c35e82d66ab51a73c88c95a54268cd241416833d9ccd9ec4686cca14bd972aa0cc25d3165326234388c6e72c88bc863b1b8ec663f1194446332663c823f249146e2f1d88c8e232690b1a2f2c8fc7651249544637118a4658b138d45e2b1689462232d91c7256c492c8a53278f45a41119045a431e9c4624f1c8d48e3f2588d0e2d429d30d84c1602fd7cbd5e44645188d481771a5d47a391c8b2e6232990c62272288c6e29128ac7235118b49a27198ac46411f8947a311788c7a83185c48222b75b4496ab459c462d1b89c662b118d47624b28c45e231b8c46a271788c6629128ac596311a1c6a84b057c795cada04b5593f88d0e834255aaa30a95450270a79fc468711a12994b1d5228e8122514fe2343a0d0942a08fa7d3d40912767f11a1d0685254e44e6c9ba04e5353f88d0e83429f4ce78999ed0270989fc468741a125d2d204acea81384a4fe2343a0d09269295245214098a3e7f11a1c46368e46c5e431d8dc76331f88d0e428c45a2913424421d0c859cc4651118cc9909208fc92451b8bc76232388c9a42838bcb23f1d9449255118dc4629194144e35178ac5a251888cb6471c95a064b2294c9e3d1690446411690c79011893c7235238fc9623438b1fe827e3ed0a707c3d9e8f3119146235203c46a851e8e4722c7788d0e232ba09da75423a9d27a7339446871190d04e33aa14fce13e9ad02234388cda826f9d508dc6d9e9b0d711a1c462941354ea8469344f4ce6688d0e2320a099675423218e7a6230c4687118f504c13aa148cbf3d894d2234388c66825e9d50a785d9e970b711a1c464d412d4ee84599c4f4b05788d0e231fa095a75422a9527a532944686519d9409e4ea14fa404d94932234325cf094492450a7d279cc7c8f11a191a76452210e853e21106693d88d0e233b9a90227429f47c7f1292446863e9d8f4783ba14fa423a8f0e623431c4ec6e361ad0a7d211a4706711a18ca7631180be853e9b8ba2e2d88d0e733ba08b26d429fc885724a0446862a9d8a45027a14fa58268e89623431208e82228f508433c104e68111a187e6f410f496841d9e072754088d0c361aa086631420c4f27739a044687110bd042d1da14ce79229cd0223430a85282138fd08253c08ce68111a18401f410744e840d9e032734088d0c160aa08266b42044f00f39a04468734035040b20a14fe7b3e9cd0223430200e820295508033c004e68111:ℕ) >>> (9*i)) &&& 511

private def edges3 (i : ℕ) : ℕ := ((0x882de20b4882e220b6882d620b3882c620c68831220c38830620bd8830a20c0882fa20bc8832220c78831620bb882ea20b984c421510874421710864421f1086c4220e8883de20f4883e220f6883d620f3883e620f2883ae20ea7d44220e07dc41f9108833e20d07eb39fd108839a20e58839220e77fc4220dd8044208db80c4204de82c4206dc8344220d88835620d98835e20d683b5220cb8832a111088324f110404410310414410710454410b1045c410d10464410f10883a5111046c411d10883a220ee883c620f0883be20ed883b220eb883a84b1014380531013440551016b3c60cd18b485cd11933867101b4406f101a44071101cb9478e41ec4074e71f44080e11fb8e20e222b7c8d1023b5492d32536896d4264409eca283309b1028c40ef103c440fab73cc40fcb43d440f6b83fc40f8b6882d5011040c41051041c41091044c41151042c41191043c4220b2444411b10882c4051000440071002440031002c400d1004c400f10054401710044401d10064401f10084401b1009c4023100a4402b10094402d100bc4033100d44037100c4403d100e4403f100ec40451010440471012440431088318a5102b440a7102a440ab1088310af102d440b1102cc4220c32dafcbcbd2e44220c22eb00c1102fc4220c830c40cb1031440c7103244220c733440d51033c40d11034c4220c535c40df1036440db1037440e3103844220bb39440ed1039c40e9103aae620a513a9050a21329a20a388270589a15c42209b882585e95182505c971ac406d10882bc76ae1e2b074b0882b620aa882a480a71faae20a888280869f2227482a121278909924a622092272449e8f26a4e2090:ℕ) >>> (9*i)) &&& 511

private def graph3 : Graph := graphOf 272 edges3

private theorem part3_0 : span (lift graph2 13) graph3 tags3 34 0 64 := window_sound (len:=64) (by decide +kernel)
private theorem part3_64 : span (lift graph2 13) graph3 tags3 34 64 128 := window_sound (len:=64) (by decide +kernel)
private theorem part3_128 : span (lift graph2 13) graph3 tags3 34 128 192 := window_sound (len:=64) (by decide +kernel)
private theorem part3_192 : span (lift graph2 13) graph3 tags3 34 192 256 := window_sound (len:=64) (by decide +kernel)
private theorem part3_256 : span (lift graph2 13) graph3 tags3 34 256 320 := window_sound (len:=64) (by decide +kernel)
private theorem part3_320 : span (lift graph2 13) graph3 tags3 34 320 384 := window_sound (len:=64) (by decide +kernel)
private theorem part3_384 : span (lift graph2 13) graph3 tags3 34 384 448 := window_sound (len:=64) (by decide +kernel)
private theorem part3_448 : span (lift graph2 13) graph3 tags3 34 448 512 := window_sound (len:=64) (by decide +kernel)
private theorem part3_512 : span (lift graph2 13) graph3 tags3 34 512 576 := window_sound (len:=64) (by decide +kernel)
private theorem part3_576 : span (lift graph2 13) graph3 tags3 34 576 640 := window_sound (len:=64) (by decide +kernel)
private theorem part3_640 : span (lift graph2 13) graph3 tags3 34 640 704 := window_sound (len:=64) (by decide +kernel)
private theorem part3_704 : span (lift graph2 13) graph3 tags3 34 704 768 := window_sound (len:=64) (by decide +kernel)
private theorem part3_768 : span (lift graph2 13) graph3 tags3 34 768 832 := window_sound (len:=64) (by decide +kernel)
private theorem part3_832 : span (lift graph2 13) graph3 tags3 34 832 896 := window_sound (len:=64) (by decide +kernel)
private theorem part3_896 : span (lift graph2 13) graph3 tags3 34 896 960 := window_sound (len:=64) (by decide +kernel)
private theorem part3_960 : span (lift graph2 13) graph3 tags3 34 960 1024 := window_sound (len:=64) (by decide +kernel)
private theorem part3_1024 : span (lift graph2 13) graph3 tags3 34 1024 1088 := window_sound (len:=64) (by decide +kernel)
private theorem part3_1088 : span (lift graph2 13) graph3 tags3 34 1088 1144 := window_sound (len:=56) (by decide +kernel)
private theorem checked3 : check (lift graph2 13) graph3 tags3 34=true := span_check (join (join (join (join (join part3_0 part3_64) (join part3_128 part3_192)) (join (join part3_256 part3_320) (join part3_384 part3_448))) (join (join (join part3_512 part3_576) (join part3_640 part3_704)) (join (join part3_768 part3_832) (join part3_896 part3_960)))) (join part3_1024 part3_1088))

private def tags4 (i : ℕ) : ℕ := ((0x8fa3d936338ea399262f8da35916308ca31906518be3e8f64d8ce3a8e6498be368d6458c2328c6419462f8fa3d936338ea399262f8da35916308ca31906518be3e8f64d8ce3a8e6498be368d6458c2328c6419462f8fa3d936338ea399262f8da35916308ca31906518be3e8f64d8ce3a8e6498be368d6458c2328c6419462f8d62d8d283a0a578ce2f8b26e8ae308aa318ca858be34986808c2328c66f8be769f274a126a8ce678d62f8d261a0a308ca319be2f9fe7e9d2849da339d2358be369ca828c2348e26f8be7f9fa74a127691e7593e2f8da76a06308ca319f22f9c23e9ee4d8fa3a8ea498be389f281a0e378ce808be748d27b8c2368c6328e62f8ca318d6308d2388f22f8ce378ee3f90e4792e4f8be368e6458c2348e24f8be4790e3f9364391e4b93e2fa1a7aa02308ca318da2f8ea349ee38982339be378be348f2808c2348e23c8be298e27fa122891e4b93e2f8d27aa02308ca31a062f9da7c9fe849aa339ce358be34986808c2328c66f8be789f674a126f8ce748d62f8d273a0a308ca319be2f9fe7e9d2849da339d6358be34986808c2328c6738be789f675a12738ce628d62fa1a749fa30a06318ca2f8da359f63489e26896338be3589234a0e819c6338be239a27d8c2228c632a162fa1a328c66f8c258a12218be338821f87a34a0e358be528ca318da308ea348fa2f90a3391a3792a3b93a2f94a328c6368c23a8d23e8be428ce468de4a8ee4e8be528ca318da308ea348fa2f90a3391a3792a3b93a2f94a328c6368c23a8d23e8be428ce468de4a8ee4e8be528ca318da308ea348fa2f90a3391a3792a3b93a2f94a328c6368c23a8d23e8be428ce468de4a8ee4e8be35876348721b86a338be19862178c2168c6328562f8ca318d6308d2388f22f8ce378ee3f90e4792e4f8be328c6358c2348e23c8be338de3b8fe4391e4b93e2f8ca318d6308d2388f22f8ce378ee3f90e4792e4f8be328c6358c2348e23c8be338de3b8fe4391e4b93e2f8ca318d6308d2388f22f8ce378ee3f90e4792e4f8be328c6358c2348e23c8be338de3b8fe4391e4b93e2f8ca31a163085213a122f8ce70966128d2118d6368be358423483e0e836338be0c82e0a8c2098c6328222fa1a07a16349ca358da2f8ca3181a309e6059fe378be358123480e02806338be007fdfe8c1fd8c6327f22fa1a328c6698c272a11fb8be337ea7e7e634a0a358be868c6328c2719ea348be359fe339de76a0683a0a2f8d1f88d6368c2328c6758bdf77da7e8de33a0a7f8be368d2859fa308ca3198a2f98e749da799d233a062f8ce638d6368d2728e62f8ca318f6308de7da0a838be337d63792a3b93a3f8be328c5f48c23b8fe82a0e2f8de46a167f9fa4ea12748da769de75a027090a838be368d2859fa308ca3198a2f9d6709d6799c233a062f8ce728d6368d277a122f8ca319ee30a0278a0a838be368c6328c1f38e2848bdf28de33a01f1a0a34a022fa1a318ca309d67a8d22f8d67f8ce7899281a0e828be328c6858c1f07be848be339aa747ba34a06358da2f8da34a167d8c2328c67b8be749ae809de828ce818be339da358da34996848be328c67b8c2809e682a0e2f94248a16398c2398c63d8be4c7b6807b23d8d6818be868ca328d66c9e2849f6359fa379f275a0683a0a2f8e2348e6358c2328c67b8be709867c8ee378ce818be507ae857aa347a6358ea329324490248a0683a062f92a3b93a3f8c2328c6778be3b8fe7c9c67d8ce828be867a2858e2758e6368ca32931e78f26b79a828de2f94248a167f8c2398c6738be769de75a02708d6838be339b6858da389da848be338da799fa7f9f682a0e2f93e318ca30902728d22f8f2408ce7e8f27da0a838be868c6328c1e5792368be498ea3a8fa4da063ea0a2f8ea318ca3098a3c8d22f8d6368ce7c9c67d8e2828be868d6368ce45926848bde3789e18ee4d90682a0a2fa1a76a167f9fa6ca12629a2759de75a0270a0a838be339b6358da349aa848be328c6798c27f9e282a0e2fa1a318ca309b2788d22f8d67e8ce779a681a0e828be368d2859f6308ca3198a2f9a26b9d6779c233a062f8d5e08d1df779dd8ce2f771db76a30766318c9d88be3575e3375a797567fa0e2f752318ca309c9d38d22f8d5d28cdd1981d09fe838bdcf8c6328c27373a348be35736337326072e7fa0e2f72a318ca30999c98d22f8d5c88cdc79c9c6a06838bdc58c6328c274712348be3570e3370a6070681a0e2f702318ca309cdbf8d22f949be8d5bd9c5bca06838bdbb8ce468de746ea4e8be528ca318da308ea348fa2f90a3391a3792a3b93a2f8d66f8d63d9d67aa024c8be3d8c6398c2399ee488be5291a3590a388fa449322f90a3391a3792a4e93a2f94a368d63d8d23c9124c8be428ce468de4a9024e8be3a8e6858ce799ea7f8de2f97e318ca309ba358da2fa1a738de336e67aa022f6e2358da308ca316de388be866da338de3b9fa7fa0e2f6d63391a3792a3b93a2f8d5b48cdb3981b29fe838bdb18c6328c2616c2348be368d6858d2739f27d8ce2f6be806ba306b6318ca2f8d5ac8d2676ae748ce2fa05aa9f2309c2318ca848be368d63d8d23c9124c8be328c6398c238902489422f8da358f6348f2449322f8ca318e6308e240922508be368d63d8d23c9124c8be328c6398c238902489422f8da358f6348f2449322f8ca318e6308e240922508be368d63d8d23c9124c8be328c6398c238902489422f8da358f6348f2449322f8ca318e6308e240922508be869fe858d25a8d6368be328c5a98c2719a5a88de2f8d5a78d26d699a58ce2f691a368a3095a318ca848be868ce859de75a0283a0a2f8ce719da7c9fe7ea122fa1a7fa166b9e281a0e828d6808ce639da769c6848be869b6369ce7aa0283a0a2fa02318de309ee798e22fa1a72a167b9ea37a0e828be818c6768c27f9fa848be368d285686308ca31a0a2fa01a067d9e67633a122fa1a68a16779d680a0e828ca358f63e8de7f9fa848be869fe859a678a0683a0a77a026d98e769da71a122fa1a6da167b9ea80a0e829ba819de378de7f9fa848be86906859ee7aa0283a0a32a06739c6419fe7ea122f8de46a159c66e4ea0e828da80669996619790a848be868da859de7591683a0a2f8ca31916309fe7ea122fa1a7fa16699e281a0e828be808c64a8c2769c6528be869b6399ce42a0283a0a2fa02319b2309ee79a122fa1a72a167b8ee3ba0e828be328c6718c27f9fa848be368d28565a308ca31a0a2fa01956519364a33a122fa1a33a16359ea38a0e829a6378ce769f27f9fa848be869fe859c678a0683a0a35a023398e769de75a122fa1a6d8de759ea80a0e828be808c6378c27b9e6848be868ea859ee7aa0283a0a33a06739c6349fe7ea122f8da34a15918c2328c6828be806418f6398d8ce848be869fe859a678a0683a0a47a024f9d6779da71a122fa1a748ea7b9ea80a0e82992819ce328ca359fa848be388f2408cd8c8f2838bd8b92e4f8c2328c640a122fa1a7fa16759f281a0e829ce809e26c8e27b9e6848be509228562a308e631a0a2fa01896218761a35a122fa1a68a1677902808e6828f2408ce788f27f9fa848be869fe4f9ae78a0683a0a49a023a9d2779da71a122fa1a7fa16739f281a0e829de8099a328ca7b9ea848be869fe8561584a0683a0983a0182605805fd7ea122fa1a338da359d634a0e828be328c6768c27f8fe3f8be869fe859a678a0683a0a35a023398e769da71a122fa1a72a16739ea80a0e829ba809ae3a8ca7b9e6848be868ea859ee7aa0283a0a2fa06319c6309fe46a122f8da34a157d8c2328c6828be805f17b5e9798ce848be868ca319f2309ed789ca2f8cd77a127f8d1768d62f8d5758cd745cd725c5708bd6f8c6328c16e5b6348be4f92e4d90e3f8ee498ce368f2458d2328d6419462f93e4b91e7f9ea798e2748be3c8e2348c26e8f2348be4f5b24d5ad6a5a56859e3659a458d232595649462f8e6328c6368c2738d25c8be6b8ce37a056358a388be3e9e24d9b23a9de498ea368da458ca3258560a162f8ce368d55f8d2759b55e8be328c6838c23897a398be4f92e4d90e4d8f6498de36906458d232916419462f8fa3d936338ea399262f8da35916308ca31906518be35576335715b569595622f55e318ca30559558d22f8d5548cd53549515414f8bd4e8c6328c14d532348be3552e33529495214751a2f516318ca30511438d22f8d5428cd415013f4f93d8bd3c8c6328c13b4ea348be354e6334e1374d9354d22f4ce318ca304c9318d22f8e5308e26c976748de338bd2fa0a348c2358c6328be524ba354b52c4ad2a4a62f4a23391a3749d2693a2f94a328c6368c23a8d23e8be428ce468de4a8ee4e8be528da358f6348f2449322f90a3391a3792a4093a2f8ea39a123349676492378be6b8c6328c2778d6368be8696e378cd239c9228be808d6368c2328c66a8e22fa1a738ce378ee789b6798be7e8ce468de4a8ee4e8be35486334811f4791d4722f46e318ca30469198d22f8d6718d11845e7a8ce2f9fa7ba0e3045a318ca858be864568445113449114422f43e828d2364390da162fa1a73a127d8c2328c67c8be81a0e828f2488ce858be869ba849d6768d6709f22f9f682a0a749ee6da162fa1a65a126b8c2788de7a8be78a0a83a06738d6858be869e2849e67e9fa6b9de2fa06348da35a0271a162fa190ca110b42909421078bd06a0a3b92905412508be869ba849de769f2759fa2f9f682a0e819ee7aa162fa1903a1102405003fcfe8bcfda0a388d8fc3ee858be869ce849f6338ea399f22fa0683a0a3ca0275a162fa1a70a12779da7c8fe7c8be7da0a829be7b9e6858be86996849ce309e2379ea2f9e682a0e819de35a162fa1a78a127d9fe7e9ae7c8be81926458d6809e6858be863ea843e4f83dcf63d62f3d282942483ccf2a162fa1a73a127d8c2438d27c8be81a0e8290e809d6858be868e6849f6308e6709f22fa0683a0a6fa0279a162fa1a65a126b8c2789e67a8be78a0a83a06739be858be86902849e67e9fa6b9de2fa0637a0a6aa0271a162fa18f1a10f03bcee3b4ec8bceba0a348d8ea3a6858be869e2849f6308ca319f22fa06838e674a0233a162fa1a70a12759da7b8e27c8be7da0a829be7b9a2858be86996849b6309e2379ea2f9e282a0e819ce35a162fa1a78a12799fa7e9ae778be818d6828d6809ce858be533a24b39ce6394e438e2f38a318ca30384e0a162fa1a6ea12339da7b9ca7c8be7d8c6328c27b9a2858be8637e84378dd370db36a2f36682a0e81360d7a162fa1a76a12759ea7b9e67e8be7da0a83a067c9a2858be869da849b6309e64b9ea2f9e282a0e819ce3ca162fa1a7aa12799fa7f9f6428be8190a829aa809ce858be8635a4d354d434cd23462f3424d8fa3e33ccea162fa1a34a127d8c23499a7c8be37a0e829da809d6858be869de849ae309e6499ea2f9e282a0e819ce51a162fa1a7aa12799fa7f9f6788be818c6328c2809c6858be8633684330cb328c93222f31e828d236318c5a162fa1a73a127d8c2328c63d8be818d23d9d2808ce858be869ba849d6769ee389122f9f682a0a6f9ee68a162f9524ca126b8c2328c67a8be78a0a83a06738ce858be869e2849e67e8e2709de2fa063491e38a0271a162f8d281a0e308ca313122f30cc230684302339fe358be86a0648a0a788e67a9e62f9ca398d6309c67fa162fa18bf8d4be2f4bc2ecba8bcb98de838c0b82de858be869d2849e67b8ce6c9362f8d282a0e308ca31a162fa1a7ca0e7e9167c9da6f8be699c2838c2399de858be86a063ea0a3e8ce7e9d22f8d2758d6308ca31a162f8d281a0e308ca312da2f2d4b42ce842ca339fe358be86a0633a0a79a027a9ee2f9ca318ca309fa7fa162fa18b18fcb02bcae2b4ac8bcab8fe4e8c0aa2a64e8be869d2849e67b9ea6c9e22f94a82a0e3092a31a162fa1a81a0e389f6359fa358be769de848c2678c6858be36a06838c2348e0a88bca7298a5a10a491e7f93e2fa1a81a0e8290e809ea7b8de749ae4d90e7e9fe858be8628e84288a12809f27a8027682a0e362709ba162fa1a74a12799ee7a9ba778be3da0a838c24c8c6858be328c6358c2348e23c8be338de3b8fe4391e4b93e2fa1a7da127e9fe7c9da7791e69a0a8390e7a9ee858be8626a332649825c962562f252318ca3024c929322fa1a7c8ce7e9f67c8d26f8be698c6328c2739de858be34a06838c2328c4918bc9023c8ea108d8ce7f8d62fa1a81a0e829e27f9ea798be748da368c26c9fe858be862323522c8a2248821e2f21a37a0e3021484a162fa1a74a12799ee799ba668be36a0a838c2388c6858be869f2839fa7d9f2769c62f9a670a0e308e677a162fa1a818ea829f6339fa798be349d6848c2328c6858be34a06838c2328c4838bc8220480a107f8ce7f8d62fa1a81a0e829e27f9ea418be729ae388c26c9fe858be861fa511f47c1ec7a1e62f1e249a0e301dc76a162fa1a74a12799ee799b2668be70a0a838c27a8c6858be86a0683a0a7d8ea7e8ea2f9ea70a12309c631a162fa1a81a0e829f6449fa748be76912848c2358c6858be34a06838c2328c4758bc741cc72a10718ce7f8d62fa1a8191a829f67f9fa798be7a8da4a8c26ca02858be861c2391bc6e1b46c1ae2f1aa37a0e301a468a162fa1a78a127a9ee799d2668be36a0a838c2388c6858be869f2839fa7d9f6789c62f9ea70a0e3090277a162fa1a81a0e829f63b9fa748be768f6848c23a8d2858be5119e3c198651906318a2f1864ba0e301805fa162fa1a7ca127e9fe7d9e26f8be7ba0a838c2769de858be34a06838c2328c45e8bc5d1705ba105a8ce7f8d62fa1a818de829e27f9ea798be728da358c26c9fe858be861663516057158551522f14e37a0e3014851a162fa1a74a12799ee799b2668be36a0a838c2388c6858be869f2839fa7d8da769be2f9ba75a0e309c677a162fa1a81a0e829f67f9fa749ee769d6849c2328ca858be869e6848c2328c6728be809aa82a0e8192e7794e2fa1a43a123799e7a9ea759ba74a0683a066d9f2858be861428413c4e1344c12e3512a33a0e8112448a162fa1a76a126f9c2379fe7d8de7891a838ce77a02858be868f2848c2328c67f8be739f23ca0e339ca80a162fa1a79a1248942789ca2fa026aa0a83a06769de858be8611e84118451104310a3d1063d9324c1003fa162fa1a77a127c9c27e9fe7d8be788c6838c279a02858be3b9ee84996748ce7f8be759f281a0e828ce36a162f94279a124a8ee789ca2fa026ca0a83a06759de858be869f6849e2679ea7b9e6809d282a0e819d67ca162fa183ea103d0f03b0e839a0038a0a83a04370da858be86906849f2729fa7f9f6699e281a0e419e680a162fa1a7ba127199e7a9ea758be328c6838c26d9f2858be860d6840d0330c8310c22f0be3192a300b82d94a2fa1a79a12368d2779ca2fa026ca0a83a06649de858be869ee848de679ea7a9d66e9d281a0e819be7ca162fa182ca102b0a8290a0278d4268ce83a0425092858be869da849aa729f67f9f6349e281a0e349de80a162fa1a7ba12308ca319fe2f9ce7c8e283a0a77a02858be869e6849e26e9de728be809aa82a0e8199277a162fa1a7ba126f9e2389fe2f9ba7ca0683a0a38a02858be8608e84088210801f07a470764fa0e810701ba162fa1a76a126a9c27d9fe7d9a678a06838da3fa02858be869ee848ce7490a7f8be429f281a0e829ca80a162fa1a79a12368d2779da2fa0272a0a83a06649e2858be869ee848fa789ee7a9d66e9da81a0e819be7ca162fa181aa101906017058158d4148de83a041304a858be869ee849aa789f67f9fa349f244a0e489de80a162fa1a7ba12389d2399fe328ee7ca0683a0a72a02858be869f6849d2799ee7a9d6809da82a0e819b67ca162fa181193c1003c0e0340c9240b8ea83a040a026858be869e6848da349de728be809aa82a0e8199277a162fa1a7ba126f9b2349ea759ce74a0683a066d9f2858be860228401c060140400e3500a33a0e8100400a162fa1a76a126a9c27d9fe7d8d2788d6838ce77a02858be869ee848c2328c6478be3b9f281a0e829ca80a162f:ℕ) >>> (10*i)) &&& 1023

private def edges4 (i : ℕ) : ℕ := ((0x8b9a68b9a78b9a58b9a38b9b68b9b58b9af8b9ae8b9ad8b9ab8b9ac8b9aa8b62e8aa2e8ae2e8b22e8ba028ba008b9fe8b9fd8ba048ba038ba018b9ff8b9fc8ba208ba1e8ba218ba1f8ba1b8ba198ba178ba168ba1d8ba1c8ba1a8ba188ba158ba148ba138ba128ba0e8ba0c8ba0a8ba098ba108ba0f8ba0d8ba0b8ba088922e88a2e88e2e89a2e8962e89e2e8b9e58b9e48b9f68b9f88b9f78b9fa8b9f98b9fb8a22e8a62e8b9f38b9f28b9f18b9f08b9ef8b9ee8b9ed8b9ec8b9eb8b9ea8b9e98b9de8b9dc8b9da8b9d98b9e08b9df8b9dd8b9db8b9d846a2e46e2e47a2e4662e47e2e4ca2e4ce2e4da2e4c62e4de2e4ee2e4f22e4fe2e4ea2e5022e5122e5162e5222e50e2e5262e5362e53a2e5462e5322e54a2e5962e59a2e5a62e5922e5aa2e8ba068ba078ba055862e5822e5ba2e5be2e5ca2e5b62e5ce2e5da2e5de2e5e22e8ba028b9fe8ba038ba138ba118ba0e8ba0a8ba098ba108ba0f8ba0d1722e16a2e16e2e1762e17a2e1cde38b9e11c62e1ca2e1d1e21d62e2062e1fe2e2022e20a2e20e2e23e2e2362e23a2e2422e2462e8b9f48b9f529a2e2922e2962e29e2e2a22e2d22e8b9e78b9e82ca2e2ce2e2d62e2da2e8b9e630a2e3022e3062e30e2e3122e4622e45a2e45e2e46a2e46e2e4722e47a2e4822e4862e4662e4762e47e2e49e2e4a22e4a62e4ae2e4b62e4ba2e49a2e4aa2e4b22e48a2e48e2e4922e4962e4be2e4c22e4ca2e4ce2e4d22e4da2e4e22e4e62e4c62e4d62e4de2e4ee2e4f22e4f62e4fe2e5062e50a2e4ea2e4fa2e5022e5122e5162e51a2e5222e52a2e52e2e50e2e51e2e5262e5362e53a2e53e2e5462e54e2e5522e5322e5422e54a2e55a2e55e2e5622e56a2e5722e5762e5562e5662e56e2e58e2e58a2e5962e59a2e59e2e5a62e5ae2e5b22e5922e5a22e5aa2e57a2e57e2e8b9a98b9a85ba2e5be2e5c22e5ca2e5d22e5d62e5b62e5c62e5ce2e8b9a48b9a28b9a30062e00a2e00e2e0162e01e2e0222e0022e0122e01a2e02a2e02e2e0322e03a2e0422e0462e0262e0362e03e2e04e2e0522e0562e05e2e0662e06a2e04a2e05a2e0622e0722e0762e07a2e0822e08a2e08e2e06e2e07e2e0862e0962e09a2e09e2e0a62e0ae2e0b22e0922e0a22e0aa2e0ba2e0be2e0c22e0ca2e0d22e0d62e0b62e0c62e0ce2e0de2e0e22e0e62e0ee2e0f62e0fa2e0da2e0ea2e0f22e1022e1062e10a2e1122e11a2e11e2e0fe2e10e2e1162e1262e12a2e12e2e1362e13e2e1422e1222e1322e13a2e8b9c98b9cd8b9cc8b9cb8b9ca31a2e31e2e3222e32a2e3322e3362e3162e3262e32e2e8b9bf8b9c38b9c28b9c18b9c033e2e3422e3462e34e2e3562e35a2e33a2e34a2e3522e8b9ba8b9be8b9bd8b9bc8b9bb361b9365b836a2e3722e379b737e2e35e2e36e2e3762e3862e38a2e38e2e3962e39e2e3a22e3822e3922e39a2e8b9d38b9d78b9d68b9d58b9d43aa2e3ae2e3b22e3ba2e3c22e3c62e3a62e3b62e3be2e8b9ce8b9d28b9d18b9d08b9cf3ce2e3d22e3d62e3de2e3e62e3ea2e3ca2e3da2e3e22e8b9c48b9c88b9c78b9c68b9c53f22e3f62e3fa2e4022e40a2e40e2e3ee2e3fe2e4062e4162e41a2e41e2e4262e42e2e4322e4122e4222e42a2e8b9b08b9b48b9b38b9b28b9b143a2e43e2e4422e44a2e4522e4562e4362e4462e44e2e14a2e14e2e15195159931622e1662e145961559415d921818c1858b18a2e1922e19a2e19e2e17e2e18e2e1962e1a5841a9831ad821b5801bd7e1c22e1a1851b1811b97f1de2e1e22e1e62e1ee2e1f62e1fa2e1da2e1ea2e1f22e2162e21a2e21da02259e22e2e2322e211a12219f2299d24d9b2522e2559a25d982662e26a2e2499c25999261972722e2762e279902818e28a2e28e2e26d9127d8f2858d2aa2e2ae2e2b1892b9872c22e2c62e2a58a2b5882bd862e22e2e62e2e97c2f17a2fa2e2fe2e2dd7d2ed7b2f579:ℕ) >>> (10*i)) &&& 1023

private def graph4 : Graph := graphOf 558 edges4

private theorem part4_0 : span (lift graph3 17) graph4 tags4 39 0 64 := window_sound (len:=64) (by decide +kernel)
private theorem part4_64 : span (lift graph3 17) graph4 tags4 39 64 128 := window_sound (len:=64) (by decide +kernel)
private theorem part4_128 : span (lift graph3 17) graph4 tags4 39 128 192 := window_sound (len:=64) (by decide +kernel)
private theorem part4_192 : span (lift graph3 17) graph4 tags4 39 192 256 := window_sound (len:=64) (by decide +kernel)
private theorem part4_256 : span (lift graph3 17) graph4 tags4 39 256 320 := window_sound (len:=64) (by decide +kernel)
private theorem part4_320 : span (lift graph3 17) graph4 tags4 39 320 384 := window_sound (len:=64) (by decide +kernel)
private theorem part4_384 : span (lift graph3 17) graph4 tags4 39 384 448 := window_sound (len:=64) (by decide +kernel)
private theorem part4_448 : span (lift graph3 17) graph4 tags4 39 448 512 := window_sound (len:=64) (by decide +kernel)
private theorem part4_512 : span (lift graph3 17) graph4 tags4 39 512 576 := window_sound (len:=64) (by decide +kernel)
private theorem part4_576 : span (lift graph3 17) graph4 tags4 39 576 640 := window_sound (len:=64) (by decide +kernel)
private theorem part4_640 : span (lift graph3 17) graph4 tags4 39 640 704 := window_sound (len:=64) (by decide +kernel)
private theorem part4_704 : span (lift graph3 17) graph4 tags4 39 704 768 := window_sound (len:=64) (by decide +kernel)
private theorem part4_768 : span (lift graph3 17) graph4 tags4 39 768 832 := window_sound (len:=64) (by decide +kernel)
private theorem part4_832 : span (lift graph3 17) graph4 tags4 39 832 896 := window_sound (len:=64) (by decide +kernel)
private theorem part4_896 : span (lift graph3 17) graph4 tags4 39 896 960 := window_sound (len:=64) (by decide +kernel)
private theorem part4_960 : span (lift graph3 17) graph4 tags4 39 960 1024 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1024 : span (lift graph3 17) graph4 tags4 39 1024 1088 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1088 : span (lift graph3 17) graph4 tags4 39 1088 1152 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1152 : span (lift graph3 17) graph4 tags4 39 1152 1216 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1216 : span (lift graph3 17) graph4 tags4 39 1216 1280 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1280 : span (lift graph3 17) graph4 tags4 39 1280 1344 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1344 : span (lift graph3 17) graph4 tags4 39 1344 1408 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1408 : span (lift graph3 17) graph4 tags4 39 1408 1472 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1472 : span (lift graph3 17) graph4 tags4 39 1472 1536 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1536 : span (lift graph3 17) graph4 tags4 39 1536 1600 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1600 : span (lift graph3 17) graph4 tags4 39 1600 1664 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1664 : span (lift graph3 17) graph4 tags4 39 1664 1728 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1728 : span (lift graph3 17) graph4 tags4 39 1728 1792 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1792 : span (lift graph3 17) graph4 tags4 39 1792 1856 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1856 : span (lift graph3 17) graph4 tags4 39 1856 1920 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1920 : span (lift graph3 17) graph4 tags4 39 1920 1984 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1984 : span (lift graph3 17) graph4 tags4 39 1984 2048 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2048 : span (lift graph3 17) graph4 tags4 39 2048 2112 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2112 : span (lift graph3 17) graph4 tags4 39 2112 2176 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2176 : span (lift graph3 17) graph4 tags4 39 2176 2240 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2240 : span (lift graph3 17) graph4 tags4 39 2240 2304 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2304 : span (lift graph3 17) graph4 tags4 39 2304 2368 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2368 : span (lift graph3 17) graph4 tags4 39 2368 2432 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2432 : span (lift graph3 17) graph4 tags4 39 2432 2496 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2496 : span (lift graph3 17) graph4 tags4 39 2496 2560 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2560 : span (lift graph3 17) graph4 tags4 39 2560 2624 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2624 : span (lift graph3 17) graph4 tags4 39 2624 2688 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2688 : span (lift graph3 17) graph4 tags4 39 2688 2752 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2752 : span (lift graph3 17) graph4 tags4 39 2752 2816 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2816 : span (lift graph3 17) graph4 tags4 39 2816 2880 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2880 : span (lift graph3 17) graph4 tags4 39 2880 2944 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2944 : span (lift graph3 17) graph4 tags4 39 2944 3008 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3008 : span (lift graph3 17) graph4 tags4 39 3008 3072 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3072 : span (lift graph3 17) graph4 tags4 39 3072 3136 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3136 : span (lift graph3 17) graph4 tags4 39 3136 3200 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3200 : span (lift graph3 17) graph4 tags4 39 3200 3264 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3264 : span (lift graph3 17) graph4 tags4 39 3264 3328 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3328 : span (lift graph3 17) graph4 tags4 39 3328 3392 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3392 : span (lift graph3 17) graph4 tags4 39 3392 3456 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3456 : span (lift graph3 17) graph4 tags4 39 3456 3520 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3520 : span (lift graph3 17) graph4 tags4 39 3520 3584 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3584 : span (lift graph3 17) graph4 tags4 39 3584 3648 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3648 : span (lift graph3 17) graph4 tags4 39 3648 3712 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3712 : span (lift graph3 17) graph4 tags4 39 3712 3776 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3776 : span (lift graph3 17) graph4 tags4 39 3776 3840 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3840 : span (lift graph3 17) graph4 tags4 39 3840 3904 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3904 : span (lift graph3 17) graph4 tags4 39 3904 3968 := window_sound (len:=64) (by decide +kernel)
private theorem part4_3968 : span (lift graph3 17) graph4 tags4 39 3968 4032 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4032 : span (lift graph3 17) graph4 tags4 39 4032 4096 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4096 : span (lift graph3 17) graph4 tags4 39 4096 4160 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4160 : span (lift graph3 17) graph4 tags4 39 4160 4224 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4224 : span (lift graph3 17) graph4 tags4 39 4224 4288 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4288 : span (lift graph3 17) graph4 tags4 39 4288 4352 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4352 : span (lift graph3 17) graph4 tags4 39 4352 4416 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4416 : span (lift graph3 17) graph4 tags4 39 4416 4480 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4480 : span (lift graph3 17) graph4 tags4 39 4480 4544 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4544 : span (lift graph3 17) graph4 tags4 39 4544 4608 := window_sound (len:=64) (by decide +kernel)
private theorem part4_4608 : span (lift graph3 17) graph4 tags4 39 4608 4624 := window_sound (len:=16) (by decide +kernel)
private theorem checked4 : check (lift graph3 17) graph4 tags4 39=true := span_check (join (join (join (join (join (join (join part4_0 part4_64) (join part4_128 part4_192)) (join (join part4_256 part4_320) (join part4_384 part4_448))) (join (join (join part4_512 part4_576) (join part4_640 part4_704)) (join (join part4_768 part4_832) (join part4_896 part4_960)))) (join (join (join (join part4_1024 part4_1088) (join part4_1152 part4_1216)) (join (join part4_1280 part4_1344) (join part4_1408 part4_1472))) (join (join (join part4_1536 part4_1600) (join part4_1664 part4_1728)) (join (join part4_1792 part4_1856) (join part4_1920 part4_1984))))) (join (join (join (join (join part4_2048 part4_2112) (join part4_2176 part4_2240)) (join (join part4_2304 part4_2368) (join part4_2432 part4_2496))) (join (join (join part4_2560 part4_2624) (join part4_2688 part4_2752)) (join (join part4_2816 part4_2880) (join part4_2944 part4_3008)))) (join (join (join (join part4_3072 part4_3136) (join part4_3200 part4_3264)) (join (join part4_3328 part4_3392) (join part4_3456 part4_3520))) (join (join (join part4_3584 part4_3648) (join part4_3712 part4_3776)) (join (join part4_3840 part4_3904) (join part4_3968 part4_4032)))))) (join (join (join (join part4_4096 part4_4160) (join part4_4224 part4_4288)) (join (join part4_4352 part4_4416) (join part4_4480 part4_4544))) part4_4608))

private def tags5 (i : ℕ) : ℕ := ((0x2f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e392b4de6db78b55b2e977b95a6dd6bbadcedf76b85c72569bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8e72d379b6de2d56cba5dee569b75aeeb73b7ddae171c95a70581b5e02e56dbe5bad383bb5cefb6fbbdfad56cb4e0b036bc05cadb7cb75a70776b9df6df77bf5aad969badb6d779b75eaf796b4dc6ef70ba5dad96fb55ced375b6daef36ebd5ef2d69b8ddee174bb5b2df6ab9da6eb6db5de6dd7abde5ad371bbdc2e976b65bed573b4de6db78b55b2e977b95a6dd6bbadcedf76b85c72569bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8e4ad379b6de2d56cba5dee569b75aeeb73b7ddae171c95a6e173b75ded579b8dbed772b65b72776bada6e978b4dc2e76ebbdaaf371b7daee56cb6e4eed75b4dd2f169b85cedd77b55e6e36fb5dcad96dceddaeb69ba5e2d370b9dbaef6abcdc6df6bb95b2db93bb5d6d374bc5a6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e367b4de6db78b55b2e977b95a6dd6bbadcedf76b85c6cd69bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8d96d379b6de2d56cba5dee569b75aeeb73b7ddae171b25a6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e363b4de6db78b55b2e977b95a6dd6bbadcedf76b85c6c569bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8d86d379b6de2d56cba5dee569b75aeeb73b7ddae171b05a6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e35fb4dbed772b65b72976bada6e978bd5c2e76ebbdaaf369b7daee56cb6e52ed75b4dd2f17ab85cedd77b55e6d36fb5dcad96dca5daeb69ba5e2f570b9dbaef6abcda6df6bb95b2db9ebb5d6d374bc5eae173b75ded579b4de6db78b55b2e977b95a6dd6bbadcedf76b85c6bd69bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8d76d379b6de2d56cba5dee569b75aeeb73b7ddae171ae5a6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e35bb4de6db78b55b2e977b95a6dd6bbadcedf76b85c6b569bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8d66d379b6de2d56cba5dee569b75aeeb73b7ddae171ac5a6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e357b4de6db78b55b2e977b95a6dd6bbadcedf76b85c6ad69b9dbaef6abcdc6df6bb4db2db95bb5d6f774bc5ead373b75ded579b8dbed769b65b72b76badeee978bd5a6e76ebbdaaf371b7daed36cb6e56ed75bddd2f17ab4de6db78b55b2e977b95a6dd6bbadcedf76b85c6ab69bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8d52d379b6de2d56cba5dee569b75aeeb73b7ddae171a9da6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e352b4de6db78b55b2e977b95a6dd6bbadcedf76b85c6a369bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8d42d379b6de2d56cba5dee569b75aeeb73b7ddae171a7da6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e34eb4de6db78b55b2e977b95a6dd6bbadcedf76b85c69b69b85cedd77b55e6e36fb5dcad96dc9ddaeb69ba5e2d370b9dbaef6abcdc6df6bb95b2db93bb5d6d374bc5a6e173b75ded579b8dbed772b65b72776bada6e978b4ddf2f6eb6daad970b95ead778b7dd2e37bb4dd6f969bbe5edd6db55b2e172bd5aef16fba5c6f769badf2d377cbdbadb6ab65c2e57ab5de2df74b8deed375be5a70379b85aaf586badaed36cc1dbf0171b75b6ed7fb4e06f370b55eb0d75b5da6d983b7e02e36eb6ddaff69b7daee37bbcdd6f976b4e62dd6db9db2e172b55f6d36fb5dc6f779badf2ed69cc5badb73b65c2e56abeda6df6bb8deef375be5dad398b75b6e76cb85cad57db4dbed772b65b72976bada6e978bd5c2e76ebbdaaf369b7daee56cb6e52ed75b4dd2f17ab85cedd77b55e6d36fb5dcad96dca5daeb69ba5e2f570b9dbaef6abcda6e16fc15e2d56cbfe13036bbbdcedb74b75a6fd7db4dc2df82bc5aad97fc2606d777b9db6e96eb4dfafb69b95eafb6ab7dd2e36bb4db2f976bbe66dd6db9dfad372bd5f6d56fba5c6d769b65f2ed77ccdbadb73bf5a6e57abedaadf74b8daed36cbe5daef99b75b6e77eb4dcedd77b55e6e36fb5da6d96dcaddaeb7bba5e2f569b9dbaef6abcdc6df6bb4db2db95bb5d6f774bc5ead373b75ded579b8dbed769b65b72b76badeee978bd5a7076bc060af16eb7dfed370bcdb70b6cba5d6d57eb4e0ed780c15e2dd6fbfda6e179b6e16d974badaafd69bf5c2e56abede2df74b4deed775b65b6ef9ab75fed37eb85cad57dbc5bee969bddaeeb6cb6ddf356ebfda6fd70b95aafb78b7dd2d37bb5dd6d96dbbe6add7fb4de6db78b55b2e977b95a6dd6bbadcedf76b85c69969bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8d2ed379b6de2d56cba5dee569b75aeeb73b7ddae171a55a6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e349b4de6db78b55b2e977b95a6dd6bbadcedf76b85c69169bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8d1ed379b6de2d56cba5dee569b75aeeb73b7ddae171a35a6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e345b4de6db78b55b2e977b95a6dd6bbadcedf76b85c68969bcdc2e374bb5cad56fbadbb3b77b65e2e769b6daed379b85c6e976b95aadf75b7676ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6ecedded978b9da6db6bb4de6e171ba5dae56ab7dd6dd9dbbdb2f173b4db6d769bcdc2e374bb5cad56fbadbb3b77b65e2e769b6daed379b85c6e976b95aadf75b7676ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6ecedded978b9da6db6bb4de6e171ba5dae56ab7dd6dd9dbbdb2f173b4db6d769bcdc2e374bb5cad56fbadbb3b77b65e2e769b6daed379b85c6e976b95aadf75b7676ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6ecedded978b9da6db6bb4de6e171ba5dae56ab7dd6dd9dbbdb2f173b4db6d769bcdc2e374bb5cad56fbadbb3b77b65e2e769b6daed379b85c6e976b95aadf75b7676ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6ecedded978b9da6db6bb4de6e171ba5dae56ab7dd6dd9dbbdb2f173b4db6d769bcdc2e374bb5cad56fbadbb3b77b65e2e769b6daed379b85c6e976b95aadf75b7676ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6ecedded978b9da6db6bb4de6e171ba5dae56ab7dd6dd9dbbdb2f173b4db6d769bcdc2e374bb5cad56fbadbb3b77b65e2e769b6daed379b85c6e976b95aadf75b7676ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6ecedded978b9da6db6bb4de6e171ba5dae56ab7dd6dd9dbbdb2f173b4db6d769bcdc2e374bb5cad56fbadbb3b77b65e2e769b6daed379b85c6e976b95aadf75b7676ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6ecedded978b9da6db6bb4de6e171ba5dae56ab7dd6dd9dbbdb2f173b4db6d769bcdc2e374bb5cad56fbadbb3b77b65e2e769b6daed379b85c6e976b95aadf75b7676ef6cbc5ced36db5da6f17ab85aadd77be5e6d36fb5dcad96dcb5daeb7bb4de2f570b55baef7cbcda6df6bb95b2db96bb5d6f769bc5eae16ab75def979b4dbed772b65b72d76badeed3a6c1606eb80b95aaf97fb75c6ed6cbedeed36db5da74d82c0dd70172b55f2ff6eb8ddad97dbdda6db6bb4de6e171ba5dae56ab7dd6dd9dbbdb2f173b4db6d769bcdc2e374bb5cad56fbadbb3b77b65e2e769b6daed379b85c6e976b95aadf75b7676ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6ecedded978b9da6db6bb4de6e171ba5dae56ab7dd6dd9dbbdb2f173b4db6d769bbdc2e976b65bed573bc5d6db6bbcdbaf569cadcad377b85d2ed6cb7daae778badb6d779b75ead395b95a6ef70ba5dad96fb55cef175b6daef36ebd5a72b72b4de6db78b55b2e977b95a6dd6bbadcedf76b85c72369bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8e46d379b6de2d56cba5dee569b75aeeb73b7ddae171c8da6e76ebbdaaf371b7daed36cb6e7eed75bddd2f17ab4dcedd77b55e6e36fb5da6d96dcfddaeb7bba5e2f569bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8e46d379b6de2d56cba5dee569b75aeeb73b7ddae171c8da6f36dbc5aad974bbdcad36eb5dd6e76fbb5c2e39bb4de6db78b55b2e977b95a6dd6bbadcedf76b85c72569bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8e46d379b6de2d56cba5dee569b75aeeb73b7ddae171c95a6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dc2df78bcdaad97ab95ded776cfdb6e96eb4dc6eb69b85bef179b55b2f572bbdaeed9fb6dd2dd69b8dd6d370b7de2f36ab65eae577b5ddb3f6dba5bad371bada6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dcefd78bcdb2db7ab95dee376cfdd6f976b766f0169b9dfae16ab65b6f16fb4dc6d779badf2ed6ecde02d370b7de2f36ab65eae577b5ddb3f6dba5bad371bada6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dcefd78bcdb2db7ab95dee376cfdd6f976b766f0169b85bef179b55b2f572bbdaeed9fb6dd2dd69b8dd6d370b7de2f36ab65eae577b5ddb3f6dba5bad371bada6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dc2df78bcdaad97ab95ded776cfdb6e96eb4dc6eb69b85bef179b55b2f572bbdaeed9fb6dd2dd69b8dd6d370b7de2f36ab65eae577b5ddb3f6dba5bad371bada6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dc2df78bcdaad97ab95ded776cfdb6e96eb4dc6eb69b85bef179b55b2f572bbdaeed9fb6dd2dd69b8dd6d370b7de2f36ab65eae577b5ddb3f6dba5bad371bada6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dc6f776b5613036fbbda6f56bc3db2db70b95bb0169b8deeed6ac2606df77b4dead787b65b6e172b7602d370b7de2f36ab65eae577b5ddb3f6dba5bad371bada6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dc2df78bcdaad97ab95ded776cfdb6e96eb4dc6eb69b85bef179b55b2f572bbdaeed9fb6dd2dd69b8dd6d370b7de2f36ab65eae577b5ddb3f6dba5bad371bada6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4de2f570b55baef7cbcda6df6bb95b2db96bb5d6f769bc5eae16ab75def979b4dbed772b65b72d76badeed370b7de2f36ab65eae577b5ddb3f6dba5bad371bada6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dc2df78bcdaad97ab95ded776cfdb6e96eb4dc6eb69b85bef179b55b2f572bbdaeed9fb6dd2dd69b8dd6d378bd5c2d56ebbdf2f369b7daee56cb6e5aed75bdda6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dc2df78bcdaad97ab95ded776cfdb6e96eb4dc6eb69b85bef179b55b2f572bbdaeed9fb6dd2dd69b8dd6d370b7de2f36ab65eae577b5ddb3f6dba5bad371bada6e16fbc5e6d56cbd5caef6bbb67edb74b75a6e375b4dc2e76ebbdaaf371b7daee56cb6e52ed75b4dd2f169b85cedd77b55e6e36fb5dcad96dca5daeb69ba5e2d370b9dbaef6abcdc6df6bb95b2db94bb5d6d374bc5a6f370b8dd2ed72b55beeb6ea1dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd42bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba8377b65e2e769b6daed379b85c6e976b95aadf75b7502ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e9fdded978b9da6db6bb4de6e171ba5dae56ab7dd6dd3ebbdb2f173b4db6d769bcdc2e374bb5cad56fbadba7b77b65e2e769b6daed379b85c6e976b95aadf75b74f2ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e9ddded978b9da6db6bb4de6e171ba5dae56ab7dd6dd3abbdb2f173b4db6d769bcdc2e374bb5cad56fbadba7377b65e2e769b6daed379b85c6e976b95aadf75b74e2ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e9bdded978b9da6db6bb4de6e171ba5dae56ab7dd6dd36bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba6b77b65e2e769b6daed379b85c6e976b95aadf75b74d2ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e99dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd32bbdb2f173b4db6d769b75eaf7a1b55c6ef70b5ddad96fbe5cef169b6df6d36ebd5ef436ab8ddee16bbb5b2df7cb9de2d36dbeda6df80b8dfaeb7ab5606ff7bb85f2d9a5ba5a6db6bb4dbf0171bf5d6f56ac0dfef770be5b34b74b4db6d769b8de2e573d1df2d56fbd5fadd6dbcdb2fb69bfdaed371bc5cae7a3be5aadf7abf5badb79b65f6d37fb5da6f370b8dd2ed72b55beeb6e98dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd30bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba5f77b65e2e769b6daed379b85c6e976b95aadf75b74baef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e96dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd2cbbdb2f173b4db6d769bcdc2e374bb5cad56fbadba5777b65e2e769b6daed379b85c6e976b95aadf75b74aaef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e94dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd28bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba4f77b65e2e769b6daed379b85c6e976b95aadf75b749aef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e92dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd24bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba4777b65e2e769b6daed379b85c6e976b95aadf75b748aef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e90dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd20bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba3f77b65e2e769b6daed379b85c6e976b95aadf75b747aef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e8edded978b9da6db6bb4de6e171ba5dae56ab7dd6dd1cbbdb2f173b4db6d769bcdc2e374bb5cad56fbadba3777b65e2e769b6daed379b85c6e976b95aadf75b746aef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e8cdded978b9da6db6bb4de6e171ba5dae56ab7dd6dd18bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba2f77b65e2e769b6daed379b85c6e976b95aadf75b745aef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e8added978b9da6db6bb4de6e171ba5dae56ab7dd6dd14bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba2777b65e2e769b6daed379b85c6e976b95aadf75b744aef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e88dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd10bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba1f77b65e2e769b6daed379b85c6e976b95aadf75b743aef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e86dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd0cbbdb2f173b4db6d769bcdc2e374bb5cad56fbadba1777b65e2e769b6daed379b85c6e976b95aadf75b742aef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e84dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd08bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba0f77b65e2e769b6daed379b85c6e976b95aadf75b741aef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e82dded978b9da6db6bb4dd2e37bbcdb2f96abbe8add6db5dfae172b4df6f169ba5c6f779b65f2d577d15badb6bbf5c2e569bede2d379b85c6e976b95aadf75b7412ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e81dded978b9da6db6bb4de6e171ba5dae56ab7dd6dd02bbdb2f173b4db6d769bcdc2e374bb5cad56fbadba0377b65e2e769b6daed379b85c6e976b95aadf75b7402ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e7fdded978b9da6db6bb4de6e171ba5dae56ab7dd6dcfebbdb2f173b4db6d769bcdc2e374bb5cad56fbadb9fb77b65e2e769b6daed379b85c6e976b95aadf75b73f2ef6cbc5ced36db5da6db70bcdfaf773b55fee980b7e92d96ebeda6f56bb4db6e179bf5eee76abfdd3016fd25b2dd7db4dead769bc5eae16ab75def979b4dbed772b65b74176badeed378bd5c2d56ebbdf2f369b7daee56cb6e82ed75bdda6f370b8dd2ed72b55beeb6e7ddded978b9da6db6bb4de6e171ba5dae56ab7dd6dcfabbdb2f173b4db6d769bcdc2e374bb5cad56fbadb9f377b65e2e769b6daed379b85c6e976b95aadf75b73e2ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e7bdded978b9da6db6bb4de6e171ba5dae56ab7dd6dcf6bbdb2f173b4db6d769bcdc2e374bb5cad56fbadb9eb77b65e2e769b6daed379b85c6e976b95aadf75b73d2ef6cbc5ced36db5da6f370b8dd2ed72b55beeb6e79dded978b9da6db6bb4de6db78b55b2e977b95a6dd6bbadcedf76b85c72769bcdb6f16ab65d2ef72b4dbad775b9dbeed70b8e4ed379b6de2d56cba5dee569b75aeeb73b7ddae171c9da70177b8e87057cbb5eaff7379692ef83bb5a6f370b4df2e771d0df6f976b8e02dcf1bc5def57fb4dd2e169c2df2ed74bcdf6d56fbbdb9e177b660af569b6daed385be5db4382beddaf580b9bbf4977c1dfed379b85a6f97cbb5e6fb7db55eb017377692d982bfda6f36bb4e02f976bce0afb6ab7e02dcedbe5b3077fb4db6d769c2dcee3a1c15f2ed71c05b9d97cbbe0eff69ba5c2d385bbdc6e982ba5aaf57fb9baf496cc1ddad379b5da70b7cbb686f37dbb5eaff7375692ef82bd5a6f370b4e02e771d0e0af976b8de6dce9be5df0773b4dd2e169bf5cee3a1bb5f2ed71bcdb9d178bbde2e769ba5c2d379be5daf782bedaadf8bb739efb6cc35ead36db5da7017cbb687057dbb5c6f36e735f2ef83bd5a6e970b4de6f976ba5e6fb6ab7ddedce5bbdb3057ab4db6d769c05f2ef89c1602d585bbdd5c98cb660ef569b95aed380be5df4382c05db0b79bab8f1977c1dced374b85a70170b8def0572b55bf176e715f6d986bc5a6db6bb4de6f976d0de6fb76b8de6dce1bc5df057ab4dd2e169c2df6f1a1c267eed7ac35f1c1a4cce170969bf5c2d385b9ddb4383cfddae380b737efd77bd612d374b85a70b7ebde87097fb56030d9b6f6073385bfda6fd70b4e16f976d0e0afb76bd602e6ddd25df077fb4de6e169c55f2ed82c1e7ed57ac05cdb9a4b66970969bcdaed380bf5eef382bfdab0181cdb6ef96cc1dfed372b5da7157ebde87057fbb603039b6d5f2efa5bfda6e970b4e16fb78d0e12e96abd61af8d9d26670b7fb4dfae169c55f2eda1bcdf6ed7abfdcdb1a4bbe96f569bcdc2d380b9dc74382be5dae379b735ef977c1dced374b85a6fb9db8e87157cbf602f3706b613058ebbda6e978b4de6f976ba5e6fb6ab7ddedcd5bbdb3057ab4db6d769c0676fda1d1e22fd80c35c1a984c163af569ba5e2d379be5dae979bedaadf77b734eef6cc15ead36db5da7019dbb5ef157dbf602ef7069613058ebd5a6e378b4e02e771d0e0af976b8de6dcd1be5df0773b4dd2e169c0612fd76d1e22d56fc35b9a17cb660eef69b6daed37dc25fb43a3c45dae386b733ef177c15ead374b85a70177b8e87057cbb5eaff7367692ef83bb5a6f370b4df2e771d0df6f976b8e02dccdbc5def57fb4dd2e169c2df2ed74bcdf6d56fbbdb99977b660af569b6daed385be5db4382beddaf580b9b2f4977c1dfed379b85a6f97cbb5e6fb7db55eb017365692d982bfda6f36bb4e02f976bce0afb6ab7e02dcc9be5b3077fb4db6d769c2dcee3a1c15f2ed71c05b9917cbbe0eff69ba5c2d385bbdc6e982ba5aaf57fb9b1f496cc1ddad379b5da70b7cbb686f37dbb5eaff7363692ef82bd5a6f370b4e36ef73ba5eb076ac2dfef6c5d25b2f9a0b4e06d769be5c2e379bedcad56fc05b98977b65eaff69b6daed3a6b85c7037ab95aadf8bb730ef36cc4e1ed36db5da74d77b9e06fb83b5617177b61692d989d05a7036bb4e9aef71c0df6e96abd62ee6c1d25b31387b4de6d769be5c2e379bedcad56fc05b98177b65eaff69b6daed38dba5cef37dc1dab0b80bdafefd6cbd682d381b5da70b77b8dd2ed74b55eaff735f692d97cbb5a6f36bb4e16ef71ba5dae96abd5fee6bdd25b2f976b4de6d769c35dee3a1c3df2ed7ad15cd79a4bbe0eed69bcdc2d387c0e7b4382c1ddb3982b9aef4977c4e06d374b85a70f81bfdef057db5672ef735d692d989c05a6db6bb4e16f976d0e0afb76bd602e6b9d25df077fb4de6e169be5f2ed79bedfadf7cc05e171a4bee0aff69bde62d386be5daf387bf5bef9a2bc2df0b7dc1dfed37bcc5a70b75cf6870583bb5c7056e5b5f2ef84c0da6e970b4e16ef9ebf60b076fbe60af0b5d25f70981b4def3169c3e06ffa1c3df6ed9cd15cd69a4bbe270169bcdc2d379bbdc6e976ba5aaf57fb9acf496cbe5dad379b5da70b70b8de6fb72b55bf016e595fad98ebfda6db6bb4e16e171ba5eee56ab7dd6dcb1bf5b31d73b4db6d769c2ddee379bedd2d57ac05cd61a4b65f2ff69bcdaed37cbbe1b137dba5befb80ba2bf4982c1dfed379b95a6f970c3626fb72b7df70174575df0583bfda6f372b4e16eb78bd5f7116ab7e0edcadc65b2f57fb4db6d769c2ddef17abb622d57ac1dcd59a4b65f2ff69bcdaed385bbdc6e976ba5aaf57fb9aaf496cbe5dad379b5da70177b8e87057cbb5eaff7355692ef83bb5a6f370b4df2e771d0df6f976b8e02dca9bc5def57fb4dd2e169c2df2ed74bcdf6d56fbbdb95177b660af569b6daed385be5db4382beddaf580b9a9f4977c1dfed379b85a6f97cbb5e6fb7db55eb017353692d982bfda6f36bb4e02f976bce0afb6ab7e02dca5be5b3077fb4db6d769c2dcee3a1c15f2ed71c05b9497cbbe0eff69ba5c2d385bbdc6e982ba5aaf57fb9a8f496cc1ddad379b5da70b7cbb686f37dbb5eaff7351692ef82bd5a6f370b4dcaef6bbb67adb74b75a6e375b9dc2df78bcdaad969b95ded776cf5b6e96eb4dc6eb73b85bef179b55b2d372bbdaeed9eb6dd2dd69b8dd6e770b7de2f36ab65a6e577b5ddb3d6dba5bad371badcee16fbc5e6d56cb4dcaef6bbb67adb74b75a6e375b9dc2df78bcdaad969c25eef177c05cad574bade94383b6696eb69b6daed384b95d30181b95aadfa2baa830771bedf6d378bbda70970bee030377b55bef56e4fe0ed97dbf5a6db6bb4e12f77dc0606ef6aba68af49ec1dc74b7eb4de2ef69bddcae980c0dcad56fd15d53b7eb8de6fb69bc5ded384bdde2ef80b95aae9a2bd2730771d2df6d378bbda7077bbedef0177b55d3457a4ddeae3a5bf5a6f177b4e0ef77dc0606ef6aba5eaf49abf5b34b7eb4db6d769c1dc2fb7bbc5ded56fbadb9337ab65e2fd69b6daed372bbdaeed9eb6dd2dd69b8dd6e770b7de2f36ab65a6e577b5ddb3d6dba5bad371badcee16fbc5e6d56cb4dcaef6bbb67adb74b75a6e375b9dc2df78bcdaad969b95ded776cf5b6e96eb4dc6eb73b85bef179b55b2d372bbdaeed9eb6dd2dd69b8dd6e770b7de2f36ab65a6fb7bbc6030979b55d2f77a4c5ded9a5c4da6db6bb4deee176c0612f36ab7deedc97bf5b31b89b4db6d769c25fae380c0e1ed575c55e92d7eb9de2e769c1dc2d37dbdde30181b95aae97abd256fd6cd2dd6d36db5da71f70b8e030372b55bef56e4a5fad97fb9da6db6bb4df6f778bbe02e56aba5d6f493bbdb34b75b4db6d769bedeef177c05cad574bade92577b6696eb69b6daed384bf5e30181c3daaeb8abd246fd73d2dd6d383b85a71f70b8dd2ed72b55beeb6e485f2d97fb9da6db6bb4dcaef6bbb67adb74b75a6e375b9dc2df78bcdaad969b95ded776cf5b6e96eb4dc6eb73b85bef179b55b2d372bbdaeed9eb6dd2dd69b8dd6e770b7de2f36ab65a6e577b5ddb3d6dba5bad371badcee16fbc5e6d56cb4dcaef6bbb67adb74b75a6e375b9dc2df78bcdaad969c2df6fb82c1e7f2f79bfdf11f83cce97096ebf5f2d385b95f70583cfe5eeda2bda3b077abee12dd78be5a7097dbee034777b55e6f57c46e233386bfda6fd70b4e12f77dc0606ef6aba68af48cc1dc74b7eb4de2ef69c56770582c1e7f2f76d15ed1783bd697096ebc5f2d384bdde2efa3b95aae9a2bd22b1171d2df6d378bbda7159dc16074780b55d3457a44e22e3a5bf5a6f177b4e0efb7dc0606ef6abcdeaf888bf6674b7fb4dfae169c56770581bc602d574be5b90f83b6696fd69b6daed37dbdde2ef80b95aae975bd21aef6cd2dd6d36db5da6f786bae870374b55f2f58242dfad97fc25a6db6bb4deee171c0606e56ab7deadc84bf5b2f173b4db6d769c561af1a1c65d2d57cc1609077eb66970969b6daed37bb85c70181b95aadf7ab720afd6cbc5ced36db5da6fb86bc6870174b55f2eb8240deed9a5c25a6db6bb4df6f778bbe02e56aba5d6f480bbdb34b75b4db6d769c55eef188c65cad574c15e8ff7eb6696eb69b6daed38ab85c7118cb95aadf82b71faf76cbd5ced36db5da6e577b5ddb3d6dba5bad371badcee16fbc5e6d56cb4dcaef6bbb67adb74b75a6e375b9dc2df78bcdaad969b95ded776cf5b6e96eb4dc6eb73b85bef179b55b2d372bbdaeed9eb6dd2dd69b8dd6e770b7de2f36ab65a6e577b5ddb3d6dba5bad371badcee16fbc5e6d56cb4e12f778bbe02e56aba5d6f47dc1db34b75b4db6d769c25cae980c0dcad56fd15d4f983b8df6fb69bc5ded384b85f70181bbdaadf7ab71ef076cbedfad36db5da7097bbee030377b55d3457a3d60ee3a5bf5a6f177b4deee574c0606e56ab7e8aea79bf5c6f37db4de2ef69c25eef177c05cad574d15e8f183b8e96fb69bc5ded383bddf6f780bbdaae9a2bd1def571d2dfad378bbda7077bbee030377b55d2f57a3b5fad9a5bf5a6db6bb4e0ee17dbdde2ef6ab7dd6dc75bd5b2f17eb4db6d769b95ded776cf5b6e96eb4dc6eb73b85bef179b55b2d372bbdaeed9eb6dd2dd69b8dd6e770b7de2f36ab65a6e577b5ddb3d6dba5bad371badcee16fbc5e6d56cb4dcaef6bbb67adb74b75a6e375b9dc2df78bcdaad969b95ded776cf5b6e96eb4dc6eb73b85bef179b55b2d384b8616f187bfdaadf77b71d3496cbee26d36db5da70972ba5d2f572b55bf457539e0ee37dbeda6f177b4e3f039ebdde2ef6ab8df2e472c5de70b7eb4e0eff69c7e073d7bc3dfed571d15d4e3a4bce171369c1dfed38fc0e7af17ab95aae3a2ba9c31779c2df6d383bfda70972ba5d2f572b55bf457537e0ee37dbeda6f177b4e0ee585bde1eff6ab7e8aea6ed25c6f389b4de2ef69c1dc2fb7bbc5ded56fbadb8db7ab65e2fd69b6daed383b85f6f778bbdaadf75b71b2f56cbc5fad36db5da6e577b5ddb3d6dba5bad371badcee16fbc5e6d56cb4dcaef6bbb67adb74b75a6e375b9dc2df78bcdaad969b95ded776cf5b6e96eb4dc6eb73b85bef179b55b2d372bbdaeed9eb6dd2dd69b8dd6e770b7de2f36ab65a6e577b5ddb3d6dba5bad371badcee16fbc5e6d56cb4e1af77ec061ef36abee8afe6bc2dc74b75b4e6ad769d3606ff80c15f2d59cd15d4d583b8df70169bc5ded384c0dff0182be5ab397ab99a7076cbee02d36db5da7097bbee030377b55d3457a3460ee3a5bf5a6f177b4deee574c2e06ef6ab7e8aea67c25c6ffa0b4de2ef69c35eefd85c3de6d57dd15fccd85b8e974169cd5ded3a6bddf6f780bbdaae9a2bd196f571d2dfad378bbda74d7bbee170377b55d3077a32612d9a5d05a6db6bb4e1b037fc061ef96ace68afe63c2dc70580b4e6ad769c3dc2e379c65cad56fbe5b8c583b65fae769b6daed384c35f6e97abc5aaeda2ba9870771c6e06d378bbda70986bedeef178b55db15733060ed98dc0da6db6bb4e12e57dbddeaef6ab7e8aea5fc1dc6fb7eb4de2ef69bcdcae974bd5cad56fd15d4bd77b8de6fb69bc5ded384b95d2e97ab95aadfa2ba9770771bedf6d378bbda70772bedeef577b55bf45752e5eae379bf5a6f177b4e0ee17dbdde2ef6ab7dd6dc5bbd5b2f17eb4db6d769c3dc2fb7bc65ded56fbe5b8b583b65fafd69b6daed372bbdaeed9eb6dd2dd69b8dd6e770b7de2f36ab65a6e577b5ddb3d6dba5bad371badcee16fbc5e6d56cb4dcaef6bbb67adb74b75a6e375b9dc2df78bcdaad969b95ded776cf5b6e96eb4dc6eb73b85bef179b55b2d372bbdaeed9eb6dd2dd69b8dd6e770b7de2f36ab65a7097bbc5df0172b55d2eb7a2ce0ed9a5bada6db6bb4e12e574c0606e56ab7e8aea58c1dc6fb7db4de2ef69c25c2fb80c0dded56fbd5b8af83b65f6fd69b6daed384bddf70181bbdaae9a2bd15b0771d2dfad378bbda6f772ba6030372b55bf45752adfae379beda6f177b4e12f778bbe02e56aba68af454c1dc74b7db4de2ef69c1deefb7bc05ded574d15e8a77ab8e96fd69bc5ded383bddf70181bbdaae97abd14afd6cd2dfad36db5da70770bedeef177b55beeb6e28dead978bf5a6db6bb4e9aeb7cbfdeefd6abde06dc50c15b2ff78b4db6d769d35d6f97fd1dfad57bbe5e49f81bc5eef169b95aed3a6badf2fda3bcdbef778bc93b0378c2682eb72bb5a74d75be5ff477eb7def037926e0af184d05d6e576b4dfae173bf68eeb6abb606f24cc15e30973b4dcad769d35d6f976bb5e6d57bbc5b89781b6612e769b6daed379b85eeff77bf5bee57cb812af373bde82eb6dbb5a6f570bddfb4775b7ddb037924e0af17fd05d6e576b4dfae17bbfdeefd6fb9606e048c15cf09a0badb6ed69bce16e37fbb5fae36fbe5f08f82bc5ef116eb9e06d37ac2dceffa3bf5c6ed7cbe11b0578bde22dd73c0da6fd70b9dfb4775b55daeb7922deef184b9da6e56bb4dfae173bfe8efd6abb5f2f244bdde30978b4dcad769c75df0f82d1dfad576bade4877bbc612f369b95aed37fb85c6e97db95aadf7ab710b1b6cc25ced36db5da6ff70b8dfefb7eb55bef96e20e36d984bc5a6db6bb4deae173bf68eeb6abb5d6f240bdde2f173b4dcad769c75df0f82c5dfad574be5b87f79b6612f369b6daed3a6badf74384bf65ef786bd8fb057ac2de2dd77be5a74d75bedff477ecbdeef97b1ee06f57bbc5baef7cb4e9afd7cd0e8eff6fc061b363cc45e30da0badcaed69d35d6f97fd1dfadf7bc0de47782bc6134175b95dad37ecee0b03a3c065eed81bd8eb077ac25f6dd77be5a74d7ebe5db477fb5603039b1ce22d986bd5a6e56bb4e0f3b82c0e8f016fc06073638c45cf0da0badcaed69c05c2f7a1d1dd6df76c35e46f82bc6174175b95dad37ecee0b037bc05bee981b80db0773c2682eb6dbb5a6f370b8dfeed7eb55bef96e1ade6d97bbc5a6db6bb4deae173c568f0d6abb5f2f234c45e34b80b4dcad769bf5c2e77ed1dd6d576bade4677bbc612e769b95aed386b960b15a3cfdaaed7cc20cb1180d2e02d37ab5da6fd70b9dfb4775b55daeb7918deef184b9da6e56bb4dfae171c55e30d6ab7de6dc30c45b34b80b4db6d769bcdc2e37fbb5fad56fbe5b85f79b65eef169b6daed386b960afda3cfdaaed79c20baf780c65ced37ab5da70d72c15fefb9fb55cef98416de7018cbc5a6f56bb4e9aeb7cbfdeefd6abde06dc2cc15b2ff78b4db6d769d35d6f97fd1dfad57bbe5e45781bc5eef169b95aed3a6badf2fda3bcdbef778bc8ab0378c2682eb72bb5a74d75be5ff477eb7def037914e0af184d05d6e576b4dfae173bf68eeb6abb606f228c15e30973b4dcad769d35d6f976bb5e6d57bbc5b84f81b6612e769b6daed379b85eeff77bf5bee57cb809af373bde82eb6dbb5a6f570bddfb4775b7ddb037912e0af17fd05d6e576b4dfae17bbfdeefd6fb9606e024c15cf09a0badb6ed69d35d6f976c1de6ef9cc4dfc478db85fef57db7e06d3a6badf2ed76bcdaaf778b708b036cbc5ced36db5da74d7dc3e16ef79b7e0f457010e06e77cd05d6db76b4e9afb87c2e0ef377ce68afe20c6dceffa0bedbf0369c05f70f85bdddad583d15b83f82b65feeb69b6daed3a6badf2ed76bcdaaf778b707b036cbc5ced36db5da6f770bdde30776bbe73137f0ee36e77cd05f6df81b4de6e17bbc5eee56fb9606e01cc15ceffa0badb6ed69bcdc2f778bddcadf72c0dc03782b9dff4175b6ddad3a6bd5fb017bbf5aafb81bf86b0571bfde2d39ab5da74d75cf5ff4783b55ef05790ce92f189c0da6e56bb4e9aeb7cbf68ef36fbdde2f218d25e313a0badcaed69d35d6f97fd1dfadf7bc0de42f82bc6134175b95dad37ebbdcf0ba3bf5bef983bc85b097dc2682d37bcc5a74d7abf617017eb7df7077f0ae12fb84d05a73598b4e9aeb9ebfdf7076fb960ae014bcdcf09a0badb6ed69d35df3d85d1e0edf7cc1de42784bee134175bde62d387bd5fb017bbf5befb81bf84b4973c4e82eb9abb5a74d76bfddb1779b55ef038408e0ae37fc45a6e96bb4e9aeb7cbb5daf36abdde2dc10c0db2f173b4db6d769d35d6f978bbde6df7bbc5c01f81b9de34175b6ddad3a6badf2f17bbcdbef781b803b0573bfe82eb6dbb5a71d70b8e2af977b55bf036e06e16d97fbd5a6db6bb4e9aeb7cc55f2f36abde06dc0cc2db2f17ab4db6d769c05c2f778bbdcadf72badc01777b9df74175b6ddad380b85eef17bb95bee581b802b0573bfe82eb6dbb5a6f376bfde31772b7def038404e0ae77fd05d6e976b4e9aeb7cbfdeefd6abde06dc08c15b2ff78b4db6d769d35d6f97fd1dfad57bbe5e40f81bc5eef169b95aed3a6badf2fda3bcdbef778bc81b0378c2682eb72bb5a74d75be5ff477eb7def037902e0af184d05d6e576b4dfae173bf68eeb6abb606f204c15e30973b4dcad769d35d6f976bb5e6d57bbc5b80781b6612e769b6daed379b85eeff77bf5bee57cb800af373bde82eb6dbb5a6f570bddfb4775b7ddb037900e0af17fd05d6e576b4dfae17bbfdeefd6fb9606e000c15cf09a0badb6ed69:ℕ) >>> (9*i)) &&& 511

private def edges5 (i : ℕ) : ℕ := ((0xb454ed151b453ed14eb4556d154b454ad150b4536d165b458ed161b4582d167b459ad164b458ad15fb4572d15ab4562d157b457ad15db456ed159b455ad14ab4522d146b4516d14cb452ed149b451ed1447a5a1eb687b5a1f1687d5a1f76879da1ef687cda1fb687f5a1ff6880da20768825a1f968805a20568835a20f68845a21568865a21b6882da2136885da21f68885a2236889da22b688b5a21d68895a229688c5a233688d5a239688f5a23f688bda237688eda24368915a2476892da24f68945a24168925a24d68955a25768965a25d68985a2636894da25b6897da267689a5a26b689bda273689d5a265689b5a271689e5a27b689f5a28168a15a287689dda27f68a0da00368015a0076802da00f68045a00168025a00d68055a01768065a01d68085a0236804da01b6807da027680a5a02b680bda033680d5a025680b5a031680e5a03b680f5a04168115a047680dda03f6810da04b68135a04f6814da05768165a04968145a05568175a05f68185a065681a5a06b6816da0636819da06f681c5a073681dda07b681f5a06d681d5a07968205a08368215a08968235a08f681fda0876822da09368255a0976826da09f68285a09168265a09d6851da1496852da14f6854da15568515a14d68545a1596856da15d68585a1656859da1576857da163685ada16d685bda173685dda179685a5a171685d5a17d685fda18168615a1896862da17b6860da1876863da1916864da1976866da19d68635a19568665a1a16868da1a5686a5a1ad686bda19f6869da1ab686cda1b5686dda1bb686fda1c1686c5a1b9686f5a1c56871da1c968735a1d16874da1c36872da1cf6875da1d96876da1df6878da1e568755a1dd68785a0a56829da0a9682b5a0b1682cda0a3682ada0af682dda0b9682eda0bf6830da0c5682d5a0bd68305a0c96832da0cd68345a0d56835da0c76833da0d36836da0dd6837da0e36839da0e968365a0e168395a0ed683bda0f1683d5a0f9683eda0eb683cda0f7683fda1016840da1076842da10d683f5a10568425a1116844da11568465a11d6847da10f6845da11b6848da1256849da12b684bda13168485a129684b5a135684dda139684f5a1416850da133684eda13f68:ℕ) >>> (9*i)) &&& 511

private def graph5 : Graph := graphOf 360 edges5

private theorem part5_0 : span (lift graph4 19) graph5 tags5 40 0 64 := window_sound (len:=64) (by decide +kernel)
private theorem part5_64 : span (lift graph4 19) graph5 tags5 40 64 128 := window_sound (len:=64) (by decide +kernel)
private theorem part5_128 : span (lift graph4 19) graph5 tags5 40 128 192 := window_sound (len:=64) (by decide +kernel)
private theorem part5_192 : span (lift graph4 19) graph5 tags5 40 192 256 := window_sound (len:=64) (by decide +kernel)
private theorem part5_256 : span (lift graph4 19) graph5 tags5 40 256 320 := window_sound (len:=64) (by decide +kernel)
private theorem part5_320 : span (lift graph4 19) graph5 tags5 40 320 384 := window_sound (len:=64) (by decide +kernel)
private theorem part5_384 : span (lift graph4 19) graph5 tags5 40 384 448 := window_sound (len:=64) (by decide +kernel)
private theorem part5_448 : span (lift graph4 19) graph5 tags5 40 448 512 := window_sound (len:=64) (by decide +kernel)
private theorem part5_512 : span (lift graph4 19) graph5 tags5 40 512 576 := window_sound (len:=64) (by decide +kernel)
private theorem part5_576 : span (lift graph4 19) graph5 tags5 40 576 640 := window_sound (len:=64) (by decide +kernel)
private theorem part5_640 : span (lift graph4 19) graph5 tags5 40 640 704 := window_sound (len:=64) (by decide +kernel)
private theorem part5_704 : span (lift graph4 19) graph5 tags5 40 704 768 := window_sound (len:=64) (by decide +kernel)
private theorem part5_768 : span (lift graph4 19) graph5 tags5 40 768 832 := window_sound (len:=64) (by decide +kernel)
private theorem part5_832 : span (lift graph4 19) graph5 tags5 40 832 896 := window_sound (len:=64) (by decide +kernel)
private theorem part5_896 : span (lift graph4 19) graph5 tags5 40 896 960 := window_sound (len:=64) (by decide +kernel)
private theorem part5_960 : span (lift graph4 19) graph5 tags5 40 960 1024 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1024 : span (lift graph4 19) graph5 tags5 40 1024 1088 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1088 : span (lift graph4 19) graph5 tags5 40 1088 1152 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1152 : span (lift graph4 19) graph5 tags5 40 1152 1216 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1216 : span (lift graph4 19) graph5 tags5 40 1216 1280 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1280 : span (lift graph4 19) graph5 tags5 40 1280 1344 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1344 : span (lift graph4 19) graph5 tags5 40 1344 1408 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1408 : span (lift graph4 19) graph5 tags5 40 1408 1472 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1472 : span (lift graph4 19) graph5 tags5 40 1472 1536 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1536 : span (lift graph4 19) graph5 tags5 40 1536 1600 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1600 : span (lift graph4 19) graph5 tags5 40 1600 1664 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1664 : span (lift graph4 19) graph5 tags5 40 1664 1728 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1728 : span (lift graph4 19) graph5 tags5 40 1728 1792 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1792 : span (lift graph4 19) graph5 tags5 40 1792 1856 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1856 : span (lift graph4 19) graph5 tags5 40 1856 1920 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1920 : span (lift graph4 19) graph5 tags5 40 1920 1984 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1984 : span (lift graph4 19) graph5 tags5 40 1984 2048 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2048 : span (lift graph4 19) graph5 tags5 40 2048 2112 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2112 : span (lift graph4 19) graph5 tags5 40 2112 2176 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2176 : span (lift graph4 19) graph5 tags5 40 2176 2240 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2240 : span (lift graph4 19) graph5 tags5 40 2240 2304 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2304 : span (lift graph4 19) graph5 tags5 40 2304 2368 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2368 : span (lift graph4 19) graph5 tags5 40 2368 2432 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2432 : span (lift graph4 19) graph5 tags5 40 2432 2496 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2496 : span (lift graph4 19) graph5 tags5 40 2496 2560 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2560 : span (lift graph4 19) graph5 tags5 40 2560 2624 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2624 : span (lift graph4 19) graph5 tags5 40 2624 2688 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2688 : span (lift graph4 19) graph5 tags5 40 2688 2752 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2752 : span (lift graph4 19) graph5 tags5 40 2752 2816 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2816 : span (lift graph4 19) graph5 tags5 40 2816 2880 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2880 : span (lift graph4 19) graph5 tags5 40 2880 2944 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2944 : span (lift graph4 19) graph5 tags5 40 2944 3008 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3008 : span (lift graph4 19) graph5 tags5 40 3008 3072 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3072 : span (lift graph4 19) graph5 tags5 40 3072 3136 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3136 : span (lift graph4 19) graph5 tags5 40 3136 3200 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3200 : span (lift graph4 19) graph5 tags5 40 3200 3264 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3264 : span (lift graph4 19) graph5 tags5 40 3264 3328 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3328 : span (lift graph4 19) graph5 tags5 40 3328 3392 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3392 : span (lift graph4 19) graph5 tags5 40 3392 3456 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3456 : span (lift graph4 19) graph5 tags5 40 3456 3520 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3520 : span (lift graph4 19) graph5 tags5 40 3520 3584 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3584 : span (lift graph4 19) graph5 tags5 40 3584 3648 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3648 : span (lift graph4 19) graph5 tags5 40 3648 3712 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3712 : span (lift graph4 19) graph5 tags5 40 3712 3776 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3776 : span (lift graph4 19) graph5 tags5 40 3776 3840 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3840 : span (lift graph4 19) graph5 tags5 40 3840 3904 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3904 : span (lift graph4 19) graph5 tags5 40 3904 3968 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3968 : span (lift graph4 19) graph5 tags5 40 3968 4032 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4032 : span (lift graph4 19) graph5 tags5 40 4032 4096 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4096 : span (lift graph4 19) graph5 tags5 40 4096 4160 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4160 : span (lift graph4 19) graph5 tags5 40 4160 4224 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4224 : span (lift graph4 19) graph5 tags5 40 4224 4288 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4288 : span (lift graph4 19) graph5 tags5 40 4288 4352 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4352 : span (lift graph4 19) graph5 tags5 40 4352 4416 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4416 : span (lift graph4 19) graph5 tags5 40 4416 4480 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4480 : span (lift graph4 19) graph5 tags5 40 4480 4544 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4544 : span (lift graph4 19) graph5 tags5 40 4544 4608 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4608 : span (lift graph4 19) graph5 tags5 40 4608 4672 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4672 : span (lift graph4 19) graph5 tags5 40 4672 4736 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4736 : span (lift graph4 19) graph5 tags5 40 4736 4800 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4800 : span (lift graph4 19) graph5 tags5 40 4800 4864 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4864 : span (lift graph4 19) graph5 tags5 40 4864 4928 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4928 : span (lift graph4 19) graph5 tags5 40 4928 4992 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4992 : span (lift graph4 19) graph5 tags5 40 4992 5056 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5056 : span (lift graph4 19) graph5 tags5 40 5056 5120 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5120 : span (lift graph4 19) graph5 tags5 40 5120 5184 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5184 : span (lift graph4 19) graph5 tags5 40 5184 5248 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5248 : span (lift graph4 19) graph5 tags5 40 5248 5312 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5312 : span (lift graph4 19) graph5 tags5 40 5312 5376 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5376 : span (lift graph4 19) graph5 tags5 40 5376 5440 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5440 : span (lift graph4 19) graph5 tags5 40 5440 5504 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5504 : span (lift graph4 19) graph5 tags5 40 5504 5568 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5568 : span (lift graph4 19) graph5 tags5 40 5568 5632 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5632 : span (lift graph4 19) graph5 tags5 40 5632 5696 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5696 : span (lift graph4 19) graph5 tags5 40 5696 5760 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5760 : span (lift graph4 19) graph5 tags5 40 5760 5824 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5824 : span (lift graph4 19) graph5 tags5 40 5824 5888 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5888 : span (lift graph4 19) graph5 tags5 40 5888 5952 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5952 : span (lift graph4 19) graph5 tags5 40 5952 6016 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6016 : span (lift graph4 19) graph5 tags5 40 6016 6080 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6080 : span (lift graph4 19) graph5 tags5 40 6080 6144 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6144 : span (lift graph4 19) graph5 tags5 40 6144 6208 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6208 : span (lift graph4 19) graph5 tags5 40 6208 6272 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6272 : span (lift graph4 19) graph5 tags5 40 6272 6336 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6336 : span (lift graph4 19) graph5 tags5 40 6336 6400 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6400 : span (lift graph4 19) graph5 tags5 40 6400 6464 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6464 : span (lift graph4 19) graph5 tags5 40 6464 6528 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6528 : span (lift graph4 19) graph5 tags5 40 6528 6592 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6592 : span (lift graph4 19) graph5 tags5 40 6592 6656 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6656 : span (lift graph4 19) graph5 tags5 40 6656 6720 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6720 : span (lift graph4 19) graph5 tags5 40 6720 6784 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6784 : span (lift graph4 19) graph5 tags5 40 6784 6848 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6848 : span (lift graph4 19) graph5 tags5 40 6848 6912 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6912 : span (lift graph4 19) graph5 tags5 40 6912 6976 := window_sound (len:=64) (by decide +kernel)
private theorem part5_6976 : span (lift graph4 19) graph5 tags5 40 6976 7040 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7040 : span (lift graph4 19) graph5 tags5 40 7040 7104 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7104 : span (lift graph4 19) graph5 tags5 40 7104 7168 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7168 : span (lift graph4 19) graph5 tags5 40 7168 7232 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7232 : span (lift graph4 19) graph5 tags5 40 7232 7296 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7296 : span (lift graph4 19) graph5 tags5 40 7296 7360 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7360 : span (lift graph4 19) graph5 tags5 40 7360 7424 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7424 : span (lift graph4 19) graph5 tags5 40 7424 7488 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7488 : span (lift graph4 19) graph5 tags5 40 7488 7552 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7552 : span (lift graph4 19) graph5 tags5 40 7552 7616 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7616 : span (lift graph4 19) graph5 tags5 40 7616 7680 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7680 : span (lift graph4 19) graph5 tags5 40 7680 7744 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7744 : span (lift graph4 19) graph5 tags5 40 7744 7808 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7808 : span (lift graph4 19) graph5 tags5 40 7808 7872 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7872 : span (lift graph4 19) graph5 tags5 40 7872 7936 := window_sound (len:=64) (by decide +kernel)
private theorem part5_7936 : span (lift graph4 19) graph5 tags5 40 7936 8000 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8000 : span (lift graph4 19) graph5 tags5 40 8000 8064 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8064 : span (lift graph4 19) graph5 tags5 40 8064 8128 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8128 : span (lift graph4 19) graph5 tags5 40 8128 8192 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8192 : span (lift graph4 19) graph5 tags5 40 8192 8256 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8256 : span (lift graph4 19) graph5 tags5 40 8256 8320 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8320 : span (lift graph4 19) graph5 tags5 40 8320 8384 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8384 : span (lift graph4 19) graph5 tags5 40 8384 8448 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8448 : span (lift graph4 19) graph5 tags5 40 8448 8512 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8512 : span (lift graph4 19) graph5 tags5 40 8512 8576 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8576 : span (lift graph4 19) graph5 tags5 40 8576 8640 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8640 : span (lift graph4 19) graph5 tags5 40 8640 8704 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8704 : span (lift graph4 19) graph5 tags5 40 8704 8768 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8768 : span (lift graph4 19) graph5 tags5 40 8768 8832 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8832 : span (lift graph4 19) graph5 tags5 40 8832 8896 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8896 : span (lift graph4 19) graph5 tags5 40 8896 8960 := window_sound (len:=64) (by decide +kernel)
private theorem part5_8960 : span (lift graph4 19) graph5 tags5 40 8960 9024 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9024 : span (lift graph4 19) graph5 tags5 40 9024 9088 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9088 : span (lift graph4 19) graph5 tags5 40 9088 9152 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9152 : span (lift graph4 19) graph5 tags5 40 9152 9216 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9216 : span (lift graph4 19) graph5 tags5 40 9216 9280 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9280 : span (lift graph4 19) graph5 tags5 40 9280 9344 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9344 : span (lift graph4 19) graph5 tags5 40 9344 9408 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9408 : span (lift graph4 19) graph5 tags5 40 9408 9472 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9472 : span (lift graph4 19) graph5 tags5 40 9472 9536 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9536 : span (lift graph4 19) graph5 tags5 40 9536 9600 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9600 : span (lift graph4 19) graph5 tags5 40 9600 9664 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9664 : span (lift graph4 19) graph5 tags5 40 9664 9728 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9728 : span (lift graph4 19) graph5 tags5 40 9728 9792 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9792 : span (lift graph4 19) graph5 tags5 40 9792 9856 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9856 : span (lift graph4 19) graph5 tags5 40 9856 9920 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9920 : span (lift graph4 19) graph5 tags5 40 9920 9984 := window_sound (len:=64) (by decide +kernel)
private theorem part5_9984 : span (lift graph4 19) graph5 tags5 40 9984 10048 := window_sound (len:=64) (by decide +kernel)
private theorem part5_10048 : span (lift graph4 19) graph5 tags5 40 10048 10112 := window_sound (len:=64) (by decide +kernel)
private theorem part5_10112 : span (lift graph4 19) graph5 tags5 40 10112 10176 := window_sound (len:=64) (by decide +kernel)
private theorem part5_10176 : span (lift graph4 19) graph5 tags5 40 10176 10240 := window_sound (len:=64) (by decide +kernel)
private theorem part5_10240 : span (lift graph4 19) graph5 tags5 40 10240 10304 := window_sound (len:=64) (by decide +kernel)
private theorem part5_10304 : span (lift graph4 19) graph5 tags5 40 10304 10368 := window_sound (len:=64) (by decide +kernel)
private theorem part5_10368 : span (lift graph4 19) graph5 tags5 40 10368 10432 := window_sound (len:=64) (by decide +kernel)
private theorem part5_10432 : span (lift graph4 19) graph5 tags5 40 10432 10496 := window_sound (len:=64) (by decide +kernel)
private theorem part5_10496 : span (lift graph4 19) graph5 tags5 40 10496 10560 := window_sound (len:=64) (by decide +kernel)
private theorem part5_10560 : span (lift graph4 19) graph5 tags5 40 10560 10602 := window_sound (len:=42) (by decide +kernel)
private theorem checked5 : check (lift graph4 19) graph5 tags5 40=true := span_check (join (join (join (join (join (join (join (join part5_0 part5_64) (join part5_128 part5_192)) (join (join part5_256 part5_320) (join part5_384 part5_448))) (join (join (join part5_512 part5_576) (join part5_640 part5_704)) (join (join part5_768 part5_832) (join part5_896 part5_960)))) (join (join (join (join part5_1024 part5_1088) (join part5_1152 part5_1216)) (join (join part5_1280 part5_1344) (join part5_1408 part5_1472))) (join (join (join part5_1536 part5_1600) (join part5_1664 part5_1728)) (join (join part5_1792 part5_1856) (join part5_1920 part5_1984))))) (join (join (join (join (join part5_2048 part5_2112) (join part5_2176 part5_2240)) (join (join part5_2304 part5_2368) (join part5_2432 part5_2496))) (join (join (join part5_2560 part5_2624) (join part5_2688 part5_2752)) (join (join part5_2816 part5_2880) (join part5_2944 part5_3008)))) (join (join (join (join part5_3072 part5_3136) (join part5_3200 part5_3264)) (join (join part5_3328 part5_3392) (join part5_3456 part5_3520))) (join (join (join part5_3584 part5_3648) (join part5_3712 part5_3776)) (join (join part5_3840 part5_3904) (join part5_3968 part5_4032)))))) (join (join (join (join (join (join part5_4096 part5_4160) (join part5_4224 part5_4288)) (join (join part5_4352 part5_4416) (join part5_4480 part5_4544))) (join (join (join part5_4608 part5_4672) (join part5_4736 part5_4800)) (join (join part5_4864 part5_4928) (join part5_4992 part5_5056)))) (join (join (join (join part5_5120 part5_5184) (join part5_5248 part5_5312)) (join (join part5_5376 part5_5440) (join part5_5504 part5_5568))) (join (join (join part5_5632 part5_5696) (join part5_5760 part5_5824)) (join (join part5_5888 part5_5952) (join part5_6016 part5_6080))))) (join (join (join (join (join part5_6144 part5_6208) (join part5_6272 part5_6336)) (join (join part5_6400 part5_6464) (join part5_6528 part5_6592))) (join (join (join part5_6656 part5_6720) (join part5_6784 part5_6848)) (join (join part5_6912 part5_6976) (join part5_7040 part5_7104)))) (join (join (join (join part5_7168 part5_7232) (join part5_7296 part5_7360)) (join (join part5_7424 part5_7488) (join part5_7552 part5_7616))) (join (join (join part5_7680 part5_7744) (join part5_7808 part5_7872)) (join (join part5_7936 part5_8000) (join part5_8064 part5_8128))))))) (join (join (join (join (join (join part5_8192 part5_8256) (join part5_8320 part5_8384)) (join (join part5_8448 part5_8512) (join part5_8576 part5_8640))) (join (join (join part5_8704 part5_8768) (join part5_8832 part5_8896)) (join (join part5_8960 part5_9024) (join part5_9088 part5_9152)))) (join (join (join (join part5_9216 part5_9280) (join part5_9344 part5_9408)) (join (join part5_9472 part5_9536) (join part5_9600 part5_9664))) (join (join (join part5_9728 part5_9792) (join part5_9856 part5_9920)) (join (join part5_9984 part5_10048) (join part5_10112 part5_10176))))) (join (join (join part5_10240 part5_10304) (join part5_10368 part5_10432)) (join part5_10496 part5_10560))))

private theorem unique_label : deterministic graph5=true := by decide +kernel

/-- Every infinite coprime trajectory for the two allowed exponent jumps
has an eventually periodic word. -/
theorem periodic_if_missing (u p : ℕ→ℕ) (j : ∀i,u i=1 ∨ u i=5)
    (step : ∀i,p (i+1)+1=2^(u i)*p i) (safe : ∀i,Nat.Coprime (p i) 323323) :
    (∀i,¬(u i=1 ∧ u (i+1)=1 ∧ u (i+2)=5 ∧ u (i+3)=5)) →
    ∃N T, 0<T ∧ ∀i,u (N+i+T)=u (N+i) := by
  intro missing
  let f (i : ℕ) := decide (u i=5)
  have move (i : ℕ) : p (i+1)+1=multiplier (f i)*p i := by
    rcases j i with h|h <;> simpa [f,h,multiplier] using step i
  have allowed (q : ℕ) (prime : q.Prime) (div : q∣323323) (i : ℕ) : p i%q≠0 := by
    intro eq
    have d := Nat.dvd_of_mod_eq_zero eq
    have z := Nat.dvd_gcd d div
    rw [(safe i).gcd_eq_one] at z
    exact prime.not_dvd_one z
  have absent (i : ℕ) : ¬(f i=false ∧ f (i+1)=false ∧ f (i+2)=true ∧ f (i+3)=true) := by
    intro ⟨h0,h1,h2,h3⟩
    simp [f] at h0 h1 h2 h3
    exact missing i ⟨(j i).resolve_right h0,(j (i+1)).resolve_right h1,h2,h3⟩
  have path0 := prefix_trace f absent
  have path1 := compress checked1 (lift_trace path0 (by decide : 0<7) (allowed 7 (by norm_num) (by decide)) move)
  have path2 := compress checked2 (lift_trace path1 (by decide : 0<11) (allowed 11 (by norm_num) (by decide)) move)
  have path3 := compress checked3 (lift_trace path2 (by decide : 0<13) (allowed 13 (by norm_num) (by decide)) move)
  have path4 := compress checked4 (lift_trace path3 (by decide : 0<17) (allowed 17 (by norm_num) (by decide)) move)
  have path5 := compress checked5 (lift_trace path4 (by decide : 0<19) (allowed 19 (by norm_num) (by decide)) move)
  obtain ⟨N,T,tpos,per⟩ := trace_periodic unique_label path5
  refine ⟨N,T,tpos,fun i => ?_⟩
  have z := per i
  rcases j (N+i+T) with a|a <;> rcases j (N+i) with b|b <;> simp_all [f]
end OneFiveBlock

namespace OneFiveLocal

private theorem thirty :
    (List.range 31).all (fun r => !(OneFiveRun.survives 31 r (List.replicate 30 true)))=true := by
  decide +kernel

/-- On any tail of primes above 181, a 5 occurs within the next 179 jumps,
a 1 occurs within 30, and the block 1,1,5,5 occurs somewhere on that tail. -/
theorem necessary (p u : ℕ→ℕ) (prime : ∀i,(p i).Prime)
    (large : ∀i,181<p i) (j : ∀i,u i=1 ∨ u i=5)
    (step : ∀i,p (i+1)+1=2^(u i)*p i) :
    (∃k<179,u k=5) ∧ (∃k<30,u k=1) ∧
      ∃k,u k=1 ∧ u (k+1)=1 ∧ u (k+2)=5 ∧ u (k+3)=5 := by
  have oddPrime (i : ℕ) : 2<p i := by have := large i;omega
  have pos (i : ℕ) : 0<u i := by rcases j i with h|h <;> omega
  let f (i : ℕ) := decide (u i=5)
  have hm (i : ℕ) : p (i+1)+1=OneFiveRun.mult (f i)*p i := by
    rcases j i with h|h <;> simpa [f,h,OneFiveRun.mult] using step i
  have notdiv (i r : ℕ) (a : 0<r) (b : r≤181) : ¬ p i ∣ r := by
    intro z
    have := Nat.le_of_dvd a z
    have := large i
    omega
  have safe (i : ℕ) : (p i).Coprime 323323 := by
    rw [show 323323=7*11*13*17*19 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' constructor
    all_goals exact (prime i).coprime_iff_not_dvd.mpr (notdiv i _ (by decide) (by decide))
  refine ⟨?_,?_,?_⟩
  · by_contra! absent
    have allone := OneFiveRun.forced_prime_tail p u prime large j step
      (fun i hi=>(j i).resolve_right (absent i hi))
    exact PrimeRayPeriod.no_eventually_periodic p u prime oddPrime pos step
      ⟨0,1,by decide,fun i=>by rw [allone,allone]⟩
  · by_contra! absent
    have hs (i : ℕ) : p i%31≠0 := by
      intro h
      have z := (Nat.dvd_prime (prime i)).mp (Nat.dvd_of_mod_eq_zero h)
      have := large i
      omega
    have march : OneFiveRun.Matches f 0 (List.replicate 30 true) := by
      intro ⟨k,hk⟩
      have lt : k<30 := by simpa using hk
      have a := (j k).resolve_left (absent k lt)
      rw [List.getElem_replicate]
      simp [f,a]
    have H := OneFiveRun.survives_sound (by decide : 0<31) hs hm march
    have T := List.all_eq_true.mp thirty _ (List.mem_range.mpr (Nat.mod_lt (p 0) (by decide)))
    rw [H] at T
    contradiction
  · by_contra absent
    apply PrimeRayPeriod.no_eventually_periodic p u prime oddPrime pos step
    exact OneFiveBlock.periodic_if_missing u p j step safe (fun i =>fun h=>absent ⟨i,h⟩)

/-- Every sufficiently late tail of an infinite prime ray would obey all three
restrictions at once. -/
theorem every_tail (p u : ℕ→ℕ) (prime : ∀i,(p i).Prime) (oddPrime : ∀i,2<p i)
    (j : ∀i,u i=1 ∨ u i=5) (step : ∀i,p (i+1)+1=2^(u i)*p i)
    (N : ℕ) (hN : 181≤N) :
    (∃k<179,u (N+k)=5) ∧ (∃k<30,u (N+k)=1) ∧
      ∃k,u (N+k)=1 ∧ u (N+k+1)=1 ∧ u (N+k+2)=5 ∧ u (N+k+3)=5 := by
  have pos (i : ℕ) : 0<u i := by rcases j i with h|h <;> omega
  have grow := PrimeRayPeriod.grows p u oddPrime pos step
  have bound (i : ℕ) : i+2<p i := by induction i with
    | zero => simpa using oddPrime 0
    | succ i ih => have inc : p i<p (i+1) := grow (Nat.lt_succ_self i);omega
  simpa [Nat.add_assoc] using necessary (fun i=>p (N+i)) (fun i=>u (N+i))
    (fun i=>prime _) (fun i=>by have := bound (N+i);omega) (fun i=>j _)
    (fun i=>by simpa [Nat.add_assoc] using step (N+i))

end OneFiveLocal
