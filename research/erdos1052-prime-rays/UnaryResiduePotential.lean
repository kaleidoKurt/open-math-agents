import UnaryJumpSieve
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.SetTheory.Ordinal.Rank

/-! A finite obstruction to arbitrarily long walks with multipliers 8 and 128
at residues coprime to 7·11·13·17·19·127·8191. The first five primes and
their certified rank tables come from UnaryJumpSieve by kaleidoKurt’s team,
following ubuwaits’s work on unary prime paths. The five-prime table
declarations are included below because they are private to the original module.
All graph compression lemmas are imported directly from that module.

The two additional primes force one visit to a forbidden residue on each
of the two remaining cycles. No primality of the vertices themselves is required.
-/


/-! The four label phases of the five-prime 39-vertex graph. -/
namespace UnaryFourLabels
open UnaryJumpSieve

def core : Graph := ⟨4,fun x b =>
  match x,b with
  | 0,true => 0
  | 1,false => 2
  | 2,true => 3
  | 3,false => 1
  | _,_ => 4⟩

private theorem table : ∀ t : Fin 4, ∀ b : Bool, core.edge t b<4 →
    (t.val=0 ∧ b=true ∧ core.edge t b=0) ∨ (t.val=1 ∧ b=false ∧ core.edge t b=2) ∨
    (t.val=2 ∧ b=true ∧ core.edge t b=3) ∨ (t.val=3 ∧ b=false ∧ core.edge t b=1) := by
  decide +kernel

theorem shapes {f : ℕ→Bool} (trace : Traces core f) :
    (∃N,∀i,f (N+i)=true) ∨
    ∃N,∀i,f (N+3*i)=false ∧ f (N+3*i+1)=true ∧ f (N+3*i+2)=false := by
  obtain ⟨x,N,hx⟩ := trace
  have rows (i : ℕ) (hi : N ≤ i) := table ⟨x i,(hx i hi).1⟩ (f i)
    (show core.edge (x i) (f i)<4 by rw [(hx i hi).2];exact (hx _ (by omega)).1)
  have move (i : ℕ) (hi : N ≤ i) :
      (x i=0 → f i=true ∧ x (i+1)=0) ∧ (x i=1 → f i=false ∧ x (i+1)=2) ∧
      (x i=2 → f i=true ∧ x (i+1)=3) ∧ (x i=3 → f i=false ∧ x (i+1)=1) := by
    have cases := rows i hi
    dsimp only at cases
    rw [(hx i hi).2] at cases
    grind
  by_cases zero : x N=0
  · left
    have stay (i) : x (N+i)=0 := by
      induction i with
      | zero => simpa using zero
      | succ i ih => exact ((move (N+i) (by omega)).1 ih).2
    exact ⟨N,fun i => ((move (N+i) (by omega)).1 (stay i)).1⟩
  · right
    have size : x N<4 := (hx N le_rfl).1
    have start : ∃M,N ≤ M ∧ x M=1 := by
      rcases (show x N=1 ∨ x N=2 ∨ x N=3 by omega) with h|h|h
      · exact ⟨N,le_rfl,h⟩
      · have t := ((move N le_rfl).2.2.1 h).2
        exact ⟨N+2,by omega,((move (N+1) (by omega)).2.2.2 t).2⟩
      · exact ⟨N+1,by omega,((move N le_rfl).2.2.2 h).2⟩
    obtain ⟨M,hm,xm⟩ := start
    have block (i : ℕ) (hi : N ≤ i) (one : x i=1) :
        f i=false ∧ f (i+1)=true ∧ f (i+2)=false ∧ x (i+3)=1 := by
      have a := (move i hi).2.1 one
      have b := (move (i+1) (by omega)).2.2.1 a.2
      have c := (move (i+2) (by omega)).2.2.2 b.2
      exact ⟨a.1,b.1,c⟩
    have cycleStart (j) : x (M+3*j)=1 := by
      induction j with
      | zero => simpa using xm
      | succ j ih =>
        have next := (block (M+3*j) (by omega) ih).2.2.2
        simpa only [Nat.mul_succ,Nat.add_assoc] using next
    refine ⟨M,fun i=>?_⟩
    have a := block (M+3*i) (by omega) (cycleStart i)
    exact ⟨a.1,a.2.1,a.2.2.1⟩
end UnaryFourLabels

namespace UnaryGraph39
open UnaryJumpSieve
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem lift_trace_mod {g : Graph} {f : ℕ→Bool} {p : ℕ→ℕ} {m : ℕ}
    (old : Traces g f) (mp : 0<m) (safe : ∀i,p i%m≠0)
    (step : ∀i,p (i+1)+1 ≡ multiplier (f i)*p i [MOD m]) : Traces (lift g m) f := by
  obtain ⟨x,N,hx⟩ := old
  let v (i : ℕ) := x i*m+p i%m
  refine ⟨v,N,?_⟩
  intro i hi
  have cur := hx i hi
  have later := hx (i+1) (by omega)
  have rem := Nat.mod_lt (p i) mp
  have nxt : nextMod m (p i%m) (f i)=p (i+1)%m := by
    have hs := (step i).symm.add_right (m-1)
    have eq : p (i+1)+1+(m-1)=p (i+1)+m := by omega
    rw [eq] at hs
    change _ = _ at hs
    have congr := ((Nat.ModEq.refl (multiplier (f i))).mul (Nat.mod_modEq (p i) m)).add_right (m-1)
    change _ = _ at congr
    unfold nextMod
    rw [congr,hs,Nat.add_mod_right]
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

private def graphOf (size : ℕ) (entries : ℕ → ℕ) : Graph :=
  ⟨size,fun x b => entries (2*x+b.toNat)⟩

private def tags1 (i : ℕ) : ℕ := ((0x8432106:ℕ) >>> (4*i)) &&& 15

private def edges1 (i : ℕ) : ℕ := ((0xbaa1405:ℕ) >>> (3*i)) &&& 7

private def graph1 : Graph := graphOf 5 edges1

private theorem checked1 : check (lift initial 7) graph1 tags1 2=true := by decide +kernel

private def tags2 (i : ℕ) : ℕ := ((0x2859c9155139d2858a236d84503ce9e662835a30b88a2481d8a066458048c30816207987596dc7c0698:ℕ) >>> (6*i)) &&& 63

private def edges2 (i : ℕ) : ℕ := ((0xb0bb83125c4fba6ebbb6e7b9277b8e86b0657a959755cf76dd175dc17:ℕ) >>> (5*i)) &&& 31

private def graph2 : Graph := graphOf 23 edges2

private theorem checked2 : check (lift graph1 11) graph2 tags2 14=true := by decide +kernel

private def tags3 (i : ℕ) : ℕ := ((0xe8daddd3d2d1d0cfcee7dae5cde6d6ccd5e8d5cbcac9d8dcc8c7e7c6c5c4c3d6c2d5e8d7c1c0bfe6dabebde7bcbbbab9d6b8d5e8d8dcb7b6e6b5e5e4e7d6b4b3b2d5b1d5e8b0dee5afe6aeadace7e3abaaa9d6a8d5e8d5a7a6a5d8a4a3e7a2a1a0e69fdc9ed5e8d59dd99cd8d7dbe79be5e4e69ad699d5e8d598e297d9d7dde7969594e693d6e4d5e8d5929190db8f8ee78d8c8be68ad789d5e8d5888786d6858483e3828180dcd87fd5e8d9d7dd7e7d7c7b7ae7d67978e6d5e5d5ded5777675d674737271706f6edad7d8d5e8d86d6c6b6a696867e7d9666564db63d5e8dbe562e661605fe75e5d5c5b5ad759d5e858e4df57e6565554e7d7535251d550d5e8d64f4e4d4c4b4a494847464544da43d5e8dad7d842de4140e73fd63ee63dd53cd5e8d9da3b3a3938373635dc343332d531d5e8d7302f2e2d2c2b2a29db282726d525d5e8d624232221201fddd7d91e1d1cd51bd5e81ad8e519e0181716e7d6151413d512d5e8d611100f0e0d0cdbd7d80bd90ad509d5db08d7d807d9060504dad6030201d500d5:ℕ) >>> (8*i)) &&& 255

private def edges3 (i : ℕ) : ℕ := ((0xd49934d43bd433d43a9a329c319d369bd48ed489d48fd48ad490d491d48bd492d48cd48dd4a3119e0ba40f9f0aa5d4a60da009a70ca1d4a230d428d427d42cd425d42bd42ad41ad415d414d4199313971894129817951696d45fd459d460d461d45ad45bd462d45cd45dd45ed473d474d46ed470d471d484d485d480d487d481d482d44ad443d44bd44cd444d445d44ed446d447d448d42bd425d42cd42dd426d42ed42fd428d430d429b4d4b7d4b3d4b6d4b2d4b5d4b1d4d41fd41bd420d421d41cd422d41dd423d41ed424bc40c13cbb41c0d4bad4bf3db942d43eb8d4bed4bd3fd409d3d4cd0ed20ad1d4d410d00bcc11cfd4ced4b0d4abd4aad4afd4a9d4aed4a8d4add4acd4c637cb31c538cad4c439c932c33ad433d43bd434c2d4c8d4c73579d478d47ed47dd47cd47bd47ad46dd466d46cd465d46bd464d46ad469d463d468d467d447d44fd446d44ed445d44dd444d44cd44bd443d44ad449d482d488d481d487d480d486d485d47fd484d483d458d453d452d457d451d456d450d455d454d470d477d46fd476d46ed475d474d473d472d408d403d402d407d401d406d400d405d404d4:ℕ) >>> (8*i)) &&& 255

private def graph3 : Graph := graphOf 212 edges3

private theorem checked3 : check (lift graph2 17) graph3 tags3 13=true := by decide +kernel

private def tags4 (i : ℕ) : ℕ := ((0x984ce592b98cd6692e97caa7f329769e6129944da7b2e93e965fa4a04bb4f41c8e12679c9749a712fd24f25da7a1e833b36afcbb29a597e92792ed3d47039b996734733d2c9749329769ea77e924db173791e9645509bcbb4fa2c8c866d9a9dc834b59d269a5d3e99e833b36ce68ef5a58fe92872ed3cc2ed7a8f4c7392e97d1a6938974c23b45b0cc63938974bf331b9f4bb4f30b9d923531ce4ba5f489a4ee5d30b9d0eef318ccd65d2fcce8e7d2ed3cef2d6ac4dcf232e97e27474e9769e313ecee8b339c974bf338cd34ba6117994fe63169c4ba5f9ac0d0a5d379bd562b348a52e5d2fbb44f4d2e9bc4b4b7d9a5d2932e97de623a6974ea6133884d26339974be6d379e4bb4f30aa67b3f3687cba5f849ae9a5da799e970f9f874cb29a4ca4da632ed3ccea10dbdcca190bd142a69379769e67a5bbce26f3a9de8a6d40994bb4f33d2c273b08ae4ef45949ccfa5d539855a0f8e834165d2fc0ce6752ed3ccf4ba0d165f3793d268f35329769e67528240e053a80e8a013d994bb4f33a13fe6afebc4d34541cd4ca5da799cdb419fbebf65d2fd1e2b4d2ed3e4b4b35a1cfa5cfcd24be63309769e77a5bce829d2e7de925efad34bb4ef9d2e327d94975b7492fbb69a5d31984de73339e4b9f13297cd2752ed3cce6f7cd05325d80d24bef3a6974cf05a5cee8b1f2e7be925ef6d34ba63309a683453897646652fcce9a5d38984da653398cba6af597cd26f2ed3cc34b509cd6a5da47a4bf47a69755a6136a74e7412ed23ce5fa3d34bb4f9fd2e8667a0ced45e59ed1e9a5da79b6974333d0676a6f1a5e8f4d2ed3e7f4b509b6833ba47867b47a69755a6da5d0e8b4157d23be9ba3d34bb4f9f9ce8745a0ced4ddd9ed1e9a5d5499e9743a2d051748ed9be8f4d2ed3cfdd9329ccc5d72ed33aa79349769f1b8097ba672e897549cf38aacbb4f9cc9ccab73d734bb4ce59c6925d319bb925ee39b38a5d41984ce6b2ed3e7b072f70e973b2ed34d669539769f3da2993834b9f9769af9899acbaa730a04caef3199cba5edfcccd25da7b0e8a659a98e7e5da6cb6668b2ea0cc26b329ccc6672e97cda7f34974eb3d9397cc6618697699bd35a1cbb4f30ac4ca75319d4ba5f99d1cde5da798376653698b725d2fc553efb2ed3cc1b732d14c7392e97e6f479f9769e60da9968a639a974be6da3c04bacf306ccca67316c4ba5f349f35e5da7985326b569c6825d2fcfe8a712ed3cc29535ce4e3412e97e7f45a49769e613699512633f974bf3fa2d24ba7130cee7b39a5a6cba5f9fd14d25da7986773d9cd2d3e5d2fcfe8a792ed3cc33b9ece697412e97e7f45a49769e67759b52b4ad6974d9aad4aa4bb4fa1cc34f37a5ce4bb4d98c5cf65da7c46227590a6da65da6b968b2b2e98b4a8f2fcdceac72ed34c26772974c5a34597e6e6f799769a6133bacba63339acbe713b684ba73309b4ca5da799de19f48d2df25d36b9b3b492ed3cc332cd9bd067d2e97b3301319769e6198b94d27b76974bd97a2a14bb4f30cc32a6f3db04ba5ec9645125da763cce5fa0c1b1a5da5c26834d2ed3b170f2fa64ceef2e9bb133d9c974ca673197cf26134974de75a39ccbb4f9bcf4bf3f739a4bb4b37cf5265da7aab0e5f9f9bcd25da59be7a972ed3cc9852fa163a632ed2cc27f389769d839897e7f399c976971fa0ce4bb4f9b604be9d3b5fcbb4abecf6725da7a1e7a5f3e5ecc65da59867a6b2e992f2632f9dcc1772e9a2eac9a6974ee60b99ecea632e9acce5f349c4ba63305c4fe6d93974cb4b2fa269a5da7986069b7d9a4baf5a597e86712ed3cc16f4fbd4f25cb6d2cbf43a69769e60b5c867b072e5a6965fa3d34bb4f30b76571ab3975df4b2f9fe9a5da79864a73a198cbb353397e8e6b2e9ccca672f9e4da632ed2cc27d359769f20b297cca67319750661449a4bb4eb1d2cbe653398cbb4130a05165d399ae265eb0bccc65da0985395f2ed3ce55d2f9ccda632ed04c345579769e7aad97ab15731976826150d34ba6d3299cbd54a998cbacd309eaa25da7c2cd65f8653cc65da2986894d2ed3dd74b2f9ccda632ed04c347a69769f3d9a97e473d319768a61a252cba77825228d45319fcea6ca1c7d5e5da7c2a826f9f98e4a6da54fe82ab2e9ae932998d0cd2779bd2e7347a6974cb2b954f622692e9be9667a0d34ba669d4e26d3534974fb473b4cd4e5da74c25e66969a5466ba34adf2a32ed3a52e093494d32f9bd1de71f439769e6d8397cc6614f9768ef97f994bb4fa497dfb43349762e6091d04de5d339bcf271789a4ba83a39dce74d2ed3e55208f474d2833ad1d773da69769eec8d97cca67319754a61989fcba668c97cd917349750261359922a5da7ad2273688d1cc74ba69e4df252ed3ce10f3e434ce63a5d34c27685974f66084cee16852ed2ce65f34c94bb4f389acbe653398cba81309f4d25da7cce56c19ea24c74ba698663432ed3a0ef79dcf4d263a5d369311a1974cd0534cee72a52ed2e9b4933c14ba708140630ff54975474d389bdfe5d38984da653398cba6a7e97cd26f2ed3e7f4ba1a8e825da43ee7a6fa69769e9da5d0e8a6f2ed21f2b1a3d34bb4f30d2d6ea33197690f72f9d69a5da7cfd5343a2d04bb487acf68e752ed3cc34ba1a7cc65da43ccbe75379769e71a5d0e8a692ed21e28da3d34bb4f9fa968745a097690ef9e9a69a5da7a655343a29bcbb4876cf4d34d2ed3e6b2d9acf1d7358dd2e7747a69769e8f72995ef32749ae973a73bbcba879b989c8e270c060b458dd1e9a5d3fcd4bcdf62374b8db309ccca8d2ed3ddcd86b356527269d153343879769e92689919ea7359ae973a66ba4bb4f7ac2dd6fc6598993454a9ae9a5da79b18e5f5fa198a5da69e1872f2e9c4ccc12f2fd04bd2ed14f343979769e6c5d97cf6605c97696817fcc4ba7b3797cc8b731974e2613a9acd25d3fcd4bcb578ba4bb49309b4ca892ed3e2b2f74b5cf0b3a4d164b15979769e61782c65a632ea069a5f8eb7cba6d30cdcca753197692692fd164e5d39984da653e98cba6b3497cecaf2ed3cc26794a04c65d45d34be6e56974e6617b9ad3a632ed169a5f7ec14bb4f302acf6a1319768b4d2fbd9525da79814f099198cbb49a697e7ca52eac14677322860e5d909bd009e4e974cefb2f98cc26f2ec0692a132c24baac4d9bcca7186976874d93d01325d3825e326b7fd2cbb433197e8a612ed3e773935cce965da4d34f345959769e79429ace6712e9d6925f799ecbb4f349c4d49596976874d2fc4e5a5d549e4fe6a49244b88fa4979188b2ed3d7a77352265a5d9fd250886429754883369acd0812ebee92a43f1f4ba897ace4d47a3c9764349981ddc65da79ecbe85309a4bb49a31d0e73b2ed3e7b1c38cde6e5da4d366f3f979769e832f98cc26f2ed269b1b3e1bcbb4f9e9b66a6748976934d72cee765d359dce665339c4ba6d31978da612ed3e3b06351a6725da4d1e046732975166fa5d0e633f2e99cc65f90984ba8f3a190c461a5974ce632fb1cc25da7a68bf342ebc4bb49a39d0b4592ed3e4f4b3dbae2e5da4d18aed9a69769f3d36aa4ce952ed269a6d9d154bb4f4b148a2ed7b974db4732bfe1a5da7c84bf3b3013cbb43a6cee87332ed3e165f849809a5da1d309743349769c492f9e4c34b2ecfe98474f114bb4e2197cd260209767e7178a6e225d3698cbc3f30a24bb3fa6994ff492e9d4ee5f31984d25da49c4d67b329752a712fba4c34b2ecfe9a6ba2d24bb4e1e97cc6601d975966a1c9e4ca5d4c9c4be7130ab4bb3fa69ae84372e9ccc65f8f984ce5d40d34ca861a974e26136994ce632e9a8665f349bcba7130d2ccb4531974ec312fa869a5da7a3e966ba29ccbb481797e8f4d2ed3e7f4ba1d16825d380b4bea5a69769f3fa5d0e8b412e9a8565fa3a9cbb4f59d2ce3454f97690292fd1e9a5da7cfe9671a2a6cba6a1397e8eab2ed3cc34b32ae4c65d3b094bea5a6974ef3fa5d0e8b412ed20465fa3aacbb4f31978426186976934732c3cda5d3698cbe6f3099cba7fa6994f6692ed3cc65f37985da5da4d0cca75a6974d6632f9a4c3232ea2d0a653307cbb4f3197e86619f976934732c969a5d4698cbe6930074ba83a1994cf4d2ed3cc65f7a984da5d4fd0cc81b9497562632f9bcc2752ed2686653a064bb4f319782e613e975474332050265d38984da653398cba6a0897cd26f2e9c4c26d3299cc65d3503cbe6937974e26136994ce632e9a81a5f349bcba71309b4ca6731974d40b2f9a4de5d38984da653398cba6a0497cd26f2e9c4c26d3299cc65d3501cbe6937974e26136994ce632e9a80a5f349bcba71309b4ca6731974d4032f9a4de5d38984da653398cba6a0097cd26f2e:ℕ) >>> (9*i)) &&& 511

private def edges4 (i : ℕ) : ℕ := ((0x25ad796b625ad923cb4912d234b49f2d96b6880dc1fcb65add1e4b4772d96b6e5ad196b2a5ac996b225ad296b2e5ad396b365acc96b5a5ad596b525acf96b3a5ad096b865ade96b8a5ae306cb65ae496b9a5ae596ba25ae796ba65aeb05cb65aea054b65aec074b65adf96b80732d16cb45d2d15cb46d2d19cb4692d0ccb4292d09cb4312d094b42f2d08cb42d2d0acb65a8596a1a5a8796a065a7f96a025a8896a265a8a96a325a8b96a0a5a8396a365a8496abe5ab096a965aa696aa25aaa96aa65a67969a25a66969665a6f9696a5a5b969d25a73969725a5d969825a629698e5a61968d65a34968a25a29968aa5a37968e25a2c968ba5a2f968ea5a31968c25a327c4b5f92d7dcb5f52d7bcb5ed2d7ccb65a1a9687e5a21968825a1b9688a5a249688e5a1e968725a1d968965a269689e5a57834b60f2d82cb65a528794e1d2d804b6032d814b6092d81cb6152d859521b2d861565a587f4b5ff2d7ecb65a56844b6132d96826552d95cb6592d9003e432d93832512d94cb64d2d8f8424b2d914b6472d924b5eb2d784b5df2d7a4b5dd2d79cb5db2d794b5e32d8c4b65a3d8f0ee2d2d9692e2f2d8e4b63b2d8dcb65a4c8a4b62a4d89cb65a3e96906343f894b6232d9690a5a449690e5a4e969465a50969165a49884b6332d96929672d5ccb5712d5b4b56f2d5a4b56b2d50cb5472d514b5492d4fcb5412d48cb53d2d4dcb53b2d4ccb5352d4e4b51f2d474b5212d4acb5312d4b4b52f2d49cb5292d494b4bd2d2fcb4eb2d2ecb4b72d384b4e52d38cb4db2d374b4df2d34cb4d72d354b4d92d2ccb4d12d324b4cb2d60cb58f2d634b57d2d5fcb5812d624b58b2d5ecb5752d5e4b5772d61cb5852d3f4b4f32d3c4b4fb2d3bcb4f92d3b4b4f72d3d4b54f2d594b5632d584b55d2d55cb5592d56cb4112d01cb4052d03cb4032d034b4012d02cb4092d:ℕ) >>> (9*i)) &&& 511

private def graph4 : Graph := graphOf 301 edges4

private theorem part4_0 : span (lift graph3 13) graph4 tags4 59 0 64 := window_sound (len:=64) (by decide +kernel)
private theorem part4_64 : span (lift graph3 13) graph4 tags4 59 64 128 := window_sound (len:=64) (by decide +kernel)
private theorem part4_128 : span (lift graph3 13) graph4 tags4 59 128 192 := window_sound (len:=64) (by decide +kernel)
private theorem part4_192 : span (lift graph3 13) graph4 tags4 59 192 256 := window_sound (len:=64) (by decide +kernel)
private theorem part4_256 : span (lift graph3 13) graph4 tags4 59 256 320 := window_sound (len:=64) (by decide +kernel)
private theorem part4_320 : span (lift graph3 13) graph4 tags4 59 320 384 := window_sound (len:=64) (by decide +kernel)
private theorem part4_384 : span (lift graph3 13) graph4 tags4 59 384 448 := window_sound (len:=64) (by decide +kernel)
private theorem part4_448 : span (lift graph3 13) graph4 tags4 59 448 512 := window_sound (len:=64) (by decide +kernel)
private theorem part4_512 : span (lift graph3 13) graph4 tags4 59 512 576 := window_sound (len:=64) (by decide +kernel)
private theorem part4_576 : span (lift graph3 13) graph4 tags4 59 576 640 := window_sound (len:=64) (by decide +kernel)
private theorem part4_640 : span (lift graph3 13) graph4 tags4 59 640 704 := window_sound (len:=64) (by decide +kernel)
private theorem part4_704 : span (lift graph3 13) graph4 tags4 59 704 768 := window_sound (len:=64) (by decide +kernel)
private theorem part4_768 : span (lift graph3 13) graph4 tags4 59 768 832 := window_sound (len:=64) (by decide +kernel)
private theorem part4_832 : span (lift graph3 13) graph4 tags4 59 832 896 := window_sound (len:=64) (by decide +kernel)
private theorem part4_896 : span (lift graph3 13) graph4 tags4 59 896 960 := window_sound (len:=64) (by decide +kernel)
private theorem part4_960 : span (lift graph3 13) graph4 tags4 59 960 1024 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1024 : span (lift graph3 13) graph4 tags4 59 1024 1088 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1088 : span (lift graph3 13) graph4 tags4 59 1088 1152 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1152 : span (lift graph3 13) graph4 tags4 59 1152 1216 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1216 : span (lift graph3 13) graph4 tags4 59 1216 1280 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1280 : span (lift graph3 13) graph4 tags4 59 1280 1344 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1344 : span (lift graph3 13) graph4 tags4 59 1344 1408 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1408 : span (lift graph3 13) graph4 tags4 59 1408 1472 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1472 : span (lift graph3 13) graph4 tags4 59 1472 1536 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1536 : span (lift graph3 13) graph4 tags4 59 1536 1600 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1600 : span (lift graph3 13) graph4 tags4 59 1600 1664 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1664 : span (lift graph3 13) graph4 tags4 59 1664 1728 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1728 : span (lift graph3 13) graph4 tags4 59 1728 1792 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1792 : span (lift graph3 13) graph4 tags4 59 1792 1856 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1856 : span (lift graph3 13) graph4 tags4 59 1856 1920 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1920 : span (lift graph3 13) graph4 tags4 59 1920 1984 := window_sound (len:=64) (by decide +kernel)
private theorem part4_1984 : span (lift graph3 13) graph4 tags4 59 1984 2048 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2048 : span (lift graph3 13) graph4 tags4 59 2048 2112 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2112 : span (lift graph3 13) graph4 tags4 59 2112 2176 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2176 : span (lift graph3 13) graph4 tags4 59 2176 2240 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2240 : span (lift graph3 13) graph4 tags4 59 2240 2304 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2304 : span (lift graph3 13) graph4 tags4 59 2304 2368 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2368 : span (lift graph3 13) graph4 tags4 59 2368 2432 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2432 : span (lift graph3 13) graph4 tags4 59 2432 2496 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2496 : span (lift graph3 13) graph4 tags4 59 2496 2560 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2560 : span (lift graph3 13) graph4 tags4 59 2560 2624 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2624 : span (lift graph3 13) graph4 tags4 59 2624 2688 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2688 : span (lift graph3 13) graph4 tags4 59 2688 2752 := window_sound (len:=64) (by decide +kernel)
private theorem part4_2752 : span (lift graph3 13) graph4 tags4 59 2752 2756 := window_sound (len:=4) (by decide +kernel)
private theorem checked4 : check (lift graph3 13) graph4 tags4 59=true := span_check (join (join (join (join (join (join part4_0 part4_64) (join part4_128 part4_192)) (join (join part4_256 part4_320) (join part4_384 part4_448))) (join (join (join part4_512 part4_576) (join part4_640 part4_704)) (join (join part4_768 part4_832) (join part4_896 part4_960)))) (join (join (join (join part4_1024 part4_1088) (join part4_1152 part4_1216)) (join (join part4_1280 part4_1344) (join part4_1408 part4_1472))) (join (join (join part4_1536 part4_1600) (join part4_1664 part4_1728)) (join (join part4_1792 part4_1856) (join part4_1920 part4_1984))))) (join (join (join (join part4_2048 part4_2112) (join part4_2176 part4_2240)) (join (join part4_2304 part4_2368) (join part4_2432 part4_2496))) (join (join part4_2560 part4_2624) (join part4_2688 part4_2752))))

private def tags5 (i : ℕ) : ℕ := ((0xa82c632da24728503431362b372f292a393828382c462d3f7e28343e31332b652f292a4b8b28c52c482d415028345531332b3d2f292aa2492830852c282bdb2932344b2f646b2ab9a62d2e2831512b28e135298b2f6a3332382a342e3a3028e7702b283b3929572f384031912a362e353028625c2b284945293d2f6f40654d2a5533623528b32c402d6ca028348d31332b3f2f292ac27f28a8375f2d5c4329475c563f69562f3e333a4f2845372b28843929322e31514c3a2a9133443528562c3d2d448c28349231332b3b2f292a4d3a28697c42282a35292f3c6f52372b2d2e4a305628303a2c282b34294693412f39532a37382d2e28382c742d717e28344c31332b442f292a3e6b282d2a3a4c322e283d2f493b38335229302b55285d3cbe4e9b4928412c3c2d2b3a36292a423f283b2ca12d3240285c2f53492b9b30292a313e28323d31374477283f2c352d2b385e292a844a282d2aa443322e28412f355f4c333429302b5628322c372d464928382f52352b3130292a4f3a28514d31453777286d2c322d2b6a3d292a643328ad41ac86bb9928392cba2d2b6538292a785128322d529f2f43285b2c302e2b315f292a3452284958393c9839286b2f37502baa51292a4f6428b02d9c455a4128d12f7b8e2baf61292a46a2284786a73c464f28592d37446253932946344e287f324f8b468528362c982d2b3d34292a333c28332d9555323c28582d35403e5539294f484c284b2a2645304228392d333c3f312e29482b36282d2a43a3902e28822f6f373632c529302b3428362a2e48326828385f4c40432d65292b2c72282d2a4981412e288e2f423736324e29302b34282d2a4b53582e284c2f44373632a529302b34284f4739282a43295c2f2d405f2b2c349c563c282d2a664a372e283b2fa55339323c29302b34284d2a45383f3a28597f2d32553033292b2c7228652c3a37963c28313d5849323735292bb94428362a62465f6c28523a5f4a42323d29302c5928362a2e3c314f28383a8735542d47292b2c34282d2a408f952e283d2f473736325029302b3428312a2e383235283354e48e362d3d292b2c6d284d9561282a4829b62f2d68d82b2c36a3318228672c4c3cb634283373a88143b560292ba794283b4b4d282a56295a2f2d9a602b2c34ae4d3e28a92a2fde37672831882e35322d30292b2c4e28412f36282a3e2934432d50312b2c3a35903728362c372d4131282f2e7a862b9338292a4a80283d2c77814f37286e2f743836684129303a6428453334282a39299a423c55302b942d4c3735284869a9283f392995873cca3c53a86e749bad287ea52b28482e29324944649f912ad42d5db228336d64282a7729373d456a312b4d2d5132302836392b28484229302e4531ea3f2a3c4b3334287c3c34282a692954733d463f2b862d796d352833552b28a22e292f37466255312a5e2d32342838362c282b32293431352d2f302a37252e332838362c282b32293431352d2f302a37242e332838362c282b32293431352d2f302a37232e332838362c282b32293431352d2f302a37222e332838362c282b32293431352d2f302a37212e332838362c282b32293431352d2f302a37202e332838362c282b32293431352d2f302a371f2e332838362c282b32293431352d2f302a371e2e332838362c282b32293431352d2f302a371d2e33286d31362b2d2e2830a82c664d34dd2a87292f283a35312be32d2832302c346c8d372a53293c28a142b5a6a74b283266b43393803b2a722b5f283d35942a463f283c2c312d33368e2f2e294f2858415e2b5e61285135316b5849452f39293c283c53302b862d2837352c4e33343b2a392946282d543e2b2c4428584c2f397131372a7e293228573195b85739283064363b4348362a3c2b34283938362aa465283a2c312d3352492f2e293b283f35572a434a284b2c312d3336522f2e29a4286735402a4148288d2c312d3336802f2e294d2841358f2a6e4228812c312d3336a22f2e29c4285a354e397376286d3c67366337802f2e2b4028602a40497936282e3592307f852c292d2b37284f42312b4b2d2837352c67713f472a5e2964289e2a434c303c2833553a8b39322c29912b2e283b2a5b38555e28469b3f424e332c295b2b2e28382a703d3073283337437d6a322c294b2b2e28c02a6bc1303f2833b23e9f7e322c298c2b2e28422a40a130472833c43c4f48322c29542b2e283b2a3e4a3045283337647d8a322c293d2b2e28592aa1383062284fa7364637352c29332b2e284a2a974e3638286a48a938634f3b292e575028a02a59457a9b28d0afae40a18d44292e2c60283561453336a6285846524e4d433b452c8592282f2a36633130286c506976322c44292b4c3c289d4b312a34a328402c322d555e422f2e2933283337312a4839283c2c322d543a4b2f2e295128333e2f2a321c28384a3041353b44472c292d282e2a4532974e28357e3c843b2c8a292b313328393d31473494285732543b4b3f544e2c2c38282f2aba77b9ab2838ac6498502c85292b403728b22a2e332f51285a313042512d9e292b2c5e284b2a454e5136283731304839342c292e2b2f282f2a9a413bbd28405c39483e2c4d292b3b3528422a313052a0285b3a9a3f3d482c292e2b2f282f2a43833430283e313776492c36292b3c5d282eaf68893bbe289c2d2b7b3c542f2abd2930282e5534a2623228462d2b375e552f2a332931282e52408e374928882d2b36393f2f2a9b293028419858583c35283f522b4b5b4f302a38294328419ca12aaf7b2845b046618ed15a2da2292b284352b32a3130289f32345f2e5b2f2d52292b282e346d48403a287a2d2b6770362f2a35293028705b442a8d80282d3b31307a4d322c74292b282e9fb248645d28442d2b49d4a5322a7e29912865aa563f96492852492b375c51302a3a2947283931302a4c32283a8c3f3d2d54364133292b282ec13d51399e284c2d2b4544422f2a3f2930282ea49e30333528432d2b345f41322a56294c282e343b3a6147287a2d2b87424d2f2a382930283d4649282b2f293540312c34eb2a3a4c3243282e3d2b28954329362c9b3538312a344d563a286f3d4028a98829ae5496aa9c3d2a6a75cb3a28d54549282b4a29b392332c5ea02aa62e652f282e3e2b28877429362c55356e402a3d7a476a285f47a3282b38293532302c33562a562e632f282e462b284e3e29312c386533322a6e526b78285d61342a33b5282d54313036a1322c54292b28563f8e2a4e32282d35382f413c342c33292b28514d542a3e5a28453a325d2d41375a9a292b2841382f2a394228329d313b2d8a4b9054292b28d363b22ab1a3282da45c9048477d2c9e292b284f323d2a8f46282d76347c332f822c5d292b2853394b2a985828493c325e2d544b41ac292b28a74b2f2a66b428938034d62d465f4aa1292b284f892f2a633d28323a31442d7c493c36292b2843362f2a35a0284e5834612d453732a6292b2844472f2a3b3f28324131462d4ea053c3292b2857392f2a643628333531602d4834a457292b28567d2f2a3d6a2832bf313e2d9ec08bb1292b2838692f2a426f28323731722d7c3c4a36292b28ed2e422b2d4b28454e2c363337312a482934282a883228483b3d352e392f2d55292b2c3650282a6060283e3b475a3353632d43292b314b6d282a48962851309035333e412c37292b31382f2842372e2b892d286c7c2c705738762a402949285870912bc6a5a43533834432373a2b493865282a4d3328666049732e392f2d44292b2c4169282a2f38283189df4f2e32302d33292b2c366828352e2b282d30293f2c5b4e4e612a4caf9b57282aa9b72861743d95b6344da844292d2c8235282ae533283e55396e2e342f2d37292b2c8f3628372e2b282d3029832cb76232d92a96a46949282aa638283d304b35333c672c3a292b31542f283fac562bab42293d775d9e98b08a489d41cd282a4342284f308235338f4a2c37292b31382f28a245942ba64b5435334d6035b54c2b4738672834672e2b502d287a542c353a33402a48296d282a7b4228392f2e819430384b2c292d2b8732283b2e2b282d4429382c353791322a3036513f282a75502842308265696f783b37292d3139382833372e2b972d283c4f2c3a9d38452a3f2958282a599728363e384538323bba33292d2c4a3d282a2e402834803973315a462d56292b2c333b28317e782a913f282d5f8435362f482c34292b282a32422830562e4a3e3549a32c292d2b3451282a324028303f2e8c6635474c2c292d2b347f282a32a32830352e393851643a2c292d2b374828a342562a3594292f564738333ab73b633035282f702b282e3d29572c304331382a7d4b5336284992a62ab3b42931a07f4a5e32a57165413a28356be2282b302931398c2c3b332a522f343628ba4c2c282b35292f6c332d2e652a86a730dc2856704a282b3029364e3e2c63662a5d344146284a62722a664d2e6c5936753f35382d3b347f282a326d28308e2e80403541c32c292d2b34a1282a32452830932e3b3c353e4e2c292d2b348d28923285282b2f29363b332c454d2a3834523a283f575d28305d2e505748603b6a2a383440442838362c282b32293431352d2f302a371b2e332838362c282b32293431352d2f302a371a2e332838362c282b32293431352d2f302a37192e332838362c282b32293431352d2f302a37182e332838362c282b32293431352d2f302a37172e332838362c282b32293431352d2f302a37162e332838362c282b32293431352d2f302a37152e332838362c282b32293431352d2f302a37142e332838362c282b32293431352d2f302a37132e33282a3338283e2d46346b6e32652c294e2b2e78282e3a96303b4428342d2b4d3283312a7d298928344a332b53304d56383e93373a462b313c53282a313028602da053325c53352c292e2b2f4428397a6b844452283a332b3d7167322a77293b282abbbc28392d8752663aad792c29422b2e9a282a54332831302e3f9c5da2322c292d2b4a41282a3d9c28372d4f403b42bf432c293d2b2e4a282a3645285f2d384b394032852c293e2b2e78283a727e2a8b30284b4278592e6e2f2d39292b282a7c5b28623046a3b0d29d472c292e2b8f4228394699a6c8933d67ab6c3a8537a75972513a282a384728942e3d4f545aa83563298747455028b2a0792bad5828cf9f8c9a5f3f442dae294328b7623556a8962869494e374f374d2d47293a28394c3584514444573442a5914d322b45603a282a994728352d8c3d3e3750342c29332b2e86282a3633283a2e564d565996493f292e50413d283a3c512a9930285a41479f2e3e2f2d39292b28353d3a3a3899283f2e2bbc3447402a5b294c285848333b3642283d2e2b2f5c75822a302935283938502a2f4428364a33352e474d2d30292b283943359253982831332b2e4037322a4a293a285731303f4a3428522e2b2f3b373d2a8a29382863502e2b2f2d2859b12c505d41322a30299d28464fb83f63b928372e2baa3697762aab2984282a3431282f2e4637323a122c40292b493d43282a53472831302e3b323938502c292d2b364a284631304b6835286b2e2b2f3b75622a4f2943286f394f282b2d297933322c6c342a4753663f283b322c282b412944ec364a33352a474d2d3028359c96282b2d293b32372c57392a3e4e364428a7342c282b932930a1b44a665f2a462f2d4b286b97aa282b55293b3eaf41cc9d2a3e76ab892857312c282b3329305736a464342a482f2d39283e5688282b2d296b41372c486f2a3f7b3675282c3f52282a342930383697392d9149324231282c3a49282a2f2951563633372e3e892d303c282c543f282a34296e445b614c2e486132643c282b2d2e28324f2c353846432a34292f49374c282c84c7283b342c663836923933a5714a45a6282b2d8a28777d2c4a396d2f2a58293841712e282e7043282a6a29393866513a3c8376327931282c3a67282a2f296a457434422e4a4e2d3061282e3562282ab729364596b883a93eaa2d4e75282c3332282a2f2969345039372ee0302d318a2897b82e282b2d294ada842c6a332a2fa56331282c353f282a2f2937386f34902e3ae62d3056284d5c2e282b2d295862402c9c4f2a2fb04f31282e3337282a39293e3446984bbb395a2d3c3f282c5b35282a32293c577441342e3a2f2d4781282b2d982846502c59393d2f2a9e2938403b2e282c4ea7284d342c68b636953936554648614c282c3d3e282a3429303b3639552d4ca7326831282c9050282a342930383643392d8344324b3128495eac288b782cceb13e5742992aad9e9f43282e313a282a9529332d8243884c2f7c2c3930282b2d512841552c6e347b2f2a3b296849362e2831362e282b2d294033392c52922a2f373845282b2c4b283e2f40393853312a3c29328b3035282b2c54283334933b3832362a4129444b2f99284f6f3f282a6c29792d35392f6647342c332e282b2d302833b22c9e425a2f2a5e295131512e282c3b30282a3329444138323e2d47354ae92f28433b3a282a67299b2d53bd2f7a88bc2cae2e282f5d61282a3329452d54313036a1322c542e282b2c45283334853c683b6c2a72297b783e53283f4160282a3a29792d4c462f8639372c332e283e4338282a3c294b2d419d2f44503e2cc02e282e5e32282a9d29422d40344b332f552ca33128885b95282a55295164504846363e3948a92f282fd363282ab129432da45c9048477d2c9e31285a6dc928a8aca73b38689a52863e47733b94282e798c2830432b2c6f4c7f2a2f29733a5a31282b2c6928632f4c44766c312a3c2932503036282e8dae2845a02c4440d07a2a6029a1af9b59282f5a3b282a57293e404e34424a573751972f28343836282a3f29872d3e482f358d9a2c512e282b2c4128302e4931377b6e2a71293536683b282b2c3c28302e8a31559d692a3d29b0be7cbf282b2c6328302ea3325647352a5f2956343833282b2c9728314a40485253572a5d29ab3b384a282b2c6528332e4992a645b32ad529a07f4a5e282d328e28333c2b2c4e2e452a7b295c753181282b2c3d28315359445040592a5c2999394c36282b2c3828302e8f314089412a3a29539c374a2842404d28378d2b2c553b312a2e2932343e33282b2c6228302e3b314e7b3c2a432935398848282b2c3a28302e5231434d3e2a4529c240469f282b2c3428332e314d42449f2a6029a5573536282e47b0285bb12b2cd246a22a8f299da3627c282e35322830332b2c5ca0b42a2f29535360312838362c282b32293431352d2f302a37112e332838362c282b32293431352d2f302a37102e332838362c282b32293431352d2f302a370f2e332838362c282b32293431352d2f302a370e2e332838362c282b32293431352d2f302a370d2e332838362c282b32293431352d2f302a370c2e332838362c282b32293431352d2f302a370b2e332838362c282b32293431352d2f302a370a2e332838362c282b32293431352d2f302a37092e3328a532652835362b2c4934302a2e293a586137282d32342833552b2ca22e352a3729625531b6282d394f2835362b2c3d2e8f2a422940343033285b333f28383b2b2c4246552a2e294e9b5e5b282d5db2287ea52b2c482eb32a4929649f91a4284b35672860812b2c4794302a2e294ca2d7b528423399284c3d2b2c554a4c2a2e293aad5f59282d35902883772b2c302e3e2a3429335e7d472838362c282b32293431352d2f302a37082e332838362c282b32293431352d2f302a37072e332838362c282b32293431352d2f302a37062e332838362c282b32293431352d2f302a37052e332838362c282b32293431352d2f302a37042e332838362c282b32293431352d2f302a37032e332838362c282b32293431352d2f302a37022e332838362c282b32293431352d2f302a37012e332838362c282b32293431352d2f302a37002e3328:ℕ) >>> (8*i)) &&& 255

private def edges5 (i : ℕ) : ℕ := ((0x9dc4673272e74272a73e72673a73679d29678277e79277a78e77678a78679a76e75a75676a75276674e76275e72270e70a71e70671a7027167127:ℕ) >>> (6*i)) &&& 63

private def graph5 : Graph := graphOf 39 edges5

private theorem part5_0 : span (lift graph4 19) graph5 tags5 193 0 64 := window_sound (len:=64) (by decide +kernel)
private theorem part5_64 : span (lift graph4 19) graph5 tags5 193 64 128 := window_sound (len:=64) (by decide +kernel)
private theorem part5_128 : span (lift graph4 19) graph5 tags5 193 128 192 := window_sound (len:=64) (by decide +kernel)
private theorem part5_192 : span (lift graph4 19) graph5 tags5 193 192 256 := window_sound (len:=64) (by decide +kernel)
private theorem part5_256 : span (lift graph4 19) graph5 tags5 193 256 320 := window_sound (len:=64) (by decide +kernel)
private theorem part5_320 : span (lift graph4 19) graph5 tags5 193 320 384 := window_sound (len:=64) (by decide +kernel)
private theorem part5_384 : span (lift graph4 19) graph5 tags5 193 384 448 := window_sound (len:=64) (by decide +kernel)
private theorem part5_448 : span (lift graph4 19) graph5 tags5 193 448 512 := window_sound (len:=64) (by decide +kernel)
private theorem part5_512 : span (lift graph4 19) graph5 tags5 193 512 576 := window_sound (len:=64) (by decide +kernel)
private theorem part5_576 : span (lift graph4 19) graph5 tags5 193 576 640 := window_sound (len:=64) (by decide +kernel)
private theorem part5_640 : span (lift graph4 19) graph5 tags5 193 640 704 := window_sound (len:=64) (by decide +kernel)
private theorem part5_704 : span (lift graph4 19) graph5 tags5 193 704 768 := window_sound (len:=64) (by decide +kernel)
private theorem part5_768 : span (lift graph4 19) graph5 tags5 193 768 832 := window_sound (len:=64) (by decide +kernel)
private theorem part5_832 : span (lift graph4 19) graph5 tags5 193 832 896 := window_sound (len:=64) (by decide +kernel)
private theorem part5_896 : span (lift graph4 19) graph5 tags5 193 896 960 := window_sound (len:=64) (by decide +kernel)
private theorem part5_960 : span (lift graph4 19) graph5 tags5 193 960 1024 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1024 : span (lift graph4 19) graph5 tags5 193 1024 1088 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1088 : span (lift graph4 19) graph5 tags5 193 1088 1152 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1152 : span (lift graph4 19) graph5 tags5 193 1152 1216 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1216 : span (lift graph4 19) graph5 tags5 193 1216 1280 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1280 : span (lift graph4 19) graph5 tags5 193 1280 1344 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1344 : span (lift graph4 19) graph5 tags5 193 1344 1408 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1408 : span (lift graph4 19) graph5 tags5 193 1408 1472 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1472 : span (lift graph4 19) graph5 tags5 193 1472 1536 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1536 : span (lift graph4 19) graph5 tags5 193 1536 1600 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1600 : span (lift graph4 19) graph5 tags5 193 1600 1664 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1664 : span (lift graph4 19) graph5 tags5 193 1664 1728 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1728 : span (lift graph4 19) graph5 tags5 193 1728 1792 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1792 : span (lift graph4 19) graph5 tags5 193 1792 1856 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1856 : span (lift graph4 19) graph5 tags5 193 1856 1920 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1920 : span (lift graph4 19) graph5 tags5 193 1920 1984 := window_sound (len:=64) (by decide +kernel)
private theorem part5_1984 : span (lift graph4 19) graph5 tags5 193 1984 2048 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2048 : span (lift graph4 19) graph5 tags5 193 2048 2112 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2112 : span (lift graph4 19) graph5 tags5 193 2112 2176 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2176 : span (lift graph4 19) graph5 tags5 193 2176 2240 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2240 : span (lift graph4 19) graph5 tags5 193 2240 2304 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2304 : span (lift graph4 19) graph5 tags5 193 2304 2368 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2368 : span (lift graph4 19) graph5 tags5 193 2368 2432 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2432 : span (lift graph4 19) graph5 tags5 193 2432 2496 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2496 : span (lift graph4 19) graph5 tags5 193 2496 2560 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2560 : span (lift graph4 19) graph5 tags5 193 2560 2624 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2624 : span (lift graph4 19) graph5 tags5 193 2624 2688 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2688 : span (lift graph4 19) graph5 tags5 193 2688 2752 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2752 : span (lift graph4 19) graph5 tags5 193 2752 2816 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2816 : span (lift graph4 19) graph5 tags5 193 2816 2880 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2880 : span (lift graph4 19) graph5 tags5 193 2880 2944 := window_sound (len:=64) (by decide +kernel)
private theorem part5_2944 : span (lift graph4 19) graph5 tags5 193 2944 3008 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3008 : span (lift graph4 19) graph5 tags5 193 3008 3072 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3072 : span (lift graph4 19) graph5 tags5 193 3072 3136 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3136 : span (lift graph4 19) graph5 tags5 193 3136 3200 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3200 : span (lift graph4 19) graph5 tags5 193 3200 3264 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3264 : span (lift graph4 19) graph5 tags5 193 3264 3328 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3328 : span (lift graph4 19) graph5 tags5 193 3328 3392 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3392 : span (lift graph4 19) graph5 tags5 193 3392 3456 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3456 : span (lift graph4 19) graph5 tags5 193 3456 3520 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3520 : span (lift graph4 19) graph5 tags5 193 3520 3584 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3584 : span (lift graph4 19) graph5 tags5 193 3584 3648 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3648 : span (lift graph4 19) graph5 tags5 193 3648 3712 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3712 : span (lift graph4 19) graph5 tags5 193 3712 3776 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3776 : span (lift graph4 19) graph5 tags5 193 3776 3840 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3840 : span (lift graph4 19) graph5 tags5 193 3840 3904 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3904 : span (lift graph4 19) graph5 tags5 193 3904 3968 := window_sound (len:=64) (by decide +kernel)
private theorem part5_3968 : span (lift graph4 19) graph5 tags5 193 3968 4032 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4032 : span (lift graph4 19) graph5 tags5 193 4032 4096 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4096 : span (lift graph4 19) graph5 tags5 193 4096 4160 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4160 : span (lift graph4 19) graph5 tags5 193 4160 4224 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4224 : span (lift graph4 19) graph5 tags5 193 4224 4288 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4288 : span (lift graph4 19) graph5 tags5 193 4288 4352 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4352 : span (lift graph4 19) graph5 tags5 193 4352 4416 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4416 : span (lift graph4 19) graph5 tags5 193 4416 4480 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4480 : span (lift graph4 19) graph5 tags5 193 4480 4544 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4544 : span (lift graph4 19) graph5 tags5 193 4544 4608 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4608 : span (lift graph4 19) graph5 tags5 193 4608 4672 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4672 : span (lift graph4 19) graph5 tags5 193 4672 4736 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4736 : span (lift graph4 19) graph5 tags5 193 4736 4800 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4800 : span (lift graph4 19) graph5 tags5 193 4800 4864 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4864 : span (lift graph4 19) graph5 tags5 193 4864 4928 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4928 : span (lift graph4 19) graph5 tags5 193 4928 4992 := window_sound (len:=64) (by decide +kernel)
private theorem part5_4992 : span (lift graph4 19) graph5 tags5 193 4992 5056 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5056 : span (lift graph4 19) graph5 tags5 193 5056 5120 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5120 : span (lift graph4 19) graph5 tags5 193 5120 5184 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5184 : span (lift graph4 19) graph5 tags5 193 5184 5248 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5248 : span (lift graph4 19) graph5 tags5 193 5248 5312 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5312 : span (lift graph4 19) graph5 tags5 193 5312 5376 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5376 : span (lift graph4 19) graph5 tags5 193 5376 5440 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5440 : span (lift graph4 19) graph5 tags5 193 5440 5504 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5504 : span (lift graph4 19) graph5 tags5 193 5504 5568 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5568 : span (lift graph4 19) graph5 tags5 193 5568 5632 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5632 : span (lift graph4 19) graph5 tags5 193 5632 5696 := window_sound (len:=64) (by decide +kernel)
private theorem part5_5696 : span (lift graph4 19) graph5 tags5 193 5696 5719 := window_sound (len:=23) (by decide +kernel)
private theorem checked5 : check (lift graph4 19) graph5 tags5 193=true := span_check (join (join (join (join (join (join (join part5_0 part5_64) (join part5_128 part5_192)) (join (join part5_256 part5_320) (join part5_384 part5_448))) (join (join (join part5_512 part5_576) (join part5_640 part5_704)) (join (join part5_768 part5_832) (join part5_896 part5_960)))) (join (join (join (join part5_1024 part5_1088) (join part5_1152 part5_1216)) (join (join part5_1280 part5_1344) (join part5_1408 part5_1472))) (join (join (join part5_1536 part5_1600) (join part5_1664 part5_1728)) (join (join part5_1792 part5_1856) (join part5_1920 part5_1984))))) (join (join (join (join (join part5_2048 part5_2112) (join part5_2176 part5_2240)) (join (join part5_2304 part5_2368) (join part5_2432 part5_2496))) (join (join (join part5_2560 part5_2624) (join part5_2688 part5_2752)) (join (join part5_2816 part5_2880) (join part5_2944 part5_3008)))) (join (join (join (join part5_3072 part5_3136) (join part5_3200 part5_3264)) (join (join part5_3328 part5_3392) (join part5_3456 part5_3520))) (join (join (join part5_3584 part5_3648) (join part5_3712 part5_3776)) (join (join part5_3840 part5_3904) (join part5_3968 part5_4032)))))) (join (join (join (join (join part5_4096 part5_4160) (join part5_4224 part5_4288)) (join (join part5_4352 part5_4416) (join part5_4480 part5_4544))) (join (join (join part5_4608 part5_4672) (join part5_4736 part5_4800)) (join (join part5_4864 part5_4928) (join part5_4992 part5_5056)))) (join (join (join (join part5_5120 part5_5184) (join part5_5248 part5_5312)) (join (join part5_5376 part5_5440) (join part5_5504 part5_5568))) (join part5_5632 part5_5696))))

private def color (i : ℕ) : ℕ :=
  if i=28 then 1 else if i=18 then 2 else if i=38 then 3 else 0

private theorem color_check : check graph5 UnaryFourLabels.core color 1=true := by decide +kernel

/-- The only recurrent label patterns are constant 7 and rotations of (3,7,3). -/
theorem modular_trace (p : ℕ→ℕ) (f : ℕ→Bool)
    (move : ∀i, p (i+1)+1 ≡ multiplier (f i)*p i [MOD 323323])
    (safe : ∀i,Nat.Coprime (p i) 323323) : Traces UnaryFourLabels.core f := by
  have allowed (q : ℕ) (prime : q.Prime) (div : q∣323323) (i : ℕ) : p i%q≠0 := by
    intro eq
    have d := Nat.dvd_of_mod_eq_zero eq
    have z := Nat.dvd_gcd d div
    rw [(safe i).gcd_eq_one] at z
    exact prime.not_dvd_one z
  have path0 := initial_trace f
  have path1 := compress checked1 (lift_trace_mod path0 (by decide : 0<7) (allowed 7 (by norm_num) (by decide)) (fun i => (move i).of_dvd (by decide)))
  have path2 := compress checked2 (lift_trace_mod path1 (by decide : 0<11) (allowed 11 (by norm_num) (by decide)) (fun i => (move i).of_dvd (by decide)))
  have path3 := compress checked3 (lift_trace_mod path2 (by decide : 0<17) (allowed 17 (by norm_num) (by decide)) (fun i => (move i).of_dvd (by decide)))
  have path4 := compress checked4 (lift_trace_mod path3 (by decide : 0<13) (allowed 13 (by norm_num) (by decide)) (fun i => (move i).of_dvd (by decide)))
  have path5 := compress checked5 (lift_trace_mod path4 (by decide : 0<19) (allowed 19 (by norm_num) (by decide)) (fun i => (move i).of_dvd (by decide)))
  exact compress color_check path5

end UnaryGraph39

/-! The five-prime sieve of kaleidoKurt's team, continuing ubuwaits's unary-path
analysis, leaves two label cycles. Their return maps are nonzero translations
modulo 127 and 8191 respectively. This rules out every infinite modular walk. -/
namespace UnaryResiduePotential
open UnaryJumpSieve

abbrev modulus : ℕ := 323323*127*8191

private theorem translation_hits {q : ℕ} [Fact q.Prime] (z : ℕ → ZMod q) (d : ZMod q)
    (nonzero : d ≠ 0) (move : ∀i, z (i+1)=z i-d) : ∃i, z i=0 := by
  have orbit (i : ℕ) : z i=z 0-(i:ZMod q)*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [move,ih,Nat.cast_succ]
      ring
  refine ⟨(z 0/d).val,?_⟩
  rw [orbit,ZMod.natCast_zmod_val,div_mul_cancel₀ _ nonzero,sub_self]

/-- No infinite 8/128 walk stays in the units modulo all seven sieve primes. -/
theorem no_infinite_walk (p : ℕ→ℕ) (safe : ∀i, Nat.Coprime (p i) modulus)
    (step : ∀i, p (i+1)+1 ≡ 8*p i [MOD modulus] ∨
      p (i+1)+1 ≡ 128*p i [MOD modulus]) : False := by
  let f (i : ℕ) := decide (p (i+1)+1 ≡ 128*p i [MOD modulus])
  have move (i : ℕ) : p (i+1)+1 ≡ multiplier (f i)*p i [MOD modulus] := by
    by_cases h : p (i+1)+1 ≡ 128*p i [MOD modulus]
    · simp [f,h,multiplier]
    · simpa [f,h,multiplier] using (step i).resolve_right h
  have trace := UnaryGraph39.modular_trace p f
    (fun i => (move i).of_dvd (by decide))
    (fun i => (safe i).of_dvd_right (by decide))
  have localStep (q : ℕ) (qd : q ∣ modulus) (i : ℕ) :
      (p (i+1):ZMod q)+1=(multiplier (f i):ZMod q)*(p i:ZMod q) := by
    have m := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((move i).of_dvd qd)
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] using m
  have avoids (q : ℕ) (prime : q.Prime) (qd : q ∣ modulus) (i : ℕ) :
      (p i : ZMod q)≠0 := by
    intro zero
    have divides := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).mp zero) qd
    rw [(safe i).gcd_eq_one] at divides
    exact prime.not_dvd_one divides
  rcases UnaryFourLabels.shapes trace with ⟨N,labels⟩ | ⟨N,labels⟩
  · let : Fact (Nat.Prime 127) := ⟨by decide⟩
    let z (i : ℕ) := (p (N+i) : ZMod 127)
    have shift (i : ℕ) : z (i+1)=z i-1 := by
      have a := localStep 127 (by decide) (N+i)
      rw [labels i] at a
      change _+1=(128 : ZMod 127)*_ at a
      rw [show (128:ZMod 127)=1 by decide,one_mul] at a
      change (p (N+i+1):ZMod 127) = (p (N+i):ZMod 127)-1
      linear_combination a
    obtain ⟨i,zero⟩ := translation_hits z 1 one_ne_zero shift
    exact avoids 127 Fact.out (by decide) (N+i) zero
  · let : Fact (Nat.Prime 8191) := ⟨by norm_num⟩
    let z (i : ℕ) := (p (N+3*i) : ZMod 8191)
    have shift (i : ℕ) : z (i+1)=z i-1033 := by
      have a := localStep 8191 (by decide) (N+3*i)
      have b := localStep 8191 (by decide) (N+3*i+1)
      have c := localStep 8191 (by decide) (N+3*i+2)
      rw [(labels i).1] at a
      rw [(labels i).2.1] at b
      rw [(labels i).2.2] at c
      change _+1=(8 : ZMod 8191)*_ at a
      change _+1=(128 : ZMod 8191)*_ at b
      change _+1=(8 : ZMod 8191)*_ at c
      change (p (N+3*(i+1)):ZMod 8191)=(p (N+3*i):ZMod 8191)-1033
      rw [show N+3*(i+1)=N+3*i+3 by omega]
      calc
        _ = 8192*(p (N+3*i):ZMod 8191)-1033 := by linear_combination 1024*a+8*b+c
        _ = _ := by rw [show (8192:ZMod 8191)=1 by decide,one_mul]
    obtain ⟨i,zero⟩ := translation_hits z 1033 (by decide) shift
    exact avoids 8191 Fact.out (by decide) (N+3*i) zero

/-- A modular edge between coprime residues strictly increases a bounded natural potential. -/
theorem bounded_potential : ∃ C : ℕ, ∃ h : ℕ→ℕ, (∀x, h x ≤ C) ∧
    (∀x y, Nat.Coprime x modulus → Nat.Coprime y modulus →
      (y+1 ≡ 8*x [MOD modulus] ∨ y+1 ≡ 128*x [MOD modulus]) → h x<h y) := by
  classical
  let R (y x : Fin modulus) : Prop := Nat.Coprime x.val modulus ∧ Nat.Coprime y.val modulus ∧
    (y.val+1 ≡ 8*x.val [MOD modulus] ∨ y.val+1 ≡ 128*x.val [MOD modulus])
  have wf : WellFounded R := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    refine ⟨fun ⟨v,hv⟩ => ?_⟩
    exact no_infinite_walk (fun i => (v i).val) (fun i => (hv i).1) (fun i => (hv i).2.2)
  let : IsWellFounded (Fin modulus) R := ⟨wf⟩
  let rank := IsWellFounded.rank R
  let upper (v : Fin modulus) := Finset.univ.filter fun t => rank v ≤ rank t
  let res (n : ℕ) : Fin modulus := ⟨n%modulus,Nat.mod_lt _ (by decide)⟩
  refine ⟨modulus,fun n => (upper (res n)).card,?_,?_⟩
  · intro n
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  · intro x y sx sy step
    have small (n : ℕ) (h : n.Coprime modulus) : Nat.Coprime (res n).val modulus :=
      ((Nat.mod_modEq n modulus).gcd_eq).trans h.gcd_eq_one
    have bottom (m : ℕ) (e : y+1 ≡ m*x [MOD modulus]) :
        (res y).val+1 ≡ m*(res x).val [MOD modulus] :=
      ((Nat.mod_modEq y modulus).add_right 1).trans (e.trans
        ((Nat.ModEq.refl m).mul (Nat.mod_modEq x modulus).symm))
    have edge : R (res y) (res x) := ⟨small x sx,small y sy,step.imp (bottom 8) (bottom 128)⟩
    have lt : rank (res y)<rank (res x) := IsWellFounded.rank_lt_of_rel edge
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro t ht
      simp only [upper,Finset.mem_filter,Finset.mem_univ,true_and] at ht ⊢
      exact lt.le.trans ht
    · intro eq
      have hy : res y ∈ upper (res y) := by simp [upper]
      rw [←eq] at hy
      exact lt.not_ge ((Finset.mem_filter.mp hy).2)

/-- The same two multipliers cover every exponent in either residue class. -/
theorem multiplier_residue (u : ℕ) (hu : u%32760=3 ∨ u%32760=7) :
    2^u ≡ 8 [MOD modulus] ∨ 2^u ≡ 128 [MOD modulus] := by
  have base : 2^32760 ≡ 1 [MOD modulus] := by decide +kernel
  have periodic : 2^u ≡ 2^(u%32760) [MOD modulus] := by
    calc
      2^u = 2^(u%32760+32760*(u/32760)) := congrArg (2^·) (Nat.mod_add_div u 32760).symm
      _ = 2^(u%32760)*(2^32760)^(u/32760) := by rw [pow_add,pow_mul]
      _ ≡ 2^(u%32760)*1^(u/32760) [MOD modulus] := (Nat.ModEq.refl _).mul (base.pow _)
      _ = _ := by simp
  rcases hu with h|h
  · exact Or.inl (by simpa [h] using periodic)
  · exact Or.inr (by simpa [h] using periodic)

#print axioms no_infinite_walk
#print axioms bounded_potential
#print axioms multiplier_residue

end UnaryResiduePotential
