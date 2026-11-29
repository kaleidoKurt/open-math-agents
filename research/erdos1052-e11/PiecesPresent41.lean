import CensusLayers

/-! Independently checked finite pieces of one exponent-eleven census tree. -/
namespace OMA.ElevenPiecesPresent41
open OMA.ElevenCensusReplay

private def node0 : Node := ⟨[37, 367, 487, 647],[],1099598537467,41,648⟩
private def point0 : ℕ × Node := (50,node0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass0 : run true 50 node0 = true := by decide +kernel

private def node1 : Node := ⟨[37, 733, 15583, 16381, 131071, 524287],[4],9903552861838215273574822947,94,524288⟩
private def point1 : ℕ × Node := (45,node1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1 : run true 45 node1 = true := by decide +kernel

private def node2 : Node := ⟨[37, 733, 15583, 16381, 131071],[4],18889564039997587721181,75,131072⟩
private def point2 : ℕ × Node := (46,node2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass2 : run true 46 node2 = true := by
  apply cut_sound (refs := [point1])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass1
  · decide +kernel

private def node3 : Node := ⟨[37, 733, 15583, 16381, 165887],[],295149910730983502797,69,165888⟩
private def point3 : ℕ × Node := (46,node3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass3 : run true 46 node3 = true := by decide +kernel

private def node4 : Node := ⟨[37, 487, 733, 8191],[4],2252110669396569,52,8192⟩
private def point4 : ℕ × Node := (49,node4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass4 : run true 49 node4 = true := by
  apply cut_sound (refs := [point2, point3])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass2
    · exact pass3
  · decide +kernel

private def node5 : Node := ⟨[37, 647, 733, 15607, 16381],[],1152930009137708653,61,16382⟩
private def point5 : ℕ × Node := (46,node5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass5 : run true 46 node5 = true := by decide +kernel

private def node6 : Node := ⟨[37, 23, 61],[4],1080631287,31,62⟩
private def point6 : ℕ × Node := (53,node6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass6 : run true 53 node6 = true := by
  apply cut_sound (refs := [point0, point4, point5])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass0
    · exact pass4
    · exact pass5
  · decide +kernel

private def node7 : Node := ⟨[991, 7451, 18541, 131071, 524287],[],2417854692748504277455009,82,524288⟩
private def point7 : ℕ × Node := (47,node7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass7 : run true 47 node7 = true := by decide +kernel

private def node8 : Node := ⟨[991, 7451, 18541],[],35184752070817,46,18542⟩
private def point8 : ℕ × Node := (49,node8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass8 : run true 49 node8 = true := by
  apply cut_sound (refs := [point7])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass7
  · decide +kernel

private def node9 : Node := ⟨[7927, 18541, 94207],[4],288232751989215333,59,94208⟩
private def point9 : ℕ × Node := (48,node9)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass9 : run true 48 node9 = true := by decide +kernel

private def node10 : Node := ⟨[23, 7927, 18541, 131071, 165887],[],18889564158259213924829,75,165888⟩
private def point10 : ℕ × Node := (47,node10)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass10 : run true 47 node10 = true := by decide +kernel

private def node11 : Node := ⟨[23, 73, 127, 7927],[4],35186933278647,46,7928⟩
private def point11 : ℕ × Node := (50,node11)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass11 : run true 50 node11 = true := by
  apply cut_sound (refs := [point9, point10])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass9
    · exact pass10
  · decide +kernel

private def node12 : Node := ⟨[73, 991, 16381, 94207, 658367, 1048573],[],19807056808544045879592504847,95,1048574⟩
private def point12 : ℕ × Node := (45,node12)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass12 : run true 45 node12 = true := by decide +kernel

private def node13 : Node := ⟨[23, 73, 127, 160541, 524287, 33548287, 67108351],[],10384593730354952282638411442373299,114,67108352⟩
private def point13 : ℕ × Node := (44,node13)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass13 : run true 44 node13 = true := by decide +kernel

private def node14 : Node := ⟨[23, 73, 127, 16381, 131071, 160541, 524287],[],9903520769729941492500823577,94,524288⟩
private def point14 : ℕ × Node := (46,node14)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass14 : run true 46 node14 = true := by
  apply cut_sound (refs := [point13])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass13
  · decide +kernel

private def node15 : Node := ⟨[23, 73, 127, 16381, 131071, 642163],[],75557893654618421047753,77,642164⟩
private def point15 : ℕ × Node := (46,node15)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass15 : run true 46 node15 = true := by decide +kernel

private def node16 : Node := ⟨[23, 127, 991, 165887, 524287, 4194271, 153064063],[],41538374941884507223770782789693399,116,153064064⟩
private def point16 : ℕ × Node := (44,node16)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass16 : run true 44 node16 = true := by decide +kernel

private def node17 : Node := ⟨[73, 127, 16381, 131071, 165887, 524287, 5835007],[],2596148624877470780405835759625051,112,5835008⟩
private def point17 : ℕ × Node := (45,node17)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass17 : run true 45 node17 = true := by decide +kernel

private def node18 : Node := ⟨[23, 73, 127, 991, 16381, 131071, 165887, 524287],[],10141207303921347737507463910349,104,524288⟩
private def point18 : ℕ × Node := (46,node18)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass18 : run true 46 node18 = true := by
  apply cut_sound (refs := [point16, point17])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass16
    · exact pass17
  · decide +kernel

private def node19 : Node := ⟨[73, 127, 16381, 663547, 2029567, 12058531],[],633825345356770433031615665333,100,12058532⟩
private def point19 : ℕ × Node := (44,node19)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass19 : run true 44 node19 = true := by decide +kernel

private def node20 : Node := ⟨[23, 73, 127, 16381, 131071, 2029567, 21233503],[],5070602944551375592143939998131,103,21233504⟩
private def point20 : ℕ × Node := (44,node20)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass20 : run true 44 node20 = true := by decide +kernel

private def node21 : Node := ⟨[23, 73, 127, 16381, 131071, 663547, 2029567],[],158456349479792930070951314719,98,2029568⟩
private def point21 : ℕ × Node := (45,node21)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass21 : run true 45 node21 = true := by
  apply cut_sound (refs := [point19, point20])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass19
    · exact pass20
  · decide +kernel

private def node22 : Node := ⟨[73, 991, 16381, 663547, 2991103, 4194271],[],2535301388778061818504680341241,102,4194272⟩
private def point22 : ℕ × Node := (44,node22)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass22 : run true 44 node22 = true := by decide +kernel

private def node23 : Node := ⟨[23, 73, 127, 991, 16381, 131071, 663547],[],77371302516484941714322687,87,663548⟩
private def point23 : ℕ × Node := (46,node23)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass23 : run true 46 node23 = true := by
  apply cut_sound (refs := [point21, point22])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass21
    · exact pass22
  · decide +kernel

private def node24 : Node := ⟨[73, 127, 991, 16381, 131071, 953851, 1048573],[],5070602803192636470716976504821,103,1048574⟩
private def point24 : ℕ × Node := (44,node24)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass24 : run true 44 node24 = true := by decide +kernel

private def node25 : Node := ⟨[73, 127, 16381, 131071, 524287, 1907701, 64946143, 2147483647],[],713623846525964715506029781912150255376873719,150,2147483648⟩
private def point25 : ℕ × Node := (41,node25)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass25 : run true 41 node25 = true := by decide +kernel

private def node26 : Node := ⟨[73, 127, 16381, 131071, 524287, 1907701, 2029567],[],10384593884318083158242202099175913,114,2029568⟩
private def point26 : ℕ × Node := (43,node26)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass26 : run true 43 node26 = true := by
  apply cut_sound (refs := [point25])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass25
  · decide +kernel

private def node27 : Node := ⟨[73, 127, 991, 16381, 524287, 4194271, 15261607],[],1298074480579189720232392764614243,111,15261608⟩
private def point27 : ℕ × Node := (42,node27)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass27 : run true 42 node27 = true := by decide +kernel

private def node28 : Node := ⟨[73, 127, 991, 16381, 131071, 524287, 953851],[],2535303819455066835902499359399,102,953852⟩
private def point28 : ℕ × Node := (45,node28)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass28 : run true 45 node28 = true := by
  apply cut_sound (refs := [point24, point26, point27])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass24
    · exact pass26
    · exact pass27
  · decide +kernel

private def node29 : Node := ⟨[73, 127, 16381, 1048573, 2029567, 3815407, 4194271],[],1329228174546769183052954538171469889,121,4194272⟩
private def point29 : ℕ × Node := (42,node29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass29 : run true 42 node29 = true := by decide +kernel

private def node30 : Node := ⟨[73, 127, 991, 16381, 131071, 238463],[],1208930641719789624418501,81,238464⟩
private def point30 : ℕ × Node := (47,node30)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass30 : run true 47 node30 = true := by
  apply cut_sound (refs := [point28, point29])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass28
    · exact pass29
  · decide +kernel

private def node31 : Node := ⟨[73, 16381, 524287, 729373, 4194271, 10533871],[],5192298465723487205910332122825631,113,10533872⟩
private def point31 : ℕ × Node := (42,node31)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass31 : run true 42 node31 = true := by decide +kernel

private def node32 : Node := ⟨[73, 127, 16381, 131071, 364687, 524287],[4],79228442414680675373764056933,97,524288⟩
private def point32 : ℕ × Node := (46,node32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass32 : run true 46 node32 = true := by
  apply cut_sound (refs := [point31])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass31
  · decide +kernel

private def node33 : Node := ⟨[991, 16381, 131071, 429823, 524287, 658367],[],81129835516261565701166035353379,107,658368⟩
private def point33 : ℕ × Node := (45,node33)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass33 : run true 45 node33 = true := by decide +kernel

private def node34 : Node := ⟨[23, 73, 127, 991, 16381, 131071],[4],9444810245295782030301,74,131072⟩
private def point34 : ℕ × Node := (48,node34)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass34 : run true 48 node34 = true := by
  apply cut_sound (refs := [point14, point15, point18, point23, point30, point32, point33])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass14
    · exact pass15
    · exact pass18
    · exact pass23
    · exact pass30
    · exact pass32
    · exact pass33
  · decide +kernel

private def node35 : Node := ⟨[23, 127, 16381, 149503, 160541],[],295148759325596686511,69,160542⟩
private def point35 : ℕ × Node := (47,node35)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass35 : run true 47 node35 = true := by decide +kernel

private def node36 : Node := ⟨[23, 127, 991, 16381, 149503],[4],147575298894518980341,68,149504⟩
private def point36 : ℕ × Node := (48,node36)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass36 : run true 48 node36 = true := by
  apply cut_sound (refs := [point35])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass35
  · decide +kernel

private def node37 : Node := ⟨[23, 73, 127, 991, 16381],[4],72058733398660131,57,16382⟩
private def point37 : ℕ × Node := (49,node37)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass37 : run true 49 node37 = true := by
  apply cut_sound (refs := [point12, point34, point36])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass12
    · exact pass34
    · exact pass36
  · decide +kernel

private def node38 : Node := ⟨[18541, 94207, 262111, 2029567, 4194271],[4],81129649163234530137339616326333,107,4194272⟩
private def point38 : ℕ × Node := (44,node38)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass38 : run true 44 node38 = true := by decide +kernel

private def node39 : Node := ⟨[991, 18541, 94207, 131071, 262111],[4],1237941108399700711386846909,91,262112⟩
private def point39 : ℕ × Node := (46,node39)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass39 : run true 46 node39 = true := by
  apply cut_sound (refs := [point38])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass38
  · decide +kernel

private def node40 : Node := ⟨[18541, 94207, 1048447, 1048573, 2029567, 4194271],[4],340282412123737036597928736805697988393,129,4194272⟩
private def point40 : ℕ × Node := (42,node40)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass40 : run true 42 node40 = true := by decide +kernel

private def node41 : Node := ⟨[991, 18541, 94207, 1048573, 2096893, 4194271],[4],332307048346641565855611915058150491,119,4194272⟩
private def point41 : ℕ × Node := (42,node41)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass41 : run true 42 node41 = true := by decide +kernel

private def node42 : Node := ⟨[991, 18541, 94207, 131071, 1048447, 1048573],[4],5192301344553085790810788176149289,113,1048574⟩
private def point42 : ℕ × Node := (44,node42)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass42 : run true 44 node42 = true := by
  apply cut_sound (refs := [point40, point41])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass40
    · exact pass41
  · decide +kernel

private def node43 : Node := ⟨[94207, 131071, 524287, 2029567, 2096893, 2373247],[4],1361130048445969402283566963324631634291,131,2373248⟩
private def point43 : ℕ × Node := (42,node43)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass43 : run true 42 node43 = true := by decide +kernel

private def node44 : Node := ⟨[18541, 94207, 131071, 524287, 1048447, 2029567],[4],5316919027712924115751113515227390467,123,2029568⟩
private def point44 : ℕ × Node := (44,node44)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass44 : run true 44 node44 = true := by
  apply cut_sound (refs := [point43])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass43
  · decide +kernel

private def node45 : Node := ⟨[8191, 18541, 94207, 131071, 1048573, 2029567],[4],83076859817535932282460131203547529,117,2029568⟩
private def point45 : ℕ × Node := (44,node45)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass45 : run true 44 node45 = true := by decide +kernel

private def node46 : Node := ⟨[991, 8191, 18541, 94207, 131071, 524287],[4],20282465815273856829203443281123,105,524288⟩
private def point46 : ℕ × Node := (46,node46)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass46 : run true 46 node46 = true := by
  apply cut_sound (refs := [point42, point44, point45])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass42
    · exact pass44
    · exact pass45
  · decide +kernel

private def node47 : Node := ⟨[8191, 18541, 94207, 160541],[],590299398953866327129,70,160542⟩
private def point47 : ℕ × Node := (47,node47)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass47 : run true 47 node47 = true := by decide +kernel

private def node48 : Node := ⟨[991, 18541, 94207, 165887, 262111],[],19342860791319411363215533,85,262112⟩
private def point48 : ℕ × Node := (46,node48)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass48 : run true 46 node48 = true := by decide +kernel

private def node49 : Node := ⟨[991, 18541, 94207, 524287, 663547, 1048447],[],162259587043720002777352969585727,108,1048448⟩
private def point49 : ℕ × Node := (44,node49)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass49 : run true 44 node49 = true := by decide +kernel

private def node50 : Node := ⟨[991, 8191, 18541, 94207, 165887],[],604466705867732748629773,80,165888⟩
private def point50 : ℕ × Node := (47,node50)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass50 : run true 47 node50 = true := by
  apply cut_sound (refs := [point48, point49])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass48
    · exact pass49
  · decide +kernel

private def node51 : Node := ⟨[23, 18541, 131071, 160541, 262111],[],604466082986251954709471,80,262112⟩
private def point51 : ℕ × Node := (46,node51)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass51 : run true 46 node51 = true := by decide +kernel

private def node52 : Node := ⟨[18541, 131071, 165887, 262111, 364687],[],9903547135369544617386767293,94,364688⟩
private def point52 : ℕ × Node := (45,node52)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass52 : run true 45 node52 = true := by decide +kernel

private def node53 : Node := ⟨[23, 991, 18541, 131071, 524221, 16777183, 21233503],[],2658456049033335243280161035711889919,122,21233504⟩
private def point53 : ℕ × Node := (41,node53)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass53 : run true 41 node53 = true := by decide +kernel

private def node54 : Node := ⟨[23, 991, 18541, 131071, 524221, 524287, 663547],[],2596148762393548960836151130096059,112,663548⟩
private def point54 : ℕ × Node := (43,node54)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass54 : run true 43 node54 = true := by
  apply cut_sound (refs := [point53])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass53
  · decide +kernel

private def node55 : Node := ⟨[23, 991, 18541, 131071, 165887, 524221, 1048573],[],1298075099518267675137170225720381,111,1048574⟩
private def point55 : ℕ × Node := (43,node55)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass55 : run true 43 node55 = true := by decide +kernel

private def node56 : Node := ⟨[23, 991, 18541, 131071, 165887, 524221, 524287],[],649038168731346319802857374863039,110,524288⟩
private def point56 : ℕ × Node := (44,node56)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass56 : run true 44 node56 = true := by
  apply cut_sound (refs := [point54, point55])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass54
    · exact pass55
  · decide +kernel

private def node57 : Node := ⟨[23, 991, 18541, 131071, 262111, 663547, 1048573],[],2596151238897377936566092596127451,112,1048574⟩
private def point57 : ℕ × Node := (43,node57)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass57 : run true 43 node57 = true := by decide +kernel

private def node58 : Node := ⟨[23, 991, 18541, 131071, 165887, 262111, 524287],[],324519703415814923915384445458549,109,524288⟩
private def point58 : ℕ × Node := (45,node58)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass58 : run true 45 node58 = true := by
  apply cut_sound (refs := [point57])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass57
  · decide +kernel

private def node59 : Node := ⟨[18541, 131071, 524287, 663547, 729373, 1048447],[],166153629766054643566282404748575293,118,1048448⟩
private def point59 : ℕ × Node := (42,node59)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass59 : run true 42 node59 = true := by decide +kernel

private def node60 : Node := ⟨[18541, 131071, 364687, 524287, 663547, 1048447],[],83076928784713952666546240867901167,117,1048448⟩
private def point60 : ℕ × Node := (43,node60)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass60 : run true 43 node60 = true := by decide +kernel

private def node61 : Node := ⟨[8191, 18541, 131071, 165887, 364687, 524287],[],162260025828490923945735497625571,108,524288⟩
private def point61 : ℕ × Node := (45,node61)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass61 : run true 45 node61 = true := by
  apply cut_sound (refs := [point59, point60])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass59
    · exact pass60
  · decide +kernel

private def node62 : Node := ⟨[23, 991, 8191, 18541, 131071, 165887],[],19342992335072348967698987,85,165888⟩
private def point62 : ℕ × Node := (47,node62)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass62 : run true 47 node62 = true := by
  apply cut_sound (refs := [point52, point56, point58, point61])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass52
    · exact pass56
    · exact pass58
    · exact pass61
  · decide +kernel

private def node63 : Node := ⟨[991, 18541, 131071, 524221, 1048573, 1907701],[],649037719869051447574410861866681,110,1907702⟩
private def point63 : ℕ × Node := (41,node63)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass63 : run true 41 node63 = true := by decide +kernel

private def node64 : Node := ⟨[991, 18541, 131071, 524221, 524287, 953851],[],162259669765396459897734290542589,108,953852⟩
private def point64 : ℕ × Node := (43,node64)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass64 : run true 43 node64 = true := by
  apply cut_sound (refs := [point63])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass63
  · decide +kernel

private def node65 : Node := ⟨[991, 18541, 131071, 238463, 262111],[],38685908052534932692800301,86,262112⟩
private def point65 : ℕ × Node := (46,node65)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass65 : run true 46 node65 = true := by
  apply cut_sound (refs := [point64])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass64
  · decide +kernel

private def node66 : Node := ⟨[23, 991, 8191, 18541, 131071],[4],9444877411375576545381,74,131072⟩
private def point66 : ℕ × Node := (48,node66)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass66 : run true 48 node66 = true := by
  apply cut_sound (refs := [point51, point62, point65])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass51
    · exact pass62
    · exact pass65
  · decide +kernel

private def node67 : Node := ⟨[23, 991, 8191, 18541, 165887],[],147576445858140618197,68,165888⟩
private def point67 : ℕ × Node := (48,node67)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass67 : run true 48 node67 = true := by decide +kernel

private def node68 : Node := ⟨[23, 991, 8191, 18541],[4],72059245839091611,57,18542⟩
private def point68 : ℕ × Node := (49,node68)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass68 : run true 49 node68 = true := by
  apply cut_sound (refs := [point39, point46, point47, point50, point66, point67])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass39
    · exact pass46
    · exact pass47
    · exact pass50
    · exact pass66
    · exact pass67
  · decide +kernel

private def node69 : Node := ⟨[23, 73, 127, 991, 8191],[4],36031566160089441,56,8192⟩
private def point69 : ℕ × Node := (50,node69)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass69 : run true 50 node69 = true := by
  apply cut_sound (refs := [point37, point68])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass37
    · exact pass68
  · decide +kernel

private def node70 : Node := ⟨[73, 127, 1471, 2591, 8191, 63487, 524287],[],2475885810307292646023548393,92,524288⟩
private def point70 : ℕ × Node := (47,node70)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass70 : run true 47 node70 = true := by decide +kernel

private def node71 : Node := ⟨[31, 1471, 2591, 8191, 74167],[],18446863802972026039,65,74168⟩
private def point71 : ℕ × Node := (48,node71)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass71 : run true 48 node71 = true := by decide +kernel

private def node72 : Node := ⟨[127, 2591, 131071, 149503, 2096893, 8126431, 24100861],[],680564760588449363514332084881799347831,130,24100862⟩
private def point72 : ℕ × Node := (41,node72)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass72 : run true 41 node72 = true := by decide +kernel

private def node73 : Node := ⟨[127, 1471, 2591, 131071, 149503, 2096893, 8126431],[],41538381671327385927398299042558141,116,8126432⟩
private def point73 : ℕ × Node := (43,node73)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass73 : run true 43 node73 = true := by
  apply cut_sound (refs := [point72])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass72
  · decide +kernel

private def node74 : Node := ⟨[127, 1471, 2591, 131071, 149503, 253951, 2096893],[],1298074586963854241012902889368861,111,2096894⟩
private def point74 : ℕ × Node := (44,node74)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass74 : run true 44 node74 = true := by
  apply cut_sound (refs := [point73])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass73
  · decide +kernel

private def node75 : Node := ⟨[127, 1471, 2591, 149503, 253951, 1048447, 4194271],[],20769198344366348941581401505725119,115,4194272⟩
private def point75 : ℕ × Node := (44,node75)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass75 : run true 44 node75 = true := by decide +kernel

private def node76 : Node := ⟨[31, 127, 1471, 2591, 131071, 149503, 1048447, 1048573],[],83076902636244048856765929068287747,117,1048574⟩
private def point76 : ℕ × Node := (44,node76)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass76 : run true 44 node76 = true := by decide +kernel

private def node77 : Node := ⟨[31, 127, 1471, 2591, 8191, 131071, 149503],[],618973520101102293047427967,90,149504⟩
private def point77 : ℕ × Node := (47,node77)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass77 : run true 47 node77 = true := by
  apply cut_sound (refs := [point74, point75, point76])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass74
    · exact pass75
    · exact pass76
  · decide +kernel

private def node78 : Node := ⟨[73, 127, 1471, 2591, 262111, 507901, 524287, 4194271],[],2658457258323325259871555205637174149,122,4194272⟩
private def point78 : ℕ × Node := (43,node78)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass78 : run true 43 node78 = true := by decide +kernel

private def node79 : Node := ⟨[73, 127, 1471, 2591, 131071, 262111, 507901],[],158456740544415216056047724827,98,507902⟩
private def point79 : ℕ × Node := (45,node79)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass79 : run true 45 node79 = true := by
  apply cut_sound (refs := [point78])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass78
  · decide +kernel

private def node80 : Node := ⟨[73, 524221, 524287, 4194271, 5264911, 8126431, 12050431],[],11150374180590771405332865665076996829667627,144,12050432⟩
private def point80 : ℕ × Node := (40,node80)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass80 : run true 40 node80 = true := by decide +kernel

private def node81 : Node := ⟨[73, 1471, 253951, 524221, 524287, 4194271, 5264911],[],42535310661362188344048341836660676747,126,5264912⟩
private def point81 : ℕ × Node := (42,node81)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass81 : run true 42 node81 = true := by
  apply cut_sound (refs := [point80])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass80
  · decide +kernel

private def node82 : Node := ⟨[73, 127, 2591, 524221, 524287, 4194271, 8126431, 12050431],[],696898518653526615421346491356309982406149,140,12050432⟩
private def point82 : ℕ × Node := (41,node82)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass82 : run true 41 node82 = true := by decide +kernel

private def node83 : Node := ⟨[73, 127, 1471, 2591, 253951, 524221, 524287, 4194271],[],2658457421273760868878413181105255589,122,4194272⟩
private def point83 : ℕ × Node := (43,node83)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass83 : run true 43 node83 = true := by
  apply cut_sound (refs := [point81, point82])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass81
    · exact pass82
  · decide +kernel

private def node84 : Node := ⟨[73, 127, 1471, 2591, 131071, 253951, 524221, 524287],[],83076814222012147246747407132406789,117,524288⟩
private def point84 : ℕ × Node := (44,node84)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass84 : run true 44 node84 = true := by
  apply cut_sound (refs := [point83])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass83
  · decide +kernel

private def node85 : Node := ⟨[127, 1471, 262111, 756571, 1048573, 33554167, 65011447],[],21778071520329795262264456876669543538753,135,65011448⟩
private def point85 : ℕ × Node := (39,node85)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass85 : run true 39 node85 = true := by decide +kernel

private def node86 : Node := ⟨[127, 1471, 262111, 756571, 1048573, 4194271, 8126431],[],340282382880629683005732075607246766897,129,8126432⟩
private def point86 : ℕ × Node := (41,node86)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass86 : run true 41 node86 = true := by
  apply cut_sound (refs := [point85])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass85
  · decide +kernel

private def node87 : Node := ⟨[127, 1471, 253951, 262111, 756571, 1048573, 4194271],[],10633825773567607800889303844767269137,124,4194272⟩
private def point87 : ℕ × Node := (42,node87)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass87 : run true 42 node87 = true := by
  apply cut_sound (refs := [point86])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass86
  · decide +kernel

private def node88 : Node := ⟨[127, 1471, 131071, 262111, 1048573, 8126431, 12105133],[],170141189839576427362352799784177191431,128,12105134⟩
private def point88 : ℕ × Node := (40,node88)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass88 : run true 40 node88 = true := by decide +kernel

private def node89 : Node := ⟨[127, 1471, 131071, 262111, 1048573, 6052567, 8126431],[],85070601947434660836132374450682862469,127,8126432⟩
private def point89 : ℕ × Node := (41,node89)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass89 : run true 41 node89 = true := by
  apply cut_sound (refs := [point88])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass88
  · decide +kernel

private def node90 : Node := ⟨[127, 1471, 131071, 253951, 262111, 1048573, 6052567],[],2658456637994339649717896161811422949,122,6052568⟩
private def point90 : ℕ × Node := (42,node90)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass90 : run true 42 node90 = true := by
  apply cut_sound (refs := [point89])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass89
  · decide +kernel

private def node91 : Node := ⟨[127, 1471, 131071, 262111, 756571, 1048573, 8126431],[],10633827000340944393255540445983924497,124,8126432⟩
private def point91 : ℕ × Node := (42,node91)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass91 : run true 42 node91 = true := by decide +kernel

private def node92 : Node := ⟨[127, 1471, 131071, 253951, 262111, 756571, 1048573],[],332307134652787080775267488495018737,119,1048574⟩
private def point92 : ℕ × Node := (43,node92)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass92 : run true 43 node92 = true := by
  apply cut_sound (refs := [point87, point90, point91])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass87
    · exact pass90
    · exact pass91
  · decide +kernel

private def node93 : Node := ⟨[73, 127, 1471, 2591, 131071, 253951, 262111, 524287],[],41538486349356141640629066044439799,116,524288⟩
private def point93 : ℕ × Node := (45,node93)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass93 : run true 45 node93 = true := by
  apply cut_sound (refs := [point92])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass92
  · decide +kernel

private def node94 : Node := ⟨[127, 1471, 131071, 507901, 756571, 1048447, 1048573],[],2658459449878648480788617946848474099,122,1048574⟩
private def point94 : ℕ × Node := (42,node94)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass94 : run true 42 node94 = true := by decide +kernel

private def node95 : Node := ⟨[73, 127, 1471, 2591, 8191, 131071, 507901],[],4951792033906646553235411387,93,507902⟩
private def point95 : ℕ × Node := (46,node95)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass95 : run true 46 node95 = true := by
  apply cut_sound (refs := [point94])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass94
  · decide +kernel

private def node96 : Node := ⟨[31, 73, 127, 1471, 2591, 8191, 131071],[],302235185697815210346697,79,131072⟩
private def point96 : ℕ × Node := (48,node96)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass96 : run true 48 node96 = true := by
  apply cut_sound (refs := [point77, point79, point84, point93, point95])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass77
    · exact pass79
    · exact pass84
    · exact pass93
    · exact pass95
  · decide +kernel

private def node97 : Node := ⟨[127, 1471, 2591, 149503, 253951, 262111],[],1237946887307837418817496257,91,262112⟩
private def point97 : ℕ × Node := (46,node97)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass97 : run true 46 node97 = true := by decide +kernel

private def node98 : Node := ⟨[31, 73, 127, 1471, 2591, 8191],[],2305889065451665207,62,8192⟩
private def point98 : ℕ × Node := (49,node98)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass98 : run true 49 node98 = true := by
  apply cut_sound (refs := [point70, point71, point96, point97])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass70
    · exact pass71
    · exact pass96
    · exact pass97
  · decide +kernel

private def node99 : Node := ⟨[31, 73, 127, 1471, 2591],[],281514963429577,49,2592⟩
private def point99 : ℕ × Node := (50,node99)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass99 : run true 50 node99 = true := by
  apply cut_sound (refs := [point98])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass98
  · decide +kernel

private def node100 : Node := ⟨[127, 1471, 7933, 8191, 47303],[],147574928746257683221,68,47304⟩
private def point100 : ℕ × Node := (47,node100)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass100 : run true 47 node100 = true := by decide +kernel

private def node101 : Node := ⟨[73, 127, 63463, 262111, 4194271, 12050431],[4],162259314419752906661362398092751,108,12050432⟩
private def point101 : ℕ × Node := (43,node101)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass101 : run true 43 node101 = true := by decide +kernel

private def node102 : Node := ⟨[73, 127, 1471, 63463, 262111, 4194271],[4],19807046860934395267593672591,95,4194272⟩
private def point102 : ℕ × Node := (44,node102)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass102 : run true 44 node102 = true := by
  apply cut_sound (refs := [point101])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass101
  · decide +kernel

private def node103 : Node := ⟨[73, 1471, 8191, 63463, 131071, 524287, 658367],[],649037718700921496830031694634657,110,658368⟩
private def point103 : ℕ × Node := (44,node103)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass103 : run true 44 node103 = true := by decide +kernel

private def node104 : Node := ⟨[127, 1471, 131071, 1048573, 2096893, 20562011, 38273023],[],10889035760734972668361618115644297095283,134,38273024⟩
private def point104 : ℕ × Node := (40,node104)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass104 : run true 40 node104 = true := by decide +kernel

private def node105 : Node := ⟨[73, 127, 1471, 1048573, 2096893, 67108351, 82248043],[],42535295900747014601946220275097299749,126,82248044⟩
private def point105 : ℕ × Node := (39,node105)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass105 : run true 39 node105 = true := by decide +kernel

private def node106 : Node := ⟨[73, 127, 1471, 63463, 131071, 1048573, 2096893],[4],5192297255904662740073276326964409,113,2096894⟩
private def point106 : ℕ × Node := (42,node106)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass106 : run true 42 node106 = true := by
  apply cut_sound (refs := [point104, point105])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass104
    · exact pass105
  · decide +kernel

private def node107 : Node := ⟨[73, 127, 1471, 63463, 1048447, 1048573, 4194271],[4],83076775906249161725879654793860211,117,4194272⟩
private def point107 : ℕ × Node := (42,node107)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass107 : run true 42 node107 = true := by decide +kernel

private def node108 : Node := ⟨[127, 1471, 63463, 524287, 1513727, 2096893, 4194271],[],21267650722149499488794817460035762709,125,4194272⟩
private def point108 : ℕ × Node := (41,node108)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass108 : run true 41 node108 = true := by decide +kernel

private def node109 : Node := ⟨[127, 1471, 63463, 131071, 524287, 1513727, 2096893],[],664614243524764386348861463483009909,120,2096894⟩
private def point109 : ℕ × Node := (42,node109)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass109 : run true 42 node109 = true := by
  apply cut_sound (refs := [point108])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass108
  · decide +kernel

private def node110 : Node := ⟨[73, 127, 1471, 63463, 131071, 524287, 1048447],[4],1298076170966951634607870642041009,111,1048448⟩
private def point110 : ℕ × Node := (44,node110)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass110 : run true 44 node110 = true := by
  apply cut_sound (refs := [point106, point107, point109])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass106
    · exact pass107
    · exact pass109
  · decide +kernel

private def node111 : Node := ⟨[73, 127, 1471, 8191, 63463, 131071, 524287],[4],10141229758290405560865802876977,104,524288⟩
private def point111 : ℕ × Node := (45,node111)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass111 : run true 45 node111 = true := by
  apply cut_sound (refs := [point103, point110])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass103
    · exact pass110
  · decide +kernel

private def node112 : Node := ⟨[73, 127, 1471, 8191, 63463, 131071],[4],19342897608161952443729871,85,131072⟩
private def point112 : ℕ × Node := (46,node112)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass112 : run true 46 node112 = true := by
  apply cut_sound (refs := [point102, point111])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass102
    · exact pass111
  · decide +kernel

private def node113 : Node := ⟨[1471, 8191, 63463, 149503, 524287, 658367],[],10141223893705196330440192086937,104,658368⟩
private def point113 : ℕ × Node := (44,node113)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass113 : run true 44 node113 = true := by decide +kernel

private def node114 : Node := ⟨[73, 63463, 663547, 1048573, 2096893, 5978143],[],10384593752848758211560341396909267,114,5978144⟩
private def point114 : ℕ × Node := (40,node114)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass114 : run true 40 node114 = true := by decide +kernel

private def node115 : Node := ⟨[73, 127, 1471, 63463, 524287, 663547, 1048447],[],81129768327109475986499894451173,107,1048448⟩
private def point115 : ℕ × Node := (43,node115)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass115 : run true 43 node115 = true := by
  apply cut_sound (refs := [point114])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass114
  · decide +kernel

private def node116 : Node := ⟨[73, 127, 1471, 8191, 63463, 165887],[],302233259075696680183327,79,165888⟩
private def point116 : ℕ × Node := (46,node116)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass116 : run true 46 node116 = true := by
  apply cut_sound (refs := [point115])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass115
  · decide +kernel

private def node117 : Node := ⟨[73, 127, 1471, 63463, 262111],[4],4722405123782987619921,73,262112⟩
private def point117 : ℕ × Node := (46,node117)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass117 : run true 46 node117 = true := by decide +kernel

private def node118 : Node := ⟨[73, 127, 1471, 8191, 63463],[4],147575723143654602801,68,63464⟩
private def point118 : ℕ × Node := (47,node118)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass118 : run true 47 node118 = true := by
  apply cut_sound (refs := [point112, point113, point116, point117])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass112
    · exact pass113
    · exact pass116
    · exact pass117
  · decide +kernel

private def node119 : Node := ⟨[7933, 8191, 74167, 131071, 476603, 524287],[],40564926169099573351276892655367,106,524288⟩
private def point119 : ℕ × Node := (44,node119)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass119 : run true 44 node119 = true := by decide +kernel

private def node120 : Node := ⟨[1471, 7933, 8191, 74167, 131071],[4],19342941595782211256388597,85,131072⟩
private def point120 : ℕ × Node := (46,node120)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass120 : run true 46 node120 = true := by
  apply cut_sound (refs := [point119])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass119
  · decide +kernel

private def node121 : Node := ⟨[1471, 7933, 74167, 165887, 262111],[],9671449385971170904158469,84,262112⟩
private def point121 : ℕ × Node := (45,node121)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass121 : run true 45 node121 = true := by decide +kernel

private def node122 : Node := ⟨[1471, 7933, 8191, 74167],[4],147576058745124484107,68,74168⟩
private def point122 : ℕ × Node := (47,node122)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass122 : run true 47 node122 = true := by
  apply cut_sound (refs := [point120, point121])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass120
    · exact pass121
  · decide +kernel

private def node123 : Node := ⟨[127, 1471, 7933, 131071, 149503, 524221, 663547],[],2596148892766183790806193000911187,112,663548⟩
private def point123 : ℕ × Node := (42,node123)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass123 : run true 42 node123 = true := by decide +kernel

private def node124 : Node := ⟨[127, 7933, 131071, 149503, 262111, 524287, 663547, 12050431],[],5575186833672937071121985594468393753527919,143,12050432⟩
private def point124 : ℕ × Node := (41,node124)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass124 : run true 41 node124 = true := by decide +kernel

private def node125 : Node := ⟨[127, 1471, 7933, 131071, 149503, 262111, 524287, 663547],[],680564855508727482993798380278930040879,130,663548⟩
private def point125 : ℕ × Node := (42,node125)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass125 : run true 42 node125 = true := by
  apply cut_sound (refs := [point124])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass124
  · decide +kernel

private def node126 : Node := ⟨[127, 1471, 131071, 149503, 165887, 262111, 524287, 1015423],[],21778086749671832718687055923536774034529,135,1015424⟩
private def point126 : ℕ × Node := (42,node126)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass126 : run true 42 node126 = true := by decide +kernel

private def node127 : Node := ⟨[127, 1471, 7933, 131071, 149503, 165887, 262111],[],324519719712449924736149025969757,109,262112⟩
private def point127 : ℕ × Node := (44,node127)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass127 : run true 44 node127 = true := by
  apply cut_sound (refs := [point123, point125, point126])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass123
    · exact pass125
    · exact pass126
  · decide +kernel

private def node128 : Node := ⟨[127, 1471, 131071, 149503, 663547, 1015423, 1048573, 2096893],[],1393797445709483493127069232795028237950573,141,2096894⟩
private def point128 : ℕ × Node := (39,node128)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass128 : run true 39 node128 = true := by decide +kernel

private def node129 : Node := ⟨[127, 1471, 8191, 131071, 149503, 524287, 663547, 1015423],[],2722267127018604468153576943714102150469,132,1015424⟩
private def point129 : ℕ × Node := (42,node129)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass129 : run true 42 node129 = true := by
  apply cut_sound (refs := [point128])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass128
  · decide +kernel

private def node130 : Node := ⟨[127, 1471, 7933, 8191, 131071, 149503, 165887, 524287],[],5316941231524911908145586852994195779,123,524288⟩
private def point130 : ℕ × Node := (44,node130)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass130 : run true 44 node130 = true := by
  apply cut_sound (refs := [point129])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass129
  · decide +kernel

private def node131 : Node := ⟨[127, 1471, 7933, 131071, 149503, 262111],[4],158457849600682656890703135891,98,262112⟩
private def point131 : ℕ × Node := (45,node131)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass131 : run true 45 node131 = true := by decide +kernel

private def node132 : Node := ⟨[73, 127, 1471, 7933, 131071, 165887, 262111],[],158457954281913035228315678587,98,262112⟩
private def point132 : ℕ × Node := (45,node132)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass132 : run true 45 node132 = true := by decide +kernel

private def node133 : Node := ⟨[73, 127, 1471, 7933, 8191, 131071],[4],2417900299789621806975861,82,131072⟩
private def point133 : ℕ × Node := (47,node133)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass133 : run true 47 node133 = true := by
  apply cut_sound (refs := [point127, point130, point131, point132])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass127
    · exact pass130
    · exact pass131
    · exact pass132
  · decide +kernel

private def node134 : Node := ⟨[127, 1471, 7933, 8191, 149503],[4],37779727720450981028301,76,149504⟩
private def point134 : ℕ × Node := (47,node134)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass134 : run true 47 node134 = true := by decide +kernel

private def node135 : Node := ⟨[73, 127, 1471, 7933],[4],2252137231805301,52,7934⟩
private def point135 : ℕ × Node := (49,node135)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass135 : run true 49 node135 = true := by
  apply cut_sound (refs := [point100, point118, point122, point133, point134])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass100
    · exact pass118
    · exact pass122
    · exact pass133
    · exact pass134
  · decide +kernel

private def node136 : Node := ⟨[73, 127, 1471, 3967, 8191],[4],9224790723900190809,64,8192⟩
private def point136 : ℕ × Node := (49,node136)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass136 : run true 49 node136 = true := by decide +kernel

private def node137 : Node := ⟨[31, 73, 127, 1471],[4],8800737953607,44,1472⟩
private def point137 : ℕ × Node := (51,node137)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass137 : run true 51 node137 = true := by
  apply cut_sound (refs := [point99, point135, point136])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass99
    · exact pass135
    · exact pass136
  · decide +kernel

private def node138 : Node := ⟨[73, 127, 2591, 2851],[],17600472812827,45,2852⟩
private def point138 : ℕ × Node := (50,node138)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass138 : run true 50 node138 = true := by decide +kernel

private def node139 : Node := ⟨[23, 31, 73, 127, 2591],[],4401661562801,43,2592⟩
private def point139 : ℕ × Node := (51,node139)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass139 : run true 51 node139 = true := by
  apply cut_sound (refs := [point138])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass138
  · decide +kernel

private def node140 : Node := ⟨[23, 31, 73, 127],[4],137605012191,38,128⟩
private def point140 : ℕ × Node := (52,node140)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass140 : run true 52 node140 = true := by
  apply cut_sound (refs := [point8, point11, point69, point137, point139])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass8
    · exact pass11
    · exact pass69
    · exact pass137
    · exact pass139
  · decide +kernel

private def node141 : Node := ⟨[37],[4, 1],2310687,22,4⟩
private def point141 : ℕ × Node := (56,node141)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass141 : run true 56 node141 = true := by
  apply cut_sound (refs := [point6, point140])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass6
    · exact pass140
  · decide +kernel

theorem certified : run true 56 (start true [4, 1]) = true := pass141
#print axioms certified
end OMA.ElevenPiecesPresent41
