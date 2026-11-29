import CensusLayers

/-! Independently checked finite pieces of one exponent-eleven census tree. -/
namespace OMA.ElevenPiecesPresent32
open OMA.ElevenCensusReplay

private def node0 : Node := ⟨[71, 73, 487, 6781, 8191],[],36030804872216587,56,8192⟩
private def point0 : ℕ × Node := (47,node0)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass0 : run true 47 node0 = true := by decide +kernel

private def node1 : Node := ⟨[71, 73, 487, 3391, 8191],[],18018059183260057,55,8192⟩
private def point1 : ℕ × Node := (48,node1)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass1 : run true 48 node1 = true := by decide +kernel

private def node2 : Node := ⟨[71, 73, 487, 3391],[],2199738637927,42,3392⟩
private def point2 : ℕ × Node := (49,node2)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass2 : run true 49 node2 = true := by
  apply cut_sound (refs := [point0, point1])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass0
    · exact pass1
  · decide +kernel

private def node3 : Node := ⟨[53, 71, 73, 487],[],34381052141,36,488⟩
private def point3 : ℕ × Node := (50,node3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass3 : run true 50 node3 = true := by
  apply cut_sound (refs := [point2])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass2
  · decide +kernel

private def node4 : Node := ⟨[37, 127, 25741, 524221, 524287, 4636663, 33554167],[],1329227997681837355134495282011077421,121,33554168⟩
private def point4 : ℕ × Node := (39,node4)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass4 : run true 39 node4 = true := by decide +kernel

private def node5 : Node := ⟨[37, 127, 283, 25741, 131071, 262111],[],302233276047198484760549,79,262112⟩
private def point5 : ℕ × Node := (45,node5)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass5 : run true 45 node5 = true := by
  apply cut_sound (refs := [point4])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass4
  · decide +kernel

private def node6 : Node := ⟨[37, 283, 8191, 31231, 53593, 524287],[],19342885315359626033719217,85,524288⟩
private def point6 : ℕ × Node := (45,node6)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass6 : run true 45 node6 = true := by decide +kernel

private def node7 : Node := ⟨[37, 211, 8191, 31231, 71881, 131071, 524287],[],2535303356717306538710684695223,102,524288⟩
private def point7 : ℕ × Node := (44,node7)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass7 : run true 44 node7 = true := by decide +kernel

private def node8 : Node := ⟨[37, 127, 211, 283, 8191, 31231],[],18447192317586528539,65,31232⟩
private def point8 : ℕ × Node := (47,node8)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass8 : run true 47 node8 = true := by
  apply cut_sound (refs := [point6, point7])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass6
    · exact pass7
  · decide +kernel

private def node9 : Node := ⟨[283, 8191, 75181, 102967, 524287],[],2417863235161338138005129,82,524288⟩
private def point9 : ℕ × Node := (44,node9)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass9 : run true 44 node9 = true := by decide +kernel

private def node10 : Node := ⟨[283, 75181, 131071, 499711, 524221, 1728511],[],324518710477094842870867688292221,109,1728512⟩
private def point10 : ℕ × Node := (41,node10)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass10 : run true 41 node10 = true := by decide +kernel

private def node11 : Node := ⟨[283, 75181, 262111, 499711, 524287, 1728511, 4194271],[],2722259602469184901822171573158571200257,132,4194272⟩
private def point11 : ℕ × Node := (40,node11)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass11 : run true 40 node11 = true := by decide +kernel

private def node12 : Node := ⟨[211, 283, 262111, 499711, 4194271, 9623161, 16777183],[],1361129517461174466559614256728053014553,131,16777184⟩
private def point12 : ℕ × Node := (37,node12)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass12 : run true 37 node12 = true := by decide +kernel

private def node13 : Node := ⟨[211, 283, 75181, 131071, 262111, 499711, 524287],[],10384604745589894611140009633263757,114,524288⟩
private def point13 : ℕ × Node := (42,node13)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass13 : run true 42 node13 = true := by
  apply cut_sound (refs := [point11, point12])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass11
    · exact pass12
  · decide +kernel

private def node14 : Node := ⟨[131071, 262111, 499711, 1728511, 2405791, 4636663],[],85070594632199119105966607013406643081,127,4636664⟩
private def point14 : ℕ × Node := (39,node14)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass14 : run true 39 node14 = true := by decide +kernel

private def node15 : Node := ⟨[131071, 262111, 499711, 579583, 4811581, 55312351],[],680564750089499382557664575930444344451,130,55312352⟩
private def point15 : ℕ × Node := (38,node15)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass15 : run true 38 node15 = true := by decide +kernel

private def node16 : Node := ⟨[262111, 579583, 1728511, 4811581, 63963007, 67108351],[],1393796590821931521399738292318571802460067,141,67108352⟩
private def point16 : ℕ × Node := (37,node16)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass16 : run true 37 node16 = true := by decide +kernel

private def node17 : Node := ⟨[75181, 131071, 262111, 499711, 579583, 1728511],[],332307220079454063738304762479628211,119,1728512⟩
private def point17 : ℕ × Node := (41,node17)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass17 : run true 41 node17 = true := by
  apply cut_sound (refs := [point14, point15, point16])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass14
    · exact pass15
    · exact pass16
  · decide +kernel

private def node18 : Node := ⟨[211, 262111, 4636663, 33554167, 63963007, 76985287],[],10889035785576503251990351906992614993333,134,76985288⟩
private def point18 : ℕ × Node := (34,node18)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass18 : run true 34 node18 = true := by decide +kernel

private def node19 : Node := ⟨[211, 262111, 499711, 579583, 2405791, 4194271],[],41538399371639485742091848588435021,116,4194272⟩
private def point19 : ℕ × Node := (40,node19)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass19 : run true 40 node19 = true := by
  apply cut_sound (refs := [point18])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass18
  · decide +kernel

private def node20 : Node := ⟨[211, 283, 75181, 131071, 262111, 499711],[],19807099442843127163442941811,95,499712⟩
private def point20 : ℕ × Node := (43,node20)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass20 : run true 43 node20 = true := by
  apply cut_sound (refs := [point10, point13, point17, point19])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass10
    · exact pass13
    · exact pass17
    · exact pass19
  · decide +kernel

private def node21 : Node := ⟨[283, 131071, 524221, 524287, 2405791, 7995391, 55312351],[],2787593200617747619575158524202169140238737,142,55312352⟩
private def point21 : ℕ × Node := (38,node21)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass21 : run true 38 node21 = true := by decide +kernel

private def node22 : Node := ⟨[283, 75181, 524221, 524287, 1728511, 4194271, 7995391],[],87112304534281806906069819660952090767587,137,7995392⟩
private def point22 : ℕ × Node := (39,node22)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass22 : run true 39 node22 = true := by decide +kernel

private def node23 : Node := ⟨[61, 283, 75181, 131071, 524221, 524287, 1728511],[],20769199418772414569498280144306377,115,1728512⟩
private def point23 : ℕ × Node := (41,node23)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass23 : run true 41 node23 = true := by
  apply cut_sound (refs := [point21, point22])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass21
    · exact pass22
  · decide +kernel

private def node24 : Node := ⟨[211, 283, 524221, 524287, 4194271, 7995391, 9623161],[],1361129555704542593545277607181123839947,131,9623162⟩
private def point24 : ℕ × Node := (37,node24)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass24 : run true 37 node24 = true := by decide +kernel

private def node25 : Node := ⟨[61, 211, 283, 524221, 524287, 4194271, 4811581],[],5192298383281388845795696775945477,113,4811582⟩
private def point25 : ℕ × Node := (39,node25)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass25 : run true 39 node25 = true := by
  apply cut_sound (refs := [point24])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass24
  · decide +kernel

private def node26 : Node := ⟨[61, 211, 283, 75181, 131071, 524221, 524287],[],2535304130179663001371780168277,102,524288⟩
private def point26 : ℕ × Node := (42,node26)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass26 : run true 42 node26 = true := by
  apply cut_sound (refs := [point23, point25])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass23
    · exact pass25
  · decide +kernel

private def node27 : Node := ⟨[61, 524221, 579583, 1728511, 67108351, 76985287],[],42535296022933203529840149181775800577,126,76985288⟩
private def point27 : ℕ × Node := (36,node27)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass27 : run true 36 node27 = true := by decide +kernel

private def node28 : Node := ⟨[61, 131071, 524221, 579583, 1728511, 9623161],[],10384594045233245634219725980892351,114,9623162⟩
private def point28 : ℕ × Node := (38,node28)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass28 : run true 38 node28 = true := by
  apply cut_sound (refs := [point27])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass27
  · decide +kernel

private def node29 : Node := ⟨[61, 131071, 524221, 579583, 1728511, 4811581],[],5192297562179145216623163984772571,113,4811582⟩
private def point29 : ℕ × Node := (39,node29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass29 : run true 39 node29 = true := by
  apply cut_sound (refs := [point28])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass28
  · decide +kernel

private def node30 : Node := ⟨[61, 131071, 524221, 579583, 1728511, 2405791],[],2596149320652095007824882986712681,112,2405792⟩
private def point30 : ℕ × Node := (40,node30)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass30 : run true 40 node30 = true := by
  apply cut_sound (refs := [point29])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass29
  · decide +kernel

private def node31 : Node := ⟨[61, 75181, 131071, 524221, 579583, 1728511],[],81129699993035618964108905480171,107,1728512⟩
private def point31 : ℕ × Node := (41,node31)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass31 : run true 41 node31 = true := by
  apply cut_sound (refs := [point30])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass30
  · decide +kernel

private def node32 : Node := ⟨[211, 524221, 4194271, 4636663, 4811581, 7995391],[],21267650801237236185416841555186416861,125,7995392⟩
private def point32 : ℕ × Node := (37,node32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass32 : run true 37 node32 = true := by decide +kernel

private def node33 : Node := ⟨[61, 211, 131071, 524221, 579583, 2405791],[],316912942213033094178197483381,99,2405792⟩
private def point33 : ℕ × Node := (41,node33)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass33 : run true 41 node33 = true := by
  apply cut_sound (refs := [point32])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass32
  · decide +kernel

private def node34 : Node := ⟨[61, 211, 75181, 262111, 579583, 1048573, 4194271],[],166153523679691273359506421212975153,118,4194272⟩
private def point34 : ℕ × Node := (40,node34)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass34 : run true 40 node34 = true := by decide +kernel

private def node35 : Node := ⟨[61, 211, 75181, 131071, 262111, 1048573, 4636663],[],41538381864842111221469918407431833,116,4636664⟩
private def point35 : ℕ × Node := (40,node35)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass35 : run true 40 node35 = true := by decide +kernel

private def node36 : Node := ⟨[61, 131071, 262111, 1728511, 2405791, 4636663, 16777183],[],174224583765129367043061865003839036898373,138,16777184⟩
private def point36 : ℕ × Node := (38,node36)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass36 : run true 38 node36 = true := by decide +kernel

private def node37 : Node := ⟨[61, 262111, 524287, 579583, 1728511, 9623161, 67108351],[],1393796598518891447560906364246210583839627,141,67108352⟩
private def point37 : ℕ × Node := (37,node37)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass37 : run true 37 node37 = true := by decide +kernel

private def node38 : Node := ⟨[61, 131071, 262111, 524287, 579583, 1728511, 9623161],[],2722259022047339844831764053748170141067,132,9623162⟩
private def point38 : ℕ × Node := (38,node38)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass38 : run true 38 node38 = true := by
  apply cut_sound (refs := [point37])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass37
  · decide +kernel

private def node39 : Node := ⟨[262111, 579583, 4811581, 16777183, 31981567, 55312351, 67108351],[],374144423610490261698516567340343907201459045457181,169,67108352⟩
private def point39 : ℕ × Node := (35,node39)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass39 : run true 35 node39 = true := by decide +kernel

private def node40 : Node := ⟨[61, 131071, 262111, 524287, 579583, 1728511, 4811581],[],1361129652466747828279654067670454046807,131,4811582⟩
private def point40 : ℕ × Node := (39,node40)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass40 : run true 39 node40 = true := by
  apply cut_sound (refs := [point38, point39])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass38
    · exact pass39
  · decide +kernel

private def node41 : Node := ⟨[61, 131071, 262111, 524287, 579583, 1728511, 2405791],[],680564967676451820003599074631595999677,130,2405792⟩
private def point41 : ℕ × Node := (40,node41)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass41 : run true 40 node41 = true := by
  apply cut_sound (refs := [point36, point40])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass36
    · exact pass40
  · decide +kernel

private def node42 : Node := ⟨[75181, 262111, 524287, 1728511, 4194271, 4636663, 7995391],[],713623974867929474283719606091402747724702037,150,7995392⟩
private def point42 : ℕ × Node := (38,node42)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass42 : run true 38 node42 = true := by decide +kernel

private def node43 : Node := ⟨[61, 75181, 262111, 524287, 579583, 1728511, 4194271],[],680565088301969656271365695167169270407,130,4194272⟩
private def point43 : ℕ × Node := (40,node43)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass43 : run true 40 node43 = true := by
  apply cut_sound (refs := [point42])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass42
  · decide +kernel

private def node44 : Node := ⟨[211, 262111, 524287, 4636663, 7995391, 9623161, 33554167],[],89202980919562970833270088880583013835287669,147,33554168⟩
private def point44 : ℕ × Node := (35,node44)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass44 : run true 35 node44 = true := by decide +kernel

private def node45 : Node := ⟨[211, 262111, 524287, 4194271, 4636663, 4811581, 7995391],[],5575187052978344346718951208381333009868737,143,7995392⟩
private def point45 : ℕ × Node := (37,node45)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass45 : run true 37 node45 = true := by
  apply cut_sound (refs := [point44])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass44
  · decide +kernel

private def node46 : Node := ⟨[61, 211, 262111, 524287, 2405791, 4194271, 4636663],[],21267657886429963647183397536206238497,125,4636664⟩
private def point46 : ℕ × Node := (39,node46)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass46 : run true 39 node46 = true := by
  apply cut_sound (refs := [point45])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass45
  · decide +kernel

private def node47 : Node := ⟨[61, 211, 131071, 262111, 524287, 579583, 2405791],[],83076826343443191290515018271371577,117,2405792⟩
private def point47 : ℕ × Node := (41,node47)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass47 : run true 41 node47 = true := by
  apply cut_sound (refs := [point46])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass46
  · decide +kernel

private def node48 : Node := ⟨[61, 211, 75181, 131071, 262111, 524287, 579583],[],2596151902358269095034526934658907,112,579584⟩
private def point48 : ℕ × Node := (42,node48)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass48 : run true 42 node48 = true := by
  apply cut_sound (refs := [point34, point35, point41, point43, point47])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass34
    · exact pass35
    · exact pass41
    · exact pass43
    · exact pass47
  · decide +kernel

private def node49 : Node := ⟨[61, 283, 75181, 131071, 262111, 1048573, 1728511],[],20769219230811936499398347034362153,115,1728512⟩
private def point49 : ℕ × Node := (41,node49)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass49 : run true 41 node49 = true := by decide +kernel

private def node50 : Node := ⟨[61, 211, 283, 75181, 131071, 262111],[],2417863657220735098827161,82,262112⟩
private def point50 : ℕ × Node := (44,node50)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass50 : run true 44 node50 = true := by
  apply cut_sound (refs := [point20, point26, point31, point33, point48, point49])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pass20
    · exact pass26
    · exact pass31
    · exact pass33
    · exact pass48
    · exact pass49
  · decide +kernel

private def node51 : Node := ⟨[131071, 499711, 1048447, 1048573, 2405791, 4636663, 55312351],[],11417981728734760903689466175402458465888851941,154,55312352⟩
private def point51 : ℕ × Node := (36,node51)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass51 : run true 36 node51 = true := by decide +kernel

private def node52 : Node := ⟨[1048447, 1048573, 1728511, 63963007, 67108351, 593492863, 1231764991],[],1532495543060961900127343345778240791117934645487337597,181,1231764992⟩
private def point52 : ℕ × Node := (33,node52)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass52 : run true 33 node52 = true := by decide +kernel

private def node53 : Node := ⟨[1048447, 1048573, 1728511, 2405791, 4636663, 63963007, 67108351],[],23384026289173451814904977072302296940085901843397,165,67108352⟩
private def point53 : ℕ × Node := (35,node53)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass53 : run true 35 node53 = true := by
  apply cut_sound (refs := [point52])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass52
  · decide +kernel

private def node54 : Node := ⟨[131071, 579583, 1048447, 1048573, 55312351, 63963007, 153970591],[],11692013123165031544932108087757525502912561206397,164,153970592⟩
private def point54 : ℕ × Node := (34,node54)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass54 : run true 34 node54 = true := by decide +kernel

private def node55 : Node := ⟨[499711, 579583, 1048447, 1048573, 55312351, 67108351, 153970591],[],46768052526929959292723431611846292458839079563261,166,153970592⟩
private def point55 : ℕ × Node := (34,node55)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass55 : run true 34 node55 = true := by decide +kernel

private def node56 : Node := ⟨[131071, 499711, 579583, 1048447, 1048573, 4811581, 55312351],[],2854495454564223578156423917367004249020437271,152,55312352⟩
private def point56 : ℕ × Node := (36,node56)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass56 : run true 36 node56 = true := by
  apply cut_sound (refs := [point54, point55])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass54
    · exact pass55
  · decide +kernel

private def node57 : Node := ⟨[579583, 1048447, 1048573, 1728511, 63963007, 153970591, 536866807],[],1496577681733438269826673424615791486078717263310789,171,536866808⟩
private def point57 : ℕ × Node := (33,node57)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass57 : run true 33 node57 = true := by decide +kernel

private def node58 : Node := ⟨[579583, 1048447, 1048573, 1728511, 4811581, 63963007, 67108351],[],5846006618128694688169043410188744826776340846007,163,67108352⟩
private def point58 : ℕ × Node := (35,node58)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass58 : run true 35 node58 = true := by
  apply cut_sound (refs := [point57])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass57
  · decide +kernel

private def node59 : Node := ⟨[75181, 131071, 499711, 579583, 1048447, 1048573, 1728511],[],1393797502898777370681343291449282650084231,141,1728512⟩
private def point59 : ℕ × Node := (39,node59)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass59 : run true 39 node59 = true := by
  apply cut_sound (refs := [point51, point53, point56, point58])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass51
    · exact pass53
    · exact pass56
    · exact pass58
  · decide +kernel

private def node60 : Node := ⟨[211, 579583, 1048573, 2096893, 9623161, 67108351, 127926013],[],5708990780375711505589476894091231149327707207,153,127926014⟩
private def point60 : ℕ × Node := (33,node60)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass60 : run true 33 node60 = true := by decide +kernel

private def node61 : Node := ⟨[211, 579583, 1048573, 2096893, 9623161, 63963007, 67108351],[],2854495412501498797293090418624206451607822573,152,67108352⟩
private def point61 : ℕ × Node := (34,node61)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass61 : run true 34 node61 = true := by
  apply cut_sound (refs := [point60])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass60
  · decide +kernel

private def node62 : Node := ⟨[211, 131071, 499711, 579583, 1048573, 2096893, 9623161],[],43556144709234725569829979691285963878509,136,9623162⟩
private def point62 : ℕ × Node := (36,node62)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass62 : run true 36 node62 = true := by
  apply cut_sound (refs := [point61])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass61
  · decide +kernel

private def node63 : Node := ⟨[211, 1048447, 1048573, 33554167, 63963007, 76985287, 593492863],[],5846006565210826115877569387640251324150678553593,163,593492864⟩
private def point63 : ℕ × Node := (31,node63)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass63 : run true 31 node63 = true := by decide +kernel

private def node64 : Node := ⟨[211, 1048447, 1048573, 4636663, 33554167, 63963007, 76985287],[],45671926367664044935487688433423015948534595393,156,76985288⟩
private def point64 : ℕ × Node := (32,node64)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass64 : run true 32 node64 = true := by
  apply cut_sound (refs := [point63])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass63
  · decide +kernel

private def node65 : Node := ⟨[211, 1048447, 1048573, 4636663, 9623161, 33554167, 127926013],[],11417981650975253065816864478638410723269656061,154,127926014⟩
private def point65 : ℕ × Node := (32,node65)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass65 : run true 32 node65 = true := by decide +kernel

private def node66 : Node := ⟨[211, 75181, 131071, 499711, 579583, 1048447, 1048573],[],170141395172863826272302250026640639931,128,1048574⟩
private def point66 : ℕ × Node := (40,node66)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass66 : run true 40 node66 = true := by
  apply cut_sound (refs := [point59, point62, point64, point65])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass59
    · exact pass62
    · exact pass64
    · exact pass65
  · decide +kernel

private def node67 : Node := ⟨[499711, 524287, 1728511, 2096893, 4636663, 4811581, 33554167],[],182687711095186740001014256921201971528334781927,158,33554168⟩
private def point67 : ℕ × Node := (34,node67)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass67 : run true 34 node67 = true := by decide +kernel

private def node68 : Node := ⟨[499711, 524287, 579583, 1728511, 2096893, 4194271, 4811581],[],2854496186569323939621605071325508467591971991,152,4811582⟩
private def point68 : ℕ × Node := (36,node68)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass68 : run true 36 node68 = true := by decide +kernel

private def node69 : Node := ⟨[499711, 524287, 579583, 1728511, 2096893, 2405791, 4194271],[],1427248389912338669976916295527242779817394301,151,4194272⟩
private def point69 : ℕ × Node := (37,node69)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass69 : run true 37 node69 = true := by
  apply cut_sound (refs := [point67, point68])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass67
    · exact pass68
  · decide +kernel

private def node70 : Node := ⟨[75181, 131071, 499711, 524287, 579583, 1728511, 2096893],[],1393798167434613244973692903139842379824391,141,2096894⟩
private def point70 : ℕ × Node := (39,node70)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass70 : run true 39 node70 = true := by
  apply cut_sound (refs := [point69])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass69
  · decide +kernel

private def node71 : Node := ⟨[211, 75181, 131071, 499711, 524287, 579583, 1048447],[],85070778716403394789706133726233024489,127,1048448⟩
private def point71 : ℕ × Node := (41,node71)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass71 : run true 41 node71 = true := by
  apply cut_sound (refs := [point66, point70])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass66
    · exact pass70
  · decide +kernel

private def node72 : Node := ⟨[211, 8191, 75181, 131071, 499711, 524287, 579583],[],664616092626580272271734232967021417,120,579584⟩
private def point72 : ℕ × Node := (42,node72)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass72 : run true 42 node72 = true := by
  apply cut_sound (refs := [point71])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass71
  · decide +kernel

private def node73 : Node := ⟨[211, 283, 8191, 75181, 131071, 499711, 524287],[],324520136396896073647606620500717,109,524288⟩
private def point73 : ℕ × Node := (43,node73)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass73 : run true 43 node73 = true := by
  apply cut_sound (refs := [point72])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass72
  · decide +kernel

private def node74 : Node := ⟨[61, 211, 75181, 131071, 579583, 1048447, 1048573],[],20769254840387130566688420410247281,115,1048574⟩
private def point74 : ℕ × Node := (41,node74)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass74 : run true 41 node74 = true := by decide +kernel

private def node75 : Node := ⟨[61, 211, 283, 8191, 75181, 131071, 524287],[],39614353736881238340768972167,96,524288⟩
private def point75 : ℕ × Node := (44,node75)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass75 : run true 44 node75 = true := by
  apply cut_sound (refs := [point74])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass74
  · decide +kernel

private def node76 : Node := ⟨[61, 211, 283, 8191, 75181],[],576470215045627271,60,75182⟩
private def point76 : ℕ × Node := (46,node76)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass76 : run true 46 node76 = true := by
  apply cut_sound (refs := [point9, point50, point73, point75])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass9
    · exact pass50
    · exact pass73
    · exact pass75
  · decide +kernel

private def node77 : Node := ⟨[283, 8191, 37591, 102967],[],2305889136793063637,62,102968⟩
private def point77 : ℕ × Node := (46,node77)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass77 : run true 46 node77 = true := by decide +kernel

private def node78 : Node := ⟨[37, 61, 127, 211, 283, 8191],[],36030826146225809,56,8192⟩
private def point78 : ℕ × Node := (48,node78)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass78 : run true 48 node78 = true := by
  apply cut_sound (refs := [point5, point8, point76, point77])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass5
    · exact pass8
    · exact pass76
    · exact pass77
  · decide +kernel

private def node79 : Node := ⟨[61, 131071, 150343, 524287, 1728511, 4636663],[],1298074301366050354385952235016771,111,4636664⟩
private def point79 : ℕ × Node := (41,node79)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass79 : run true 41 node79 = true := by decide +kernel

private def node80 : Node := ⟨[61, 131071, 150343, 524287, 579583, 1728511],[],162259322665597987722220345586411,108,1728512⟩
private def point80 : ℕ × Node := (42,node80)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass80 : run true 42 node80 = true := by
  apply cut_sound (refs := [point79])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass79
  · decide +kernel

private def node81 : Node := ⟨[61, 211, 131071, 150343, 524287, 579583],[],19807057682850254010178988111,95,579584⟩
private def point81 : ℕ × Node := (43,node81)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass81 : run true 43 node81 = true := by
  apply cut_sound (refs := [point80])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass80
  · decide +kernel

private def node82 : Node := ⟨[61, 211, 283, 131071, 1048573, 1202743],[],154742628904160377576954769,88,1202744⟩
private def point82 : ℕ × Node := (42,node82)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass82 : run true 42 node82 = true := by decide +kernel

private def node83 : Node := ⟨[61, 211, 283, 131071, 150343],[],18446826968921114453,65,150344⟩
private def point83 : ℕ × Node := (45,node83)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass83 : run true 45 node83 = true := by
  apply cut_sound (refs := [point81, point82])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass81
    · exact pass82
  · decide +kernel

private def node84 : Node := ⟨[61, 211, 283, 18793],[],17592516333893,45,18794⟩
private def point84 : ℕ × Node := (47,node84)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass84 : run true 47 node84 = true := by
  apply cut_sound (refs := [point83])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass83
  · decide +kernel

private def node85 : Node := ⟨[37, 61, 127, 211, 283],[],4398831173999,43,284⟩
private def point85 : ℕ × Node := (49,node85)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass85 : run true 49 node85 = true := by
  apply cut_sound (refs := [point78, point84])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass78
    · exact pass84
  · decide +kernel

private def node86 : Node := ⟨[37, 53, 61, 71],[],2182724387,32,72⟩
private def point86 : ℕ × Node := (52,node86)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass86 : run true 52 node86 = true := by
  apply cut_sound (refs := [point3, point85])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass3
    · exact pass85
  · decide +kernel

private def node87 : Node := ⟨[73, 127, 4603, 15607, 53887],[],9223677630754547669,64,53888⟩
private def point87 : ℕ × Node := (44,node87)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass87 : run true 44 node87 = true := by decide +kernel

private def node88 : Node := ⟨[73, 127, 421, 1951, 4603],[],9008241997017311,54,4604⟩
private def point88 : ℕ × Node := (46,node88)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass88 : run true 46 node88 = true := by
  apply cut_sound (refs := [point87])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass87
  · decide +kernel

private def node89 : Node := ⟨[127, 1151, 8191, 9343, 107773, 131071, 499423],[],20282457136403021271985186237213,105,499424⟩
private def point89 : ℕ × Node := (40,node89)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass89 : run true 40 node89 = true := by decide +kernel

private def node90 : Node := ⟨[127, 1151, 9343, 15607, 107773, 131071, 524287, 1048447],[],42535359017736585576568375174701270043,126,1048448⟩
private def point90 : ℕ × Node := (39,node90)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass90 : run true 39 node90 = true := by decide +kernel

private def node91 : Node := ⟨[127, 1151, 9343, 15607, 107773, 262111],[],154743767630892122497731067,88,262112⟩
private def point91 : ℕ × Node := (41,node91)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass91 : run true 41 node91 = true := by decide +kernel

private def node92 : Node := ⟨[127, 1151, 8191, 9343, 15607, 107773],[],4835761187682460390364827,83,107774⟩
private def point92 : ℕ × Node := (42,node92)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass92 : run true 42 node92 = true := by
  apply cut_sound (refs := [point89, point90, point91])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass89
    · exact pass90
    · exact pass91
  · decide +kernel

private def node93 : Node := ⟨[127, 1151, 9343, 15607, 53887, 131071, 262111],[],10141304281448413946069731348183,104,262112⟩
private def point93 : ℕ × Node := (41,node93)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass93 : run true 41 node93 = true := by decide +kernel

private def node94 : Node := ⟨[127, 1151, 8191, 9343, 15607, 53887],[],2417903028779422889365513,82,53888⟩
private def point94 : ℕ × Node := (43,node94)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass94 : run true 43 node94 = true := by
  apply cut_sound (refs := [point92, point93])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass92
    · exact pass93
  · decide +kernel

private def node95 : Node := ⟨[127, 1151, 1951, 9343, 16381, 107773, 131071],[],158457493353658117128603496471,98,131072⟩
private def point95 : ℕ × Node := (41,node95)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass95 : run true 41 node95 = true := by decide +kernel

private def node96 : Node := ⟨[127, 1151, 1951, 9343, 16381, 53887],[],604477587120724756650019,80,53888⟩
private def point96 : ℕ × Node := (43,node96)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass96 : run true 43 node96 = true := by
  apply cut_sound (refs := [point95])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass95
  · decide +kernel

private def node97 : Node := ⟨[1151, 16381, 18541, 107773, 499423, 524287],[],2535301490370901357801043083531,102,524288⟩
private def point97 : ℕ × Node := (39,node97)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass97 : run true 39 node97 = true := by decide +kernel

private def node98 : Node := ⟨[1151, 16381, 18541, 53887, 131071, 499423, 524287],[],166153792509367100687085499091111719,118,524288⟩
private def point98 : ℕ × Node := (39,node98)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass98 : run true 39 node98 = true := by decide +kernel

private def node99 : Node := ⟨[1151, 15607, 16381, 18541, 53887],[],75558868858383757610623,77,53888⟩
private def point99 : ℕ × Node := (42,node99)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass99 : run true 42 node99 = true := by
  apply cut_sound (refs := [point97, point98])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass97
    · exact pass98
  · decide +kernel

private def node100 : Node := ⟨[73, 127, 421, 1151, 1951, 8191],[],18450635072214139117,65,8192⟩
private def point100 : ℕ × Node := (46,node100)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass100 : run true 46 node100 = true := by
  apply cut_sound (refs := [point94, point96, point99])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass94
    · exact pass96
    · exact pass99
  · decide +kernel

private def node101 : Node := ⟨[61, 73, 127, 421, 1151],[],70428260005657,47,1152⟩
private def point101 : ℕ × Node := (48,node101)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass101 : run true 48 node101 = true := by
  apply cut_sound (refs := [point88, point100])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass88
    · exact pass100
  · decide +kernel

private def node102 : Node := ⟨[53, 61, 73],[2],545888817,30,74⟩
private def point102 : ℕ × Node := (52,node102)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass102 : run true 52 node102 = true := by
  apply cut_sound (refs := [point101])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass101
  · decide +kernel

private def node103 : Node := ⟨[283, 7933, 53887, 131071, 524287, 2373247],[],5070603618803759674539255564719,103,2373248⟩
private def point103 : ℕ × Node := (41,node103)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass103 : run true 41 node103 = true := by decide +kernel

private def node104 : Node := ⟨[283, 7933, 18541, 53887, 131071],[],75558057826804682455811,77,131072⟩
private def point104 : ℕ × Node := (43,node104)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass104 : run true 43 node104 = true := by
  apply cut_sound (refs := [point103])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass103
  · decide +kernel

private def node105 : Node := ⟨[18541, 63463, 1048573, 3448831, 4636663, 33554167],[],170141184947268943211254671210551324513,128,33554168⟩
private def point105 : ℕ × Node := (36,node105)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass105 : run true 36 node105 = true := by decide +kernel

private def node106 : Node := ⟨[421, 18541, 63463, 131071, 524287, 579583],[],5070611204823959653054883492441,103,579584⟩
private def point106 : ℕ × Node := (41,node106)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass106 : run true 41 node106 = true := by
  apply cut_sound (refs := [point105])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass105
  · decide +kernel

private def node107 : Node := ⟨[283, 421, 18541, 63463, 131071, 524287],[],2475888649192920740971581341,92,524288⟩
private def point107 : ℕ × Node := (42,node107)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass107 : run true 42 node107 = true := by
  apply cut_sound (refs := [point106])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass106
  · decide +kernel

private def node108 : Node := ⟨[283, 421, 7933, 18541],[],4503729132507503,53,18542⟩
private def point108 : ℕ × Node := (45,node108)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass108 : run true 45 node108 = true := by
  apply cut_sound (refs := [point104, point107])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass104
    · exact pass107
  · decide +kernel

private def node109 : Node := ⟨[73, 127, 283, 7933, 53887],[],288248861360061671,59,53888⟩
private def point109 : ℕ × Node := (45,node109)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass109 : run true 45 node109 = true := by decide +kernel

private def node110 : Node := ⟨[73, 16381, 71881, 126943, 524287, 1724413],[],2535301651063735638452206694393,102,1724414⟩
private def point110 : ℕ × Node := (40,node110)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass110 : run true 40 node110 = true := by decide +kernel

private def node111 : Node := ⟨[73, 3967, 16381, 862207, 1048573, 36803071, 67108351],[],2722258962556609130339586739162534794257,132,67108352⟩
private def point111 : ℕ × Node := (38,node111)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass111 : run true 38 node111 = true := by decide +kernel

private def node112 : Node := ⟨[73, 3967, 16381, 71881, 131071, 862207, 1048573],[],10384594257698042052735604080268967,114,1048574⟩
private def point112 : ℕ × Node := (40,node112)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass112 : run true 40 node112 = true := by
  apply cut_sound (refs := [point111])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass111
  · decide +kernel

private def node113 : Node := ⟨[73, 3967, 16381, 71881, 1724413, 4194271, 16777183],[],10633825325332186710153594761038505063,124,16777184⟩
private def point113 : ℕ × Node := (38,node113)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass113 : run true 38 node113 = true := by decide +kernel

private def node114 : Node := ⟨[73, 16381, 71881, 524287, 862207, 4194271, 16248823],[],680564879095275025645280644895286204437,130,16248824⟩
private def point114 : ℕ × Node := (38,node114)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass114 : run true 38 node114 = true := by decide +kernel

private def node115 : Node := ⟨[73, 3967, 16381, 71881, 131071, 524287, 862207],[],5192302080623603100311176862680973,113,862208⟩
private def point115 : ℕ × Node := (41,node115)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass115 : run true 41 node115 = true := by
  apply cut_sound (refs := [point112, point113, point114])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass112
    · exact pass113
    · exact pass114
  · decide +kernel

private def node116 : Node := ⟨[73, 16381, 71881, 1048573, 2031103, 3448831, 4194271],[],680564863936826789956704417229861576199,130,4194272⟩
private def point116 : ℕ × Node := (38,node116)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass116 : run true 38 node116 = true := by decide +kernel

private def node117 : Node := ⟨[73, 421, 3967, 16381, 71881, 131071, 524287],[],2535306690786014153481710841119,102,524288⟩
private def point117 : ℕ × Node := (42,node117)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass117 : run true 42 node117 = true := by
  apply cut_sound (refs := [point115, point116])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass115
    · exact pass116
  · decide +kernel

private def node118 : Node := ⟨[73, 421, 3967, 16381, 71881],[],36893919889530793247,66,71882⟩
private def point118 : ℕ × Node := (44,node118)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass118 : run true 44 node118 = true := by
  apply cut_sound (refs := [point110, point117])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass110
    · exact pass117
  · decide +kernel

private def node119 : Node := ⟨[283, 421, 16381, 74167, 126943],[],4722386569948693395011,73,126944⟩
private def point119 : ℕ × Node := (43,node119)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass119 : run true 43 node119 = true := by decide +kernel

private def node120 : Node := ⟨[421, 16381, 74167, 579583, 2031103, 4194271, 16777183],[],10889036597308028449314243713600933092583,134,16777184⟩
private def point120 : ℕ × Node := (38,node120)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass120 : run true 38 node120 = true := by decide +kernel

private def node121 : Node := ⟨[421, 16381, 74167, 524287, 579583, 2031103, 4194271],[],340282413948326981448889059258201594887,129,4194272⟩
private def point121 : ℕ × Node := (39,node121)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass121 : run true 39 node121 = true := by
  apply cut_sound (refs := [point120])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass120
  · decide +kernel

private def node122 : Node := ⟨[421, 16381, 74167, 131071, 4636663, 16248823, 16777183],[],21778072349739724254227464228845948848183,135,16777184⟩
private def point122 : ℕ × Node := (37,node122)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass122 : run true 37 node122 = true := by decide +kernel

private def node123 : Node := ⟨[421, 16381, 74167, 131071, 524287, 2031103, 4636663],[],85070605422276442695000508525320640607,127,4636664⟩
private def point123 : ℕ × Node := (39,node123)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass123 : run true 39 node123 = true := by
  apply cut_sound (refs := [point122])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass122
  · decide +kernel

private def node124 : Node := ⟨[74167, 3448831, 4636663, 16777183, 33548287, 33554167, 519962623],[],2993155364568859345179994228654585255776315984848327,172,519962624⟩
private def point124 : ℕ × Node := (34,node124)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass124 : run true 34 node124 = true := by decide +kernel

private def node125 : Node := ⟨[3967, 16381, 74167, 131071, 524287, 579583, 3448831],[],170141281974184976463039658418271761573,128,3448832⟩
private def point125 : ℕ × Node := (40,node125)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass125 : run true 40 node125 = true := by
  apply cut_sound (refs := [point124])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass124
  · decide +kernel

private def node126 : Node := ⟨[421, 3967, 16381, 74167, 131071, 524287, 579583],[],20769205481837722721391595063397543,115,579584⟩
private def point126 : ℕ × Node := (41,node126)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass126 : run true 41 node126 = true := by
  apply cut_sound (refs := [point121, point123, point125])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact pass121
    · exact pass123
    · exact pass125
  · decide +kernel

private def node127 : Node := ⟨[283, 16381, 74167, 524287, 1724413, 2031103, 4194271],[],680564818134631319571202011284522109611,130,4194272⟩
private def point127 : ℕ × Node := (38,node127)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass127 : run true 38 node127 = true := by decide +kernel

private def node128 : Node := ⟨[283, 421, 3967, 16381, 74167, 131071, 524287],[],10141231111609684083476950502243,104,524288⟩
private def point128 : ℕ × Node := (42,node128)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass128 : run true 42 node128 = true := by
  apply cut_sound (refs := [point126, point127])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass126
    · exact pass127
  · decide +kernel

private def node129 : Node := ⟨[421, 3967, 16381, 74167, 131071, 579583],[],39614191238458559379484128089,96,579584⟩
private def point129 : ℕ × Node := (42,node129)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass129 : run true 42 node129 = true := by decide +kernel

private def node130 : Node := ⟨[127, 283, 16381, 149503, 524287, 862207, 4194271, 16248703],[],696898323157470628658744082264907109532047,140,16248704⟩
private def point130 : ℕ × Node := (38,node130)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass130 : run true 38 node130 = true := by decide +kernel

private def node131 : Node := ⟨[127, 283, 16381, 126943, 149503, 862207, 16777183, 33554167],[],1393796607478267590862080975544678578293351,141,33554168⟩
private def point131 : ℕ × Node := (37,node131)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass131 : run true 37 node131 = true := by decide +kernel

private def node132 : Node := ⟨[127, 283, 16381, 126943, 149503, 524287, 862207, 4194271],[],5444518484741754096547087483533553613807,133,4194272⟩
private def point132 : ℕ × Node := (39,node132)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass132 : run true 39 node132 = true := by
  apply cut_sound (refs := [point130, point131])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass130
    · exact pass131
  · decide +kernel

private def node133 : Node := ⟨[127, 283, 16381, 126943, 131071, 149503, 524287, 862207],[],170141243213322756490585206238277499407,128,862208⟩
private def point133 : ℕ × Node := (40,node133)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass133 : run true 40 node133 = true := by
  apply cut_sound (refs := [point132])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass132
  · decide +kernel

private def node134 : Node := ⟨[127, 283, 16381, 126943, 131071, 149503, 1048573, 3448831],[],1361129831621778238167914777515796616749,131,3448832⟩
private def point134 : ℕ × Node := (39,node134)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass134 : run true 39 node134 = true := by decide +kernel

private def node135 : Node := ⟨[421, 16381, 149503, 1048573, 4194271, 4600447, 16248703],[],87112289416140133307671826349100796687213,137,16248704⟩
private def point135 : ℕ × Node := (37,node135)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass135 : run true 37 node135 = true := by decide +kernel

private def node136 : Node := ⟨[127, 283, 421, 16381, 126943, 149503, 1048573, 4194271],[],5316913678768289098127457125688584159,123,4194272⟩
private def point136 : ℕ × Node := (39,node136)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass136 : run true 39 node136 = true := by
  apply cut_sound (refs := [point135])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass135
  · decide +kernel

private def node137 : Node := ⟨[127, 16381, 126943, 149503, 862207, 4194271, 4636663],[],170141196914624882171684527173964480421,128,4636664⟩
private def point137 : ℕ × Node := (38,node137)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass137 : run true 38 node137 = true := by decide +kernel

private def node138 : Node := ⟨[127, 283, 421, 16381, 126943, 131071, 149503],[],158456866690172838329697792683,98,149504⟩
private def point138 : ℕ × Node := (42,node138)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass138 : run true 42 node138 = true := by
  apply cut_sound (refs := [point133, point134, point136, point137])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass133
    · exact pass134
    · exact pass136
    · exact pass137
  · decide +kernel

private def node139 : Node := ⟨[73, 127, 283, 421, 16381, 126943],[],590306280286304373443,70,126944⟩
private def point139 : ℕ × Node := (44,node139)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass139 : run true 44 node139 = true := by
  apply cut_sound (refs := [point138])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass138
  · decide +kernel

private def node140 : Node := ⟨[73, 127, 283, 421, 3967, 16381],[],18447216576697962467,65,16382⟩
private def point140 : ℕ × Node := (45,node140)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass140 : run true 45 node140 = true := by
  apply cut_sound (refs := [point118, point119, point128, point129, point139])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass118
    · exact pass119
    · exact pass128
    · exact pass129
    · exact pass139
  · decide +kernel

private def node141 : Node := ⟨[3967, 8191, 18541, 107773, 524287, 579583],[],5070608774089330879749572506937,103,579584⟩
private def point141 : ℕ × Node := (41,node141)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass141 : run true 41 node141 = true := by decide +kernel

private def node142 : Node := ⟨[283, 3967, 18541, 107773, 524287, 1048447],[],316913292906263094250702946429,99,1048448⟩
private def point142 : ℕ × Node := (41,node142)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass142 : run true 41 node142 = true := by decide +kernel

private def node143 : Node := ⟨[283, 3967, 8191, 18541, 107773],[],4722389573475462798851,73,107774⟩
private def point143 : ℕ × Node := (43,node143)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass143 : run true 43 node143 = true := by
  apply cut_sound (refs := [point141, point142])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass141
    · exact pass142
  · decide +kernel

private def node144 : Node := ⟨[283, 18541, 53887, 126943, 262111],[],2417857624972314716729921,82,262112⟩
private def point144 : ℕ × Node := (42,node144)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass144 : run true 42 node144 = true := by decide +kernel

private def node145 : Node := ⟨[18541, 53887, 126943, 524287, 579583, 1048447],[],10384611415484653176671401439899379,114,1048448⟩
private def point145 : ℕ × Node := (40,node145)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass145 : run true 40 node145 = true := by decide +kernel

private def node146 : Node := ⟨[283, 3967, 18541, 53887, 131071, 524221],[],19807056794055801375405995069,95,524222⟩
private def point146 : ℕ × Node := (41,node146)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass146 : run true 41 node146 = true := by decide +kernel

private def node147 : Node := ⟨[283, 18541, 53887, 262111, 524287, 2031103, 4194271],[],85070599014390613625727695116122350657,127,4194272⟩
private def point147 : ℕ × Node := (39,node147)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass147 : run true 39 node147 = true := by decide +kernel

private def node148 : Node := ⟨[283, 3967, 18541, 53887, 131071, 262111, 524287],[],5192301097467829104561290104807073,113,524288⟩
private def point148 : ℕ × Node := (41,node148)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass148 : run true 41 node148 = true := by
  apply cut_sound (refs := [point147])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass147
  · decide +kernel

private def node149 : Node := ⟨[18541, 53887, 131071, 262111, 579583, 2031103],[],10384598971870498541573392986647411,114,2031104⟩
private def point149 : ℕ × Node := (40,node149)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass149 : run true 40 node149 = true := by decide +kernel

private def node150 : Node := ⟨[53887, 579583, 1048573, 2031103, 2096893, 67108351, 151887871],[],365375412251996645594835590200823450035481833079,159,151887872⟩
private def point150 : ℕ × Node := (35,node150)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass150 : run true 35 node150 = true := by decide +kernel

private def node151 : Node := ⟨[18541, 53887, 131071, 579583, 1048447, 1048573, 2031103],[],43556165021444906861932105316863938447431,136,2031104⟩
private def point151 : ℕ × Node := (38,node151)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass151 : run true 38 node151 = true := by
  apply cut_sound (refs := [point150])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass150
  · decide +kernel

private def node152 : Node := ⟨[53887, 131071, 524287, 579583, 2031103, 2096893, 2373247],[],5575189431705742327080566288621099461433597,143,2373248⟩
private def point152 : ℕ × Node := (37,node152)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass152 : run true 37 node152 = true := by decide +kernel

private def node153 : Node := ⟨[18541, 53887, 131071, 524287, 579583, 1048447, 2031103],[],21778103279979825805091107343277619866989,135,2031104⟩
private def point153 : ℕ × Node := (39,node153)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass153 : run true 39 node153 = true := by
  apply cut_sound (refs := [point152])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass152
  · decide +kernel

private def node154 : Node := ⟨[3967, 18541, 53887, 131071, 524287, 579583, 1048447],[],42535378910710076726190854344059517421,126,1048448⟩
private def point154 : ℕ × Node := (40,node154)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass154 : run true 40 node154 = true := by
  apply cut_sound (refs := [point151, point153])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass151
    · exact pass153
  · decide +kernel

private def node155 : Node := ⟨[3967, 8191, 18541, 53887, 131071, 524287, 579583],[],332307964692184000206237690538664813,119,579584⟩
private def point155 : ℕ × Node := (41,node155)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass155 : run true 41 node155 = true := by
  apply cut_sound (refs := [point154])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass154
  · decide +kernel

private def node156 : Node := ⟨[283, 3967, 8191, 18541, 53887, 131071, 524287],[],162260028344323543061762105552513,108,524288⟩
private def point156 : ℕ × Node := (42,node156)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass156 : run true 42 node156 = true := by
  apply cut_sound (refs := [point155])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass155
  · decide +kernel

private def node157 : Node := ⟨[283, 3967, 8191, 18541, 53887, 131071],[],309487033522333269872726399,89,131072⟩
private def point157 : ℕ × Node := (43,node157)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass157 : run true 43 node157 = true := by
  apply cut_sound (refs := [point146, point148, point149, point156])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass146
    · exact pass148
    · exact pass149
    · exact pass156
  · decide +kernel

private def node158 : Node := ⟨[283, 3967, 8191, 18541, 53887],[],2361216695701820157569,72,53888⟩
private def point158 : ℕ × Node := (44,node158)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass158 : run true 44 node158 = true := by
  apply cut_sound (refs := [point143, point144, point145, point157])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass143
    · exact pass144
    · exact pass145
    · exact pass157
  · decide +kernel

private def node159 : Node := ⟨[283, 421, 3967, 8191, 18541],[],18447347762734356827,65,18542⟩
private def point159 : ℕ × Node := (45,node159)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass159 : run true 45 node159 = true := by
  apply cut_sound (refs := [point158])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass158
  · decide +kernel

private def node160 : Node := ⟨[73, 127, 283, 3967, 8191, 53887],[],1180672023399577945139,71,53888⟩
private def point160 : ℕ × Node := (45,node160)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass160 : run true 45 node160 = true := by decide +kernel

private def node161 : Node := ⟨[73, 127, 283, 421, 3967],[],1126134947603807,51,3968⟩
private def point161 : ℕ × Node := (47,node161)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass161 : run true 47 node161 = true := by
  apply cut_sound (refs := [point108, point109, point140, point159, point160])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact pass108
    · exact pass109
    · exact pass140
    · exact pass159
    · exact pass160
  · decide +kernel

private def node162 : Node := ⟨[283, 421, 7873, 8191, 9343],[],18448675030099650599,65,9344⟩
private def point162 : ℕ × Node := (45,node162)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass162 : run true 45 node162 = true := by decide +kernel

private def node163 : Node := ⟨[31, 73, 127, 211, 283],[],4410525009641,43,284⟩
private def point163 : ℕ × Node := (49,node163)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass163 : run true 49 node163 = true := by
  apply cut_sound (refs := [point161, point162])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass161
    · exact pass162
  · decide +kernel

private def node164 : Node := ⟨[107, 283, 1951, 8191, 18541],[],2305848054588799477,62,18542⟩
private def point164 : ℕ × Node := (46,node164)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass164 : run true 46 node164 = true := by decide +kernel

private def node165 : Node := ⟨[1951, 8191, 71881, 109567, 131071, 149503],[],633837193538963929835123830487,100,149504⟩
private def point165 : ℕ × Node := (43,node165)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass165 : run true 43 node165 = true := by decide +kernel

private def node166 : Node := ⟨[73, 1951, 8191, 71881, 109567],[],2361261356736777442127,72,109568⟩
private def point166 : ℕ × Node := (45,node166)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass166 : run true 45 node166 = true := by
  apply cut_sound (refs := [point165])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass165
  · decide +kernel

private def node167 : Node := ⟨[283, 1951, 8191, 74167, 109567, 131071],[],1237972079986304296996776749,91,131072⟩
private def point167 : ℕ × Node := (44,node167)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass167 : run true 44 node167 = true := by decide +kernel

private def node168 : Node := ⟨[73, 127, 283, 1951, 8191, 109567, 131071],[],154748596458708416646987437,88,131072⟩
private def point168 : ℕ × Node := (45,node168)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass168 : run true 45 node168 = true := by decide +kernel

private def node169 : Node := ⟨[73, 107, 127, 283, 1951, 8191],[],1152986209702430287,61,8192⟩
private def point169 : ℕ × Node := (47,node169)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass169 : run true 47 node169 = true := by
  apply cut_sound (refs := [point164, point166, point167, point168])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass164
    · exact pass166
    · exact pass167
    · exact pass168
  · decide +kernel

private def node170 : Node := ⟨[107, 127, 283, 9343, 15607],[],144116211423797359,58,15608⟩
private def point170 : ℕ × Node := (46,node170)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass170 : run true 46 node170 = true := by decide +kernel

private def node171 : Node := ⟨[61, 73, 107, 127, 283],[],4401084962227,43,284⟩
private def point171 : ℕ × Node := (49,node171)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass171 : run true 49 node171 = true := by
  apply cut_sound (refs := [point169, point170])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pass169
    · exact pass170
  · decide +kernel

private def node172 : Node := ⟨[37, 61],[3, 2],140951907,28,62⟩
private def point172 : ℕ × Node := (54,node172)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass172 : run true 54 node172 = true := by
  apply cut_sound (refs := [point171])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass171
  · decide +kernel

private def node173 : Node := ⟨[37, 31],[3, 2],71631297,27,32⟩
private def point173 : ℕ × Node := (55,node173)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass173 : run true 55 node173 = true := by
  apply cut_sound (refs := [point86, point102, point163, point172])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact pass86
    · exact pass102
    · exact pass163
    · exact pass172
  · decide +kernel

private def node174 : Node := ⟨[37],[3, 2],2310687,22,4⟩
private def point174 : ℕ × Node := (56,node174)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem pass174 : run true 56 node174 = true := by
  apply cut_sound (refs := [point173])
  · intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst z; exact pass173
  · decide +kernel

theorem certified : run true 56 (start true [3, 2]) = true := pass174
#print axioms certified
end OMA.ElevenPiecesPresent32
