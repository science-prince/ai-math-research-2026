import WiderRankWheelProductV1

namespace WiderRankWheel30428AdaptiveV2
open scoped BigOperators
open WiderRankWheelProductV1
open WiderOrdinaryWheelRankCounts WiderWheeledDyadicEuler


private abbrev f := Nat.fib 30428
private abbrev g := Nat.fib 30429
private def boundary : ℕ := 44303167
private def prefixEnd : ℕ := 3560077
private def wheelFactors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
private def wheel : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
private def L : List ℕ := [3]
private def U : List ℕ := [2, 13, 17, 53, 97, 109, 137, 293, 421, 829]
private def T := f.primeFactors.filter (fun p => 1001 < p)

set_option maxRecDepth 12000 in
private theorem wheel_eq : wheelFactors.prod = wheel := by decide +kernel

set_option maxRecDepth 12000 in
private theorem wheel_gates : wheelFactors.all (fun p => decide (0 < p ∧ p ≤ 1001)) = true := by decide +kernel

private theorem coprime_factors {p : ℕ} (hp : p.Prime) (hbig : 1001 < p) (l : List ℕ)
    (hs : ∀ x ∈ l, 0 < x ∧ x ≤ 1001) : p.Coprime l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons]
    apply Nat.coprime_mul_iff_right.mpr
    have h := hs x (List.mem_cons_self ..)
    refine ⟨hp.coprime_iff_not_dvd.mpr ?_, ih ?_⟩
    · intro hdiv
      exact (not_le_of_gt hbig) ((Nat.le_of_dvd h.1 hdiv).trans h.2)
    · intro t ht
      exact hs t (List.mem_cons_of_mem x ht)

theorem coprimeWheel {p : ℕ} (hp : p.Prime) (hbig : 1001 < p) : p.Coprime wheel := by
  rw [← wheel_eq]
  apply coprime_factors hp hbig
  intro x hx
  exact of_decide_eq_true ((List.all_eq_true.mp wheel_gates) x hx)
#print axioms coprimeWheel

private def pass (q : ℕ) : Bool :=
  decide (1001 < q ∧ q < boundary) &&
  (decide (q.Coprime wheel) &&
    (if q ≤ prefixEnd then WiderRankFastCutoff.fastFib 30428 % q == 0 else true))

private def run (a : ℕ) : List ℕ :=
  ((List.range 2920).map (fun j => a + 15214*j)).filter pass
private def xs : List ℕ := run 1 ++ run 15213
private def Q := xs.toFinset

private theorem safePass {p : ℕ} (hp : 1001 < p) (hc : p < boundary)
    (hw : p.Coprime wheel) (hd : p ∣ f) : pass p = true := by
  unfold pass
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true_eq.mpr ⟨hp,hc⟩, Bool.and_eq_true_iff.mpr ⟨decide_eq_true_eq.mpr hw,?_⟩⟩
  split
  · apply beq_iff_eq.mpr
    rw [WiderRankFastCutoff.fastFib_eq (by decide : 30428 < 2^15)]
    exact Nat.mod_eq_zero_of_dvd hd
  · rfl

private theorem passRange {q : ℕ} (h : pass q = true) : 1001 < q ∧ q < boundary := by
  unfold pass at h
  exact of_decide_eq_true ((Bool.and_eq_true_iff.mp h).1)

private theorem coversRun {a p : ℕ}
    (hp : pass p = true) (hc : p < boundary)
    (h : ∃ j, p = a+15214*j) : p ∈ run a := by
  obtain ⟨j,ej⟩ := h
  have hj : j < 2920 := by unfold boundary at hc; omega
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr hj,ej.symm⟩,hp⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankGate : (ranks 30428 smooth1001).all (fun r => decide (7607 ∣ r)) = true := by
  decide +kernel

theorem coverage (p : ℕ) (hp : p ∈ T) (hc : p < boundary) : p ∈ Q := by
  have h := Finset.mem_filter.mp hp
  have hpP := Nat.prime_of_mem_primeFactors h.1
  have hpD := Nat.dvd_of_mem_primeFactors h.1
  have h5 : 5 < p := by omega
  obtain ⟨r,hr0,hrM,hrP,hres⟩ :=
    WiderFibRankResidue.fib_prime_divisor_index (m:=30428) (by decide) hpP h5 hpD
  have hnS : r ∉ smooth1001 := fun hr => (Nat.not_le_of_gt h.2) (smooth_safe r hr p hpP hrP)
  have hd := (WiderSmallDivisor.divs178_spec (q:=r) (by decide : 0 < 30428) (by decide)).mpr ⟨hr0,hrM⟩
  have hR : r ∈ ranks 30428 smooth1001 := List.mem_filter.mpr ⟨hd,decide_eq_true_eq.mpr hnS⟩
  have hsmall := decide_eq_true_eq.mp ((List.all_eq_true.mp rankGate) r hR)
  have hres' : 7607 ∣ p-1 ∨ 7607 ∣ p+1 := hres.elim (fun h => Or.inl (hsmall.trans h)) (fun h => Or.inr (hsmall.trans h))
  have hpodd := Nat.odd_iff.mp (hpP.odd_of_ne_two (by omega))
  have hx := WiderRankPositiveAP.in_two_APs (m:=30428) (r:=7607)
    (by decide) (by decide) hpP.one_lt hpodd
    (fun he => False.elim ((by decide : 30428 % 2 ≠ 1) he)) hres'
  have hcheck := safePass h.2 hc (coprimeWheel hpP h.2) hpD
  apply List.mem_toFinset.mpr
  apply List.mem_append.mpr
  rcases hx with hpos | hneg
  · exact Or.inl (coversRun hcheck hc hpos)
  · exact Or.inr (coversRun hcheck hc hneg)

#print axioms coverage

private theorem xsRange (p : ℕ) (hp : p ∈ xs) : 1001 < p ∧ p < boundary := by
  have h : p ∈ run 1 ∨ p ∈ run 15213 := List.mem_append.mp hp
  have sub (a : ℕ) (ha : p ∈ run a) := passRange (List.mem_filter.mp ha).2
  exact h.elim (sub 1) (sub 15213)

private theorem runForm {a p : ℕ} (h : p ∈ run a) :
    ∃ j, j < 2920 ∧ p = a + 15214*j := by
  obtain ⟨j,hj,hp⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨j,List.mem_range.mp hj,hp.symm⟩

private theorem runNodup (a : ℕ) : (run a).Nodup := by
  unfold run
  apply List.Nodup.filter
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  omega

theorem nodupXs : xs.Nodup := by
  apply (runNodup 1).append (runNodup 15213)
  rw [List.disjoint_iff_ne]
  intro p hp q hq neq
  obtain ⟨i,hi,ei⟩ := runForm hp
  obtain ⟨j,hj,ej⟩ := runForm hq
  omega
#print axioms nodupXs


private def runSlice (a base len : ℕ) : List ℕ :=
  ((List.range' base len).map (fun j => a + 15214*j)).filter pass

private theorem runSlice_join (a base k l : ℕ) :
    runSlice a base (k+l) = runSlice a base k ++ runSlice a (base+k) l := by
  unfold runSlice
  rw [← List.range'_append_1 (s:=base) (m:=k) (n:=l),List.map_append,List.filter_append]

private def runChunks (a base : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => runSlice a base 40 ++ runChunks a (base+40) k

private theorem runChunks_eq_slice (a base k : ℕ) :
    runChunks a base k = runSlice a base (40*k) := by
  induction k generalizing base with
  | zero => simp [runChunks,runSlice]
  | succ k ih =>
    rw [runChunks,ih,Nat.mul_succ,Nat.add_comm (40*k) 40,runSlice_join]

private theorem run_eq_chunks (a : ℕ) : run a = runChunks a 0 73 := by
  rw [runChunks_eq_slice]
  simp only [run,runSlice,List.range_eq_range']

private abbrev Stats := ℕ × ℕ × ℕ
private def stats (l : List ℕ) : Stats :=
  (l.length,l.prod,(l.map (fun p => p-1)).prod)
private def merge (a b : Stats) : Stats :=
  (a.1+b.1,a.2.1*b.2.1,a.2.2*b.2.2)
private theorem stats_append (a b : List ℕ) :
    stats (a++b) = merge (stats a) (stats b) := by
  simp only [stats,merge,List.length_append,List.prod_append,List.map_append]
private theorem stats_nil : stats [] = (0,1,1) := rfl

private def boxL0 : Stats := (0,1,1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL0 : stats (runSlice 1 0 40) = boxL0 := by decide +kernel

private def boxL1 : Stats := (0,1,1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL1 : stats (runSlice 1 40 40) = boxL1 := by decide +kernel

private def boxL2 : Stats := (0,1,1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL2 : stats (runSlice 1 80 40) = boxL2 := by decide +kernel

private def boxL3 : Stats := (0,1,1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL3 : stats (runSlice 1 120 40) = boxL3 := by decide +kernel

private def boxL4 : Stats := (0,1,1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL4 : stats (runSlice 1 160 40) = boxL4 := by decide +kernel

private def boxL5 : Stats := (2,12945889166503,12945881970280)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL5 : stats (runSlice 1 200 40) = boxL5 := by decide +kernel

private def boxL6 : Stats := (8,64746916615380056331119734756750040367560871361167497,64746786810412537366985862078198013095877309221672960)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL6 : stats (runSlice 1 240 40) = boxL6 := by decide +kernel

private def boxL7 : Stats := (4,426201776223106531450034723,426201400890384315328484352)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL7 : stats (runSlice 1 280 40) = boxL7 := by decide +kernel

private def boxL8 : Stats := (7,99339237948357390602122801303042807696581298901,99339103499627610471778758464610676067225856000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL8 : stats (runSlice 1 320 40) = boxL8 := by decide +kernel

private def boxL9 : Stats := (9,6952221433987354922534491854052606398027345306256622662856153,6952210559891425004104684238588862559776905639742505923379200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL9 : stats (runSlice 1 360 40) = boxL9 := by decide +kernel

private def boxL10 : Stats := (7,414646655169015632136791421815840108364237647351,414646197655712340096268374286581642359930880000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL10 : stats (runSlice 1 400 40) = boxL10 := by decide +kernel

private def boxL11 : Stats := (4,2305055197025528501883494177,2305053866166878217420911232)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL11 : stats (runSlice 1 440 40) = boxL11 := by decide +kernel

private def boxL12 : Stats := (6,185563934108491086654709290696427687950527,185563786659407530644133315737514249574400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL12 : stats (runSlice 1 480 40) = boxL12 := by decide +kernel

private def boxL13 : Stats := (8,20257481845379248508401799584657133796999157517807589689,20257462054827379703236486867414590047583607667020800000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL13 : stats (runSlice 1 520 40) = boxL13 := by decide +kernel

private def boxL14 : Stats := (6,461991882326883797340722067712702934930573,461991567011436993662362823659006405017600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL14 : stats (runSlice 1 560 40) = boxL14 := by decide +kernel

private def boxL15 : Stats := (6,704825968114605029673053467057863852722539,704825519757114816276320233779796235220480)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL15 : stats (runSlice 1 600 40) = boxL15 := by decide +kernel

private def boxL16 : Stats := (4,10287481858367702951332285561,10287477772203575787678890640)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL16 : stats (runSlice 1 640 40) = boxL16 := by decide +kernel

private def boxL17 : Stats := (9,1667484539165911177502568015900733768725276560234088155645643217,1667483121182916442768383312003670550120010923901109814427648000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL17 : stats (runSlice 1 680 40) = boxL17 := by decide +kernel

private def boxL18 : Stats := (5,190251305001246835146267300295407713,190251221348586034569960945897408000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL18 : stats (runSlice 1 720 40) = boxL18 := by decide +kernel

private def boxL19 : Stats := (8,380923885664933931417621723665875074736391240335621451689,380923627805643015362518202105582256834443103999098880000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL19 : stats (runSlice 1 760 40) = boxL19 := by decide +kernel

private def boxL20 : Stats := (5,303499801774638147547692488358221609,303499680227191019038683349447776000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL20 : stats (runSlice 1 800 40) = boxL20 := by decide +kernel

private def boxL21 : Stats := (8,850588472457682483868549011283373573613261865154962296729,850587951723433767888800953861149052309271365352531558400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL21 : stats (runSlice 1 840 40) = boxL21 := by decide +kernel

private def boxL22 : Stats := (7,90259685347071796255544576750094368399163232081951,90259639199532317850366125531717833200631087104000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL22 : stats (runSlice 1 880 40) = boxL22 := by decide +kernel

private def boxL23 : Stats := (8,1772760714511064488353047834561793111635369870151763222427,1772759724365721786551162313237797921507175512973318291456)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL23 : stats (runSlice 1 920 40) = boxL23 := by decide +kernel

private def boxL24 : Stats := (7,164211351289459685892009648174556172861413725990559,164211274216424697928181585515158057566363116339200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL24 : stats (runSlice 1 960 40) = boxL24 := by decide +kernel

private def boxL25 : Stats := (5,891861405039740921158578324375768791,891861117150840936357454174137519360)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL25 : stats (runSlice 1 1000 40) = boxL25 := by decide +kernel

private def boxL26 : Stats := (6,17620239190476231823727578913692039767851137,17620232636399932788349146844471668618624000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL26 : stats (runSlice 1 1040 40) = boxL26 := by decide +kernel

private def boxL27 : Stats := (7,378354942959814130903786166267406543180672181290793,378354785341626589117804843754940589827052631470080)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL27 : stats (runSlice 1 1080 40) = boxL27 := by decide +kernel

private def boxL28 : Stats := (2,304236362490143,304236327604440)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL28 : stats (runSlice 1 1120 40) = boxL28 := by decide +kernel

private def boxL29 : Stats := (6,33982565716382784339631892222537052364902173,33982554386723250558877007250753890430278400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL29 : stats (runSlice 1 1160 40) = boxL29 := by decide +kernel

private def boxL30 : Stats := (12,1654739368961055379614520967629913976126891769557101429600885022582939753924073511020357,1654738298174415615428683258088129088237729964597188863761080674346936265405523558400000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL30 : stats (runSlice 1 1200 40) = boxL30 := by decide +kernel

private def boxL31 : Stats := (8,17953432558246939895016167704526251540497009456214095704123,17953425050751149761289155670829969275989554476612567040000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL31 : stats (runSlice 1 1240 40) = boxL31 := by decide +kernel

private def boxL32 : Stats := (7,1169988114744361935005048107865019908096768262531691,1169987699942421620437898726110324926407275458723840)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL32 : stats (runSlice 1 1280 40) = boxL32 := by decide +kernel

private def boxL33 : Stats := (8,30299898703669285271000617165797820107474625187067688287283,30299886835901863168619410796763762645670598681593240780800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL33 : stats (runSlice 1 1320 40) = boxL33 := by decide +kernel

private def boxL34 : Stats := (10,17064122207083904411326071936998807677356119602494456985776475971212379971,17064114099533089050183561040271206748065175961987809551672518447471360000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL34 : stats (runSlice 1 1360 40) = boxL34 := by decide +kernel

private def boxL35 : Stats := (5,4799222730012676107054460450795706189,4799221623608988562721057070182882304)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL35 : stats (runSlice 1 1400 40) = boxL35 := by decide +kernel

private def boxL36 : Stats := (6,116764346387589083390569583930516912676721319,116764314697981066983731120445021214462080000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL36 : stats (runSlice 1 1440 40) = boxL36 := by decide +kernel

private def boxL37 : Stats := (7,3218459061939822601437021422023961469998952085404121,3218458074462583393799568716002658238477170192547840)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL37 : stats (runSlice 1 1480 40) = boxL37 := by decide +kernel

private def boxL38 : Stats := (9,2143374015212138296645572065559973796738773364165694645265961717113,2143373192521765748133277622662989873964557984329593379330273280000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL38 : stats (runSlice 1 1520 40) = boxL38 := by decide +kernel

private def boxL39 : Stats := (6,192169682560158040230878688534420635448094853,192169634561029521995125813052414795375754240)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL39 : stats (runSlice 1 1560 40) = boxL39 := by decide +kernel

private def boxL40 : Stats := (4,371247323015110832937429251369,371247262853458414187315434752)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL40 : stats (runSlice 1 1600 40) = boxL40 := by decide +kernel

private def boxL41 : Stats := (7,6587589777949019677173910923590323710074983253978479,6587587953373361614872229027847576289900649467133440)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL41 : stats (runSlice 1 1640 40) = boxL41 := by decide +kernel

private def boxL42 : Stats := (4,452753525104327140421099391189,452753455287726812528658547776)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL42 : stats (runSlice 1 1680 40) = boxL42 := by decide +kernel

private def boxL43 : Stats := (3,18432932869040826939599,18432930775590945474336)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL43 : stats (runSlice 1 1720 40) = boxL43 := by decide +kernel

private def boxL44 : Stats := (6,383239400303926901668824031517324390930234099,383239314984248325927613687722976983198486528)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL44 : stats (runSlice 1 1760 40) = boxL44 := by decide +kernel

private def boxL45 : Stats := (7,12430010207900779165457613927250254692769657306912611,12430007063695510309070385027510204899910614561587200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL45 : stats (runSlice 1 1800 40) = boxL45 := by decide +kernel

private def boxL46 : Stats := (8,406073257914066603406786278728141155727556843633135412736407,406073142932617398517427851852449519499206230329054740480000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL46 : stats (runSlice 1 1840 40) = boxL46 := by decide +kernel

private def boxL47 : Stats := (5,20330152811133138373427707619937360793,20330149299647141969946699428969527296)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL47 : stats (runSlice 1 1880 40) = boxL47 := by decide +kernel

private def boxL48 : Stats := (5,22454875065870705544940905768747499467,22454871263755177398375489882616758528)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL48 : stats (runSlice 1 1920 40) = boxL48 := by decide +kernel

private def boxL49 : Stats := (7,22212186045781314476146767013722149138098254025694773,22212180874317398591134680735075211721141809837056000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL49 : stats (runSlice 1 1960 40) = boxL49 := by decide +kernel

private def boxL50 : Stats := (10,745882462636851543056563683490131731525463931467886013689807373141975865059,745882219747523847454765400003119559457850149474457862772394765427933184000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL50 : stats (runSlice 1 2000 40) = boxL50 := by decide +kernel

private def boxL51 : Stats := (6,958210857070215903062403071338563193870673047,958210673961079210360766625169047962643824640)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL51 : stats (runSlice 1 2040 40) = boxL51 := by decide +kernel

private def boxL52 : Stats := (7,34498467139460968835611084342299029158127103184540409,34498459597140595528754004099042566452169814024192000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL52 : stats (runSlice 1 2080 40) = boxL52 := by decide +kernel

private def boxL53 : Stats := (3,34818788868023599246571,34818785669130554831040)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL53 : stats (runSlice 1 2120 40) = boxL53 := by decide +kernel

private def boxL54 : Stats := (5,40278703809767376194535700554700419641,40278697741931682436989427033396776000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL54 : stats (runSlice 1 2160 40) = boxL54 := by decide +kernel

private def boxL55 : Stats := (8,1694055705492406218740176856320765369056744461076727700563279,1694055304250250019246209262019188755450975193900809093888000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL55 : stats (runSlice 1 2200 40) = boxL55 := by decide +kernel

private def boxL56 : Stats := (10,2322629291381292766912136281716227552922884306345928122879357897420517254399,2322628616254305948199035626207640504300992219554049768081471380905984000000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL56 : stats (runSlice 1 2240 40) = boxL56 := by decide +kernel

private def boxL57 : Stats := (6,1818222498910738913151841966679226597151981921,1818222186642661631747857634292513729682944000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL57 : stats (runSlice 1 2280 40) = boxL57 := by decide +kernel

private def boxL58 : Stats := (8,2632392236243477916157726098717841293372485942132392305658571,2632391646176665200622480522544779344647314722622232017920000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL58 : stats (runSlice 1 2320 40) = boxL58 := by decide +kernel

private def boxL59 : Stats := (2,1317180257166779,1317180184580784)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL59 : stats (runSlice 1 2360 40) = boxL59 := by decide +kernel

private def boxL60 : Stats := (10,4521865169983297904054963701472673874631788144609158413235907522915032772027,4521863940303424062741464277730573902371387895381166016434084537210660454400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL60 : stats (runSlice 1 2400 40) = boxL60 := by decide +kernel

private def boxL61 : Stats := (7,102394244473326716892706895760975363292036297643873179,102394225309529681670057294374077013679313309216112640)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL61 : stats (runSlice 1 2440 40) = boxL61 := by decide +kernel

private def boxL62 : Stats := (5,78866894472712794721981448225373367727,78866884085706079749882334724914206720)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL62 : stats (runSlice 1 2480 40) = boxL62 := by decide +kernel

private def boxL63 : Stats := (8,5027941667278454242256013348807555462308380412600968638216161,5027940627818440502358520141717688840086825298504351725977600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL63 : stats (runSlice 1 2520 40) = boxL63 := by decide +kernel

private def boxL64 : Stats := (6,3694282575987066603397040770778114128447113733,3694282012224041974932920846412509834498956800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL64 : stats (runSlice 1 2560 40) = boxL64 := by decide +kernel

private def boxL65 : Stats := (9,254885906198138319029800492312785033691274333588243808886513949080687,254885848668909970222997260349067257524418912639900848796291481600000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL65 : stats (runSlice 1 2600 40) = boxL65 := by decide +kernel

private def boxL66 : Stats := (11,476607459677644594337486576542840945295427453375250684894550822261838400179751703927,476607330123108390457386021436959482536014087790321954648926644019777380532368179200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL66 : stats (runSlice 1 2640 40) = boxL66 := by decide +kernel

private def boxL67 : Stats := (9,339455805105867371784368389128984203355195153892866580529216876402197,339455730889733845481508447944100072148662102700456876275568389734400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL67 : stats (runSlice 1 2680 40) = boxL67 := by decide +kernel

private def boxL68 : Stats := (9,383174349968274043104925895829348467276671852719664442406375677519881,383174267313984024932614151037380745796546910004433418517207633100800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL68 : stats (runSlice 1 2720 40) = boxL68 := by decide +kernel

private def boxL69 : Stats := (6,5644407458832752524074682369938147810969642707,5644406656228016906952092059482737304946560000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL69 : stats (runSlice 1 2760 40) = boxL69 := by decide +kernel

private def boxL70 : Stats := (6,6291829564387497011523190004720707530149527627,6291828685763728126463885553348971470899609600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL70 : stats (runSlice 1 2800 40) = boxL70 := by decide +kernel

private def boxL71 : Stats := (5,157332555946113603240940670085609360239,157332537898108604504535513111986304000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL71 : stats (runSlice 1 2840 40) = boxL71 := by decide +kernel

private def boxL72 : Stats := (6,7209921439785166799749364458163450953378313849,7209920455556818612616437958289934176411648000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsL72 : stats (runSlice 1 2880 40) = boxL72 := by decide +kernel

private def summaryL : Stats := (merge boxL0 (merge boxL1 (merge boxL2 (merge boxL3 (merge boxL4 (merge boxL5 (merge boxL6 (merge boxL7 (merge boxL8 (merge boxL9 (merge boxL10 (merge boxL11 (merge boxL12 (merge boxL13 (merge boxL14 (merge boxL15 (merge boxL16 (merge boxL17 (merge boxL18 (merge boxL19 (merge boxL20 (merge boxL21 (merge boxL22 (merge boxL23 (merge boxL24 (merge boxL25 (merge boxL26 (merge boxL27 (merge boxL28 (merge boxL29 (merge boxL30 (merge boxL31 (merge boxL32 (merge boxL33 (merge boxL34 (merge boxL35 (merge boxL36 (merge boxL37 (merge boxL38 (merge boxL39 (merge boxL40 (merge boxL41 (merge boxL42 (merge boxL43 (merge boxL44 (merge boxL45 (merge boxL46 (merge boxL47 (merge boxL48 (merge boxL49 (merge boxL50 (merge boxL51 (merge boxL52 (merge boxL53 (merge boxL54 (merge boxL55 (merge boxL56 (merge boxL57 (merge boxL58 (merge boxL59 (merge boxL60 (merge boxL61 (merge boxL62 (merge boxL63 (merge boxL64 (merge boxL65 (merge boxL66 (merge boxL67 (merge boxL68 (merge boxL69 (merge boxL70 (merge boxL71 (merge boxL72 (0,1,1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 60000 in
private theorem statsRunL : stats (run 1) = summaryL := by
  rw [run_eq_chunks]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,statsL0,statsL1,statsL2,statsL3,statsL4,statsL5,statsL6,statsL7,statsL8,statsL9,statsL10,statsL11,statsL12,statsL13,statsL14,statsL15,statsL16,statsL17,statsL18,statsL19,statsL20,statsL21,statsL22,statsL23,statsL24,statsL25,statsL26,statsL27,statsL28,statsL29,statsL30,statsL31,statsL32,statsL33,statsL34,statsL35,statsL36,statsL37,statsL38,statsL39,statsL40,statsL41,statsL42,statsL43,statsL44,statsL45,statsL46,statsL47,statsL48,statsL49,statsL50,statsL51,statsL52,statsL53,statsL54,statsL55,statsL56,statsL57,statsL58,statsL59,statsL60,statsL61,statsL62,statsL63,statsL64,statsL65,statsL66,statsL67,statsL68,statsL69,statsL70,statsL71,statsL72,stats_nil,summaryL]

private def boxR0 : Stats := (1,30427,30426)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR0 : stats (runSlice 15213 0 40) = boxR0 := by decide +kernel

private def boxR1 : Stats := (0,1,1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR1 : stats (runSlice 15213 40 40) = boxR1 := by decide +kernel

private def boxR2 : Stats := (0,1,1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR2 : stats (runSlice 15213 80 40) = boxR2 := by decide +kernel

private def boxR3 : Stats := (0,1,1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR3 : stats (runSlice 15213 120 40) = boxR3 := by decide +kernel

private def boxR4 : Stats := (0,1,1)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR4 : stats (runSlice 15213 160 40) = boxR4 := by decide +kernel

private def boxR5 : Stats := (1,3651359,3651358)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR5 : stats (runSlice 15213 200 40) = boxR5 := by decide +kernel

private def boxR6 : Stats := (6,3486113143035396523077331386709307096527,3486107766844680336280502837888234803200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR6 : stats (runSlice 15213 240 40) = boxR6 := by decide +kernel

private def boxR7 : Stats := (5,2022141169492327681165911754817213,2022138962284860343086243514675200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR7 : stats (runSlice 15213 280 40) = boxR7 := by decide +kernel

private def boxR8 : Stats := (4,679423946101409058149976251,679423413514054948172299008)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR8 : stats (runSlice 15213 320 40) = boxR8 := by decide +kernel

private def boxR9 : Stats := (5,5975954520859636763071513122751661,5975949270831680731887902723040000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR9 : stats (runSlice 15213 360 40) = boxR9 := by decide +kernel

private def boxR10 : Stats := (12,4594159332914586316543595957377522436991439094125819247125871218501900502529858887,4594150694674012843217981929183735993760367622988622287902182170026568895328419840)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR10 : stats (runSlice 15213 400 40) = boxR10 := by decide +kernel

private def boxR11 : Stats := (6,116215268396804338445167182909577692363133,116215168543104539690068840403015172096000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR11 : stats (runSlice 15213 440 40) = boxR11 := by decide +kernel

private def boxR12 : Stats := (7,1453482795709223006443327397764452014497055187443,1453481455143837953666940584702584355354861568000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR12 : stats (runSlice 15213 480 40) = boxR12 := by decide +kernel

private def boxR13 : Stats := (4,4325776369694324277300889367,4325774235353053074485147520)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR13 : stats (runSlice 15213 520 40) = boxR13 := by decide +kernel

private def boxR14 : Stats := (5,54677427501300657880338221141629753,54677396650356125386265521590935040)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR14 : stats (runSlice 15213 560 40) = boxR14 := by decide +kernel

private def boxR15 : Stats := (6,701037167129204687316219917800898984424541,701036720740200785566620443313467990016000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR15 : stats (runSlice 15213 600 40) = boxR15 := by decide +kernel

private def boxR16 : Stats := (7,10016814262992380383415989945008824246043000188297,10016807251591242906576644467089685673938520064000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR16 : stats (runSlice 15213 640 40) = boxR16 := by decide +kernel

private def boxR17 : Stats := (8,167701954750005111808508966182379431875963647796949324001,167701828970591657193528017229838750629545265099414589440)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR17 : stats (runSlice 15213 680 40) = boxR17 := by decide +kernel

private def boxR18 : Stats := (8,241018623281346052778392421841543924856644920871053302429,241018450530897066932109248587821010974661922018918400000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR18 : stats (runSlice 15213 720 40) = boxR18 := by decide +kernel

private def boxR19 : Stats := (8,409377800003247651008691155694706649301903778208359243553,409377525376643081503412494674484225810268215992884920320)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR19 : stats (runSlice 15213 760 40) = boxR19 := by decide +kernel

private def boxR20 : Stats := (7,44764324519401279509856389862058453209016797572431,44764299222369497239853569847664231272704787546112)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR20 : stats (runSlice 15213 800 40) = boxR20 := by decide +kernel

private def boxR21 : Stats := (4,28896491292698583474845721989,28896482427126620198900563200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR21 : stats (runSlice 15213 840 40) = boxR21 := by decide +kernel

private def boxR22 : Stats := (8,1186481317135502882589751695887563438159191196859965669133,1186480620357423884081761906619501508234248080795479936000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR22 : stats (runSlice 15213 880 40) = boxR22 := by decide +kernel

private def boxR23 : Stats := (5,592382051372473688089388725543350001,592381843847710943567900992616343360)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR23 : stats (runSlice 15213 920 40) = boxR23 := by decide +kernel

private def boxR24 : Stats := (5,748609512017385392912172256459462759,748609261747504232187790861747200000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR24 : stats (runSlice 15213 960 40) = boxR24 := by decide +kernel

private def boxR25 : Stats := (5,889201029136118775075771909352041559,889200741932133267077570787944693760)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR25 : stats (runSlice 15213 1000 40) = boxR25 := by decide +kernel

private def boxR26 : Stats := (4,67233334745125800734431148293,67233318042433736869246771200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR26 : stats (runSlice 15213 1040 40) = boxR26 := by decide +kernel

private def boxR27 : Stats := (10,1702106229025340126093175250107378858293306945087959428246155785160520851,1702105210641002135554857205160535868300003127108634230169291852880281600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR27 : stats (runSlice 15213 1080 40) = boxR27 := by decide +kernel

private def boxR28 : Stats := (6,27142767488143493258946030509231221272429887,27142758093544289336774069223237438324940800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR28 : stats (runSlice 15213 1120 40) = boxR28 := by decide +kernel

private def boxR29 : Stats := (6,34330001572477449423954538211012622198776633,34329990146443885597521803340051653718288384)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR29 : stats (runSlice 15213 1160 40) = boxR29 := by decide +kernel

private def boxR30 : Stats := (5,2205902521876974464763212283878850583,2205901927766403229401765686628518400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR30 : stats (runSlice 15213 1200 40) = boxR30 := by decide +kernel

private def boxR31 : Stats := (4,135629017458464745372278270969,135628989185788177211734314240)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR31 : stats (runSlice 15213 1240 40) = boxR31 := by decide +kernel

private def boxR32 : Stats := (12,3497086671192965655307321943142606476273004836050079858503538371244923664936297115070703,3497084545049135259293895991185034142932029090961545115746064726441517357339837988864000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR32 : stats (runSlice 15213 1280 40) = boxR32 := by decide +kernel

private def boxR33 : Stats := (9,623318246628415927074774986987853125020292524858416499128202770449,623317972192711088731821507534406628437030134025156512373331189760)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR33 : stats (runSlice 15213 1320 40) = boxR33 := by decide +kernel

private def boxR34 : Stats := (3,9421948221682322011493,9421946883325058922000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR34 : stats (runSlice 15213 1360 40) = boxR34 := by decide +kernel

private def boxR35 : Stats := (6,102943024034740333968626236516741876394307713,102942995502833131647193437295316959318080000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR35 : stats (runSlice 15213 1400 40) = boxR35 := by decide +kernel

private def boxR36 : Stats := (8,59251143843183719556958768333701974172538240370570358333953,59251122502481381122773592046510226566159834390090577346560)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR36 : stats (runSlice 15213 1440 40) = boxR36 := by decide +kernel

private def boxR37 : Stats := (8,73393041685611727160347734986755769740869284883100518688859,73393015948658098640351077363523296922713473570373655592960)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR37 : stats (runSlice 15213 1480 40) = boxR37 := by decide +kernel

private def boxR38 : Stats := (8,91909978648294854112779602846499045755819516610072995910203,91909947312169176438859825796446379984909195819181898137600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR38 : stats (runSlice 15213 1520 40) = boxR38 := by decide +kernel

private def boxR39 : Stats := (7,4725723383063897333471030300060116334861998198310579,4725722010573213788217007260201711293853325794017280)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR39 : stats (runSlice 15213 1560 40) = boxR39 := by decide +kernel

private def boxR40 : Stats := (6,230585898874321582170999322822979252161791553,230585843003906107527894052033154173740115200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR40 : stats (runSlice 15213 1600 40) = boxR40 := by decide +kernel

private def boxR41 : Stats := (5,10137778491331942520205115192609643519,10137776478838713974578023967723067520)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR41 : stats (runSlice 15213 1640 40) = boxR41 := by decide +kernel

private def boxR42 : Stats := (9,5108215683374287214580265904920951550947103486648650837300039068733,5108213903084122794595019406646840679420619299783684733906419712000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR42 : stats (runSlice 15213 1680 40) = boxR42 := by decide +kernel

private def boxR43 : Stats := (5,12842862133154297778878712029410011493,12842859701453419010617356732235646976)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR43 : stats (runSlice 15213 1720 40) = boxR43 := by decide +kernel

private def boxR44 : Stats := (8,294641287593443762832315030864132339528198461471340423310483,294641200751643687224403514014898115884975877992363038720000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR44 : stats (runSlice 15213 1760 40) = boxR44 := by decide +kernel

private def boxR45 : Stats := (7,12362159767108236448760155695905667157056309601530013,12362156637631677363118923487211549413672604031897600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR45 : stats (runSlice 15213 1800 40) = boxR45 := by decide +kernel

private def boxR46 : Stats := (7,14544541283694995374705467050671391252748591918765227,14544537686263730912946909759665732932856355557376000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR46 : stats (runSlice 15213 1840 40) = boxR46 := by decide +kernel

private def boxR47 : Stats := (5,20223361885716086776958346868595970151,20223358388988409941588690750473379840)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR47 : stats (runSlice 15213 1880 40) = boxR47 := by decide +kernel

private def boxR48 : Stats := (9,17048491050975576033187398723382099922931030971531703968398719874487,17048485854030904534875389374457651687330116388283177275155722240000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR48 : stats (runSlice 15213 1920 40) = boxR48 := by decide +kernel

private def boxR49 : Stats := (4,818841036136079251897110454303,818840927251903466069332692480)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR49 : stats (runSlice 15213 1960 40) = boxR49 := by decide +kernel

private def boxR50 : Stats := (7,26016833910405180223971725345917177867307012286643187,26016827988420793759317825865713220016815182289920000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR50 : stats (runSlice 15213 2000 40) = boxR50 := by decide +kernel

private def boxR51 : Stats := (8,935733587865216403846792292686408621147630149613694568238847,935733349164069083015042097847451089518308059479150900019200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR51 : stats (runSlice 15213 2040 40) = boxR51 := by decide +kernel

private def boxR52 : Stats := (9,34928905311888379610899703327678326380705978672154494950056286730929,34928895479975659967183110861372007473121001797001490068742250496000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR52 : stats (runSlice 15213 2080 40) = boxR52 := by decide +kernel

private def boxR53 : Stats := (4,1121511951646501033131123503029,1121511813793536351769900683520)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR53 : stats (runSlice 15213 2120 40) = boxR53 := by decide +kernel

private def boxR54 : Stats := (7,44856673479522140482330720717088826260694726754784197,44856664033678481170557396972270680555414059004160000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR54 : stats (runSlice 15213 2160 40) = boxR54 := by decide +kernel

private def boxR55 : Stats := (6,1506587437263673701681692410712097361620711647,1506587170279749309126969725933103141114992640)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR55 : stats (runSlice 15213 2200 40) = boxR55 := by decide +kernel

private def boxR56 : Stats := (5,48333780915602688290891607378456614809,48333773895044830830747137821246055424)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR56 : stats (runSlice 15213 2240 40) = boxR56 := by decide +kernel

private def boxR57 : Stats := (5,51510546845787051323691385855075851527,51510539458416521481999487724313183744)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR57 : stats (runSlice 15213 2280 40) = boxR57 := by decide +kernel

private def boxR58 : Stats := (4,1585794666428817288512413367777,1585794487677812116344430318080)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR58 : stats (runSlice 15213 2320 40) = boxR58 := by decide +kernel

private def boxR59 : Stats := (3,47873105278310118575443,47873101322941678829760)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR59 : stats (runSlice 15213 2360 40) = boxR59 := by decide +kernel

private def boxR60 : Stats := (8,3381809569324770656425354436946467706981344586859797843907289,3381808834641261305124561086474795537788334029753416499200000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR60 : stats (runSlice 15213 2400 40) = boxR60 := by decide +kernel

private def boxR61 : Stats := (10,5418215229598037681405194056978977335918975002935907494391551892922898971193,5418213782575625056090223493372676522457466479328414669770426476813516800000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR61 : stats (runSlice 15213 2440 40) = boxR61 := by decide +kernel

private def boxR62 : Stats := (3,55642233746844607646627,55642229374397966884800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR62 : stats (runSlice 15213 2480 40) = boxR62 := by decide +kernel

private def boxR63 : Stats := (4,2243199298423399301969893397963,2243199066570926544973290053376)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR63 : stats (runSlice 15213 2520 40) = boxR63 := by decide +kernel

private def boxR64 : Stats := (7,144558676094286038291050532786707066394847893641781671,144558650339741979834921175761144301595808204746496000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR64 : stats (runSlice 15213 2560 40) = boxR64 := by decide +kernel

private def boxR65 : Stats := (10,10013835014546681548881597796579983268220831354900373629563962330774921466747,10013832499511781741254257539667669907592658392484709860609877442401402880000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR65 : stats (runSlice 15213 2600 40) = boxR65 := by decide +kernel

private def boxR66 : Stats := (4,2712582652438817478927080456417,2712582385077054612872793576960)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR66 : stats (runSlice 15213 2640 40) = boxR66 := by decide +kernel

private def boxR67 : Stats := (4,2862980769817317409447896417251,2862980491410963280448479365120)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR67 : stats (runSlice 15213 2680 40) = boxR67 := by decide +kernel

private def boxR68 : Stats := (6,5266565565700904873622239488856608521271899433,5266564808122466218666718689080597623790048000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR68 : stats (runSlice 15213 2720 40) = boxR68 := by decide +kernel

private def boxR69 : Stats := (7,241144772950162274339805674747109739504681422592180273,241144733016502858746508431421635029870357690651787264)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR69 : stats (runSlice 15213 2760 40) = boxR69 := by decide +kernel

private def boxR70 : Stats := (7,269085525602270747775390832947121902189120531993476947,269085481734075058466074120831611197674998622637260800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR70 : stats (runSlice 15213 2800 40) = boxR70 := by decide +kernel

private def boxR71 : Stats := (6,6810227361921554075796425683492431603782097793,6810226423377323693169442423496038758502225920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR71 : stats (runSlice 15213 2840 40) = boxR71 := by decide +kernel

private def boxR72 : Stats := (5,164381206553012102820692355370265436973,164381187861149484281233026339744145920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsR72 : stats (runSlice 15213 2880 40) = boxR72 := by decide +kernel

private def summaryR : Stats := (merge boxR0 (merge boxR1 (merge boxR2 (merge boxR3 (merge boxR4 (merge boxR5 (merge boxR6 (merge boxR7 (merge boxR8 (merge boxR9 (merge boxR10 (merge boxR11 (merge boxR12 (merge boxR13 (merge boxR14 (merge boxR15 (merge boxR16 (merge boxR17 (merge boxR18 (merge boxR19 (merge boxR20 (merge boxR21 (merge boxR22 (merge boxR23 (merge boxR24 (merge boxR25 (merge boxR26 (merge boxR27 (merge boxR28 (merge boxR29 (merge boxR30 (merge boxR31 (merge boxR32 (merge boxR33 (merge boxR34 (merge boxR35 (merge boxR36 (merge boxR37 (merge boxR38 (merge boxR39 (merge boxR40 (merge boxR41 (merge boxR42 (merge boxR43 (merge boxR44 (merge boxR45 (merge boxR46 (merge boxR47 (merge boxR48 (merge boxR49 (merge boxR50 (merge boxR51 (merge boxR52 (merge boxR53 (merge boxR54 (merge boxR55 (merge boxR56 (merge boxR57 (merge boxR58 (merge boxR59 (merge boxR60 (merge boxR61 (merge boxR62 (merge boxR63 (merge boxR64 (merge boxR65 (merge boxR66 (merge boxR67 (merge boxR68 (merge boxR69 (merge boxR70 (merge boxR71 (merge boxR72 (0,1,1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 60000 in
private theorem statsRunR : stats (run 15213) = summaryR := by
  rw [run_eq_chunks]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,statsR0,statsR1,statsR2,statsR3,statsR4,statsR5,statsR6,statsR7,statsR8,statsR9,statsR10,statsR11,statsR12,statsR13,statsR14,statsR15,statsR16,statsR17,statsR18,statsR19,statsR20,statsR21,statsR22,statsR23,statsR24,statsR25,statsR26,statsR27,statsR28,statsR29,statsR30,statsR31,statsR32,statsR33,statsR34,statsR35,statsR36,statsR37,statsR38,statsR39,statsR40,statsR41,statsR42,statsR43,statsR44,statsR45,statsR46,statsR47,statsR48,statsR49,statsR50,statsR51,statsR52,statsR53,statsR54,statsR55,statsR56,statsR57,statsR58,statsR59,statsR60,statsR61,statsR62,statsR63,statsR64,statsR65,statsR66,statsR67,statsR68,statsR69,statsR70,statsR71,statsR72,stats_nil,summaryR]

private def summary : Stats := merge summaryL summaryR
private theorem exactStats : stats xs = summary := by
  simp only [xs,stats_append,statsRunL,statsRunR,summary]
set_option maxRecDepth 60000 in
theorem candidate_count : xs.length = 877 := by
  have h := congrArg (fun z : Stats => z.1) exactStats
  change xs.length = summary.1 at h
  exact h.trans (by decide +kernel)
#print axioms candidate_count

private def D : ℕ := summary.2.1
private def N : ℕ := summary.2.2
set_option maxRecDepth 60000 in
private theorem dProd : (∏ q ∈ Q,q) = D := by
  have e : (∏ q ∈ Q,q) = xs.prod := by
    simpa only [Q,List.map_id'] using (List.prod_toFinset (fun z : ℕ => z) nodupXs)
  have h : xs.prod = D := congrArg (fun z : Stats => z.2.1) exactStats
  exact e.trans h
set_option maxRecDepth 60000 in
private theorem nProd : (∏ q ∈ Q,(q-1)) = N := by
  have h : (xs.map (fun z => z-1)).prod = N := congrArg (fun z : Stats => z.2.2) exactStats
  exact (List.prod_toFinset (fun z : ℕ => z-1) nodupXs).trans h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem budget_exact : (2:ℕ)^21299 < boundary * D := by decide +kernel

#print axioms budget_exact

private theorem fibEq : ∀ n, WiderFibCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by rw [WiderFibCore.fib_add_two,Nat.fib_add_two,fibEq n,fibEq (n+1)]

set_option maxRecDepth 60000 in
private theorem fibBudget : f < boundary * (∏ q ∈ Q,q) := by
  rw [dProd]
  have hh := WiderFibCore.fib_binaryEnvelope 30428 (by decide)
  have expEq : WiderFibCore.binaryExponent 30428 = 21299 := by decide
  rw [fibEq,expEq] at hh
  exact hh.trans_lt budget_exact

private theorem hTsub : T ⊆ f.primeFactors := Finset.filter_subset _ _
private theorem hTpos (x : ℕ) (hx : x ∈ T) : 1 ≤ x :=
  Nat.one_le_of_lt (Nat.prime_of_mem_primeFactors (hTsub hx)).pos

private theorem hQpos (x : ℕ) (hx : x ∈ Q) : 1 ≤ x := by
  have hp := (xsRange x (List.mem_toFinset.mp hx)).1
  omega

set_option maxRecDepth 60000 in
theorem eulerTail : (∏ q ∈ Q,eulerWeight q) ≤ ∏ p ∈ T,eulerWeight p := by
  have hprod : (∏ p ∈ T,p) ∣ f :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hTsub).trans (Nat.prod_primeFactors_dvd _)
  exact tail_euler_from_product (by decide) (Nat.fib_pos.mpr (by decide)) coverage
     (fun q hq => (xsRange q (List.mem_toFinset.mp hq)).2.le) hQpos hprod fibBudget

#print axioms eulerTail

private theorem euler_prod_times (s : Finset ℕ) (hpos : ∀ p ∈ s, 1 ≤ p) :
    (∏ p ∈ s,eulerWeight p) * ((∏ p ∈ s,p) : ℕ) =
      ((∏ p ∈ s,(p-1)) : ℕ) := by
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h1 := hpos p hp
  have h0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [Nat.cast_sub h1,Nat.cast_one,eulerWeight,sub_mul,one_mul,inv_mul_cancel₀ h0]

private theorem crossTail {X Y : Finset ℕ}
    (hX : ∀ q ∈ X, 1 ≤ q) (hY : ∀ p ∈ Y, 1 ≤ p)
    (hcmp : (∏ q ∈ X,eulerWeight q) ≤ ∏ p ∈ Y,eulerWeight p) :
    (∏ q ∈ X,(q-1)) * (∏ p ∈ Y,p) ≤ (∏ p ∈ Y,(p-1)) * (∏ q ∈ X,q) := by
  have hx := euler_prod_times X hX
  have hy := euler_prod_times Y hY
  have hc : ((∏ q ∈ X,(q-1)) : ℕ) * (↑(∏ p ∈ Y,p) : ℚ) ≤
      ((∏ p ∈ Y,(p-1)) : ℕ) * (↑(∏ q ∈ X,q) : ℚ) := by
    rw [← hx, ← hy]
    calc
      _ ≤ ((∏ p ∈ Y,eulerWeight p) * (↑(∏ q ∈ X,q) : ℚ)) * (↑(∏ p ∈ Y,p) : ℚ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcmp (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ac_rfl
  exact_mod_cast hc

set_option maxRecDepth 60000 in
private theorem scaledTail : N * (∏ p ∈ T,p) ≤ (∏ p ∈ T,(p-1))*D := by
  have h := crossTail hQpos hTpos eulerTail
  rw [nProd,dProd] at h
  exact h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem exactFrontF : WiderFrontBridge.front 30428 = L := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem exactFrontG : WiderFrontBridge.front 30429 = U := by decide +kernel

private theorem frontF : f.primeFactors.filter (fun p => p ≤ 1001) = L.toFinset := by
  rw [← exactFrontF]
  exact WiderFrontBridge.front_eq _ (by decide)

private theorem frontG : g.primeFactors.filter (fun p => p ≤ 1001) = U.toFinset := by
  rw [← exactFrontG]
  exact WiderFrontBridge.front_eq _ (by decide)

private theorem restF : WiderPivotEuler.rest f L = T := by
  unfold WiderPivotEuler.rest T
  rw [← frontF]
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hp,hq⟩ => ⟨hp,Nat.lt_of_not_ge (fun he => hq ⟨hp,he⟩)⟩,
    fun ⟨hp,hq⟩ => ⟨hp,fun he => (Nat.not_le_of_gt hq) he.2⟩⟩

private theorem lowerGeneric {x dn nn dt nt dq nq : ℕ}
    (hp : 0 < dt) (he : x.totient * dn * dt = x * nn * nt)
    (ht : nq * dt ≤ nt * dq) :
    x * nn * nq ≤ x.totient * dn * dq := by
  apply Nat.le_of_mul_le_mul_right ?_ hp
  calc
    _ = (x * nn) * (nq * dt) := by ac_rfl
    _ ≤ (x * nn) * (nt * dq) := Nat.mul_le_mul_left _ ht
    _ = ((x * nn) * nt) * dq := by ac_rfl
    _ = _ := by rw [← he]; ac_rfl

private theorem lowerFromRest {x N D : ℕ} {P : Finset ℕ} {L : List ℕ}
    (hnd : L.Nodup) (hsub : L.toFinset ⊆ x.primeFactors)
    (hrest : WiderPivotEuler.rest x L = P)
    (hpos : ∀ p ∈ P, 0 < p)
    (ht : N * (∏ p ∈ P,p) ≤ (∏ p ∈ P,(p-1))*D) :
    x * WiderEulerCore.numer L * N ≤ x.totient * L.prod * D := by
  have he : x.totient * L.prod * (∏ p ∈ WiderPivotEuler.rest x L,p) =
      x * WiderEulerCore.numer L * (∏ p ∈ WiderPivotEuler.rest x L,(p-1)) :=
    WiderPivotEuler.euler_identity hnd hsub
  rw [hrest] at he
  exact lowerGeneric (Finset.prod_pos hpos) he ht

set_option maxRecDepth 60000 in
private theorem lower :
    f * WiderEulerCore.numer L * N ≤ f.totient * L.prod * D := by
  have hs : L.toFinset ⊆ f.primeFactors := by rw [← frontF]; exact Finset.filter_subset _ _
  exact lowerFromRest (by decide) hs restF
    (fun p hp => Nat.lt_of_lt_of_le (by decide : 0 < 1) (hTpos p hp)) scaledTail

private theorem upper : g.totient * U.prod ≤ g * WiderEulerCore.numer U :=
  WiderPivotEuler.upper_from_subset (by decide) (by rw [← frontG]; exact Finset.filter_subset _ _)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem exactGap :
    1618034 * WiderEulerCore.numer U * L.prod * D <
      1000000 * WiderEulerCore.numer L * U.prod * N := by decide +kernel

#print axioms exactGap

private theorem comparisonGeneric {f g dL nL dU nU D N a b : ℕ}
    (hf : 0 < f) (hr : a*g ≤ b*f)
    (hLower : f*nL*N ≤ f.totient*dL*D) (hUpper : g.totient*dU ≤ g*nU)
    (hGap : b*nU*dL*D < a*nL*dU*N) : g.totient ≠ f.totient := by
  intro h
  have bad : a*nL*dU*N*f ≤ b*nU*dL*D*f := by
    calc
      _ = (a*dU) * (f*nL*N) := by ac_rfl
      _ ≤ (a*dU) * (f.totient*dL*D) := Nat.mul_le_mul_left _ hLower
      _ = (a*dL*D) * (g.totient*dU) := by rw [h]; ac_rfl
      _ ≤ (a*dL*D) * (g*nU) := Nat.mul_le_mul_left _ hUpper
      _ = (dL*D*nU) * (a*g) := by ac_rfl
      _ ≤ (dL*D*nU) * (b*f) := Nat.mul_le_mul_left _ hr
      _ = _ := by ac_rfl
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hGap hf)) bad


set_option maxRecDepth 60000 in
theorem comparison : (Nat.fib 30428).totient ≠ (Nat.fib 30429).totient := by
  change f.totient ≠ g.totient
  let r := WiderFrontBaseline.smallRow 30428 false
  have hr : 1000000*g ≤ 1618034*f := WiderResidualData.ratio_from_index r (by decide)
  exact Ne.symm (comparisonGeneric (Nat.fib_pos.mpr (by decide)) hr lower upper exactGap)
#print axioms comparison

end WiderRankWheel30428AdaptiveV2
