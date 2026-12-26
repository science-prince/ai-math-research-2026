import WiderRankWheelProductV1

namespace WiderRankWheel31310MultiV2
open scoped BigOperators
open WiderRankWheelProductV1
open WiderOrdinaryWheelRankCounts WiderWheeledDyadicEuler


private abbrev f := Nat.fib 31310
private abbrev g := Nat.fib 31311
private def boundary : ℕ := 180667
private def prefixEnd : ℕ := 1489
private def wheelFactors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]
private def wheel : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
private def L : List ℕ := [5, 11, 311, 557, 809]
private def U : List ℕ := [2, 13, 17, 97, 293, 421]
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


private abbrev early (p : ℕ) : Prop := p % 62 = 1 ∨ p % 62 = 61

private def basePass (q : ℕ) : Bool :=
  decide (1001 < q ∧ q < boundary) &&
  (decide (q.Coprime wheel) &&
    (if q ≤ prefixEnd then WiderRankFastCutoff.fastFib 31310 % q == 0 else true))

private def pass (s q : ℕ) : Bool :=
  basePass q && (if s = 62 then true else decide (¬ early q))

private def slots (s : ℕ) : ℕ := if s=62 then 2920 else 920
private def run (s a : ℕ) : List ℕ :=
  ((List.range (slots s)).map (fun j => a + s*j)).filter (pass s)
private def leftGroup : List ℕ := run 62 1 ++ run 62 61
private def rightGroup : List ℕ := run 202 1 ++ run 202 201
private def xs : List ℕ := leftGroup ++ rightGroup
private def Q := xs.toFinset

private theorem safeBase {p : ℕ} (hp : 1001 < p) (hc : p < boundary)
    (hw : p.Coprime wheel) (hd : p ∣ f) : basePass p = true := by
  unfold basePass
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true_eq.mpr ⟨hp,hc⟩, Bool.and_eq_true_iff.mpr ⟨decide_eq_true_eq.mpr hw,?_⟩⟩
  split
  · apply beq_iff_eq.mpr
    rw [WiderRankFastCutoff.fastFib_eq (by decide : 31310 < 2^15)]
    exact Nat.mod_eq_zero_of_dvd hd
  · rfl

private theorem coverAP {s a p : ℕ} (hs : s=62 ∨ s=202) (hc : p < boundary)
    (ht : pass s p = true) (h : ∃ j, p = a+s*j) : p ∈ run s a := by
  obtain ⟨j,hej⟩ := h
  have hj : j < slots s := by
    unfold boundary at hc
    rcases hs with rfl | rfl
    · change j<2920
      omega
    · change j<920
      omega
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr hj,hej.symm⟩,ht⟩

private theorem coverResidue {s a p : ℕ} (hs : s=62 ∨ s=202) (hc : p < boundary)
    (ht : pass s p = true) (he : p % s = a) : p ∈ run s a :=
  coverAP hs hc ht ⟨p/s, (Nat.mod_add_div p s).symm.trans (congrArg (fun x => x+s*(p/s)) he)⟩

private theorem apMod {s a p : ℕ} (ha : a<s) (h : ∃ j, p=a+s*j) : p%s=a := by
  obtain ⟨j,hej⟩ := h
  rw [hej,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankGate : (ranks 31310 smooth1001).all (fun r => decide (31 ∣ r ∨ 101 ∣ r)) = true := by
  decide +kernel

theorem coverage (p : ℕ) (hp : p ∈ T) (hc : p < boundary) : p ∈ Q := by
  have h := Finset.mem_filter.mp hp
  have hpP := Nat.prime_of_mem_primeFactors h.1
  have hpD := Nat.dvd_of_mem_primeFactors h.1
  have h5 : 5 < p := by omega
  obtain ⟨r,hr0,hrM,hrP,hres⟩ :=
    WiderFibRankResidue.fib_prime_divisor_index (m:=31310) (by decide) hpP h5 hpD
  have hnS : r ∉ smooth1001 := fun hr => (Nat.not_le_of_gt h.2) (smooth_safe r hr p hpP hrP)
  have hd := (WiderSmallDivisor.divs178_spec (q:=r) (by decide : 0 < 31310) (by decide)).mpr ⟨hr0,hrM⟩
  have hR : r ∈ ranks 31310 smooth1001 := List.mem_filter.mpr ⟨hd,decide_eq_true_eq.mpr hnS⟩
  have hsmall := decide_eq_true_eq.mp ((List.all_eq_true.mp rankGate) r hR)
  have transported {d : ℕ} (hd : d ∣ r) : d ∣ p-1 ∨ d ∣ p+1 :=
    hres.elim (fun q => Or.inl (hd.trans q)) (fun q => Or.inr (hd.trans q))
  have hpodd := Nat.odd_iff.mp (hpP.odd_of_ne_two (by omega))
  have noMod4 : 31310 % 2 = 1 → p % 4 = 1 := fun he => False.elim ((by decide : 31310 % 2 ≠ 1) he)
  have bpass := safeBase h.2 hc (coprimeWheel hpP h.2) hpD
  apply List.mem_toFinset.mpr
  apply List.mem_append.mpr
  by_cases hE : early p
  · left
    have hc0 : pass 62 p = true := by simp [pass,bpass]
    apply List.mem_append.mpr
    exact hE.elim
      (fun ha => Or.inl (coverResidue (Or.inl rfl) hc hc0 ha))
      (fun ha => Or.inr (coverResidue (Or.inl rfl) hc hc0 ha))
  · right
    have h101 : 101 ∣ r := by
      apply hsmall.resolve_left
      intro h31
      have x := WiderRankPositiveAP.in_two_APs (m:=31310) (r:=31)
        (by decide) (by decide) hpP.one_lt hpodd noMod4 (transported h31)
      change (∃ j, p=1+62*j) ∨ (∃ j, p=61+62*j) at x
      exact hE (x.elim (fun q => Or.inl (apMod (by decide) q)) (fun q => Or.inr (apMod (by decide) q)))
    have x := WiderRankPositiveAP.in_two_APs (m:=31310) (r:=101)
      (by decide) (by decide) hpP.one_lt hpodd noMod4 (transported h101)
    change (∃ j, p=1+202*j) ∨ (∃ j, p=201+202*j) at x
    have hpass : pass 202 p = true := by simp [pass,bpass,hE]
    apply List.mem_append.mpr
    exact x.elim
      (fun hp => Or.inl (coverAP (Or.inr rfl) hc hpass hp))
      (fun hp => Or.inr (coverAP (Or.inr rfl) hc hpass hp))
#print axioms coverage

private theorem runForm {s a p : ℕ} (h : p ∈ run s a) : ∃ j,p=a+s*j := by
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨j,hj.symm⟩

private theorem sameStepDisjoint {s a b : ℕ} (ha : a<s) (hb : b<s) (hab : a≠b) :
    List.Disjoint (run s a) (run s b) := by
  rw [List.disjoint_iff_ne]
  intro p hp q hq he
  subst q
  exact hab ((apMod ha (runForm hp)).symm.trans (apMod hb (runForm hq)))

private theorem leftEarly {p : ℕ} (hp : p ∈ leftGroup) : early p :=
  (List.mem_append.mp hp).elim
    (fun h => Or.inl (apMod (by decide) (runForm h)))
    (fun h => Or.inr (apMod (by decide) (runForm h)))

private theorem runNotEarly {a p : ℕ} (h : p ∈ run 202 a) : ¬ early p := by
  have ha := (List.mem_filter.mp h).2
  have he := (Bool.and_eq_true_iff.mp ha).2
  change decide (¬ early p) = true at he
  exact of_decide_eq_true he

theorem twoGroupsDisjoint : List.Disjoint leftGroup rightGroup := by
  rw [List.disjoint_iff_ne]
  intro p hp q hq he
  subst q
  exact (List.mem_append.mp hq).elim (fun h => runNotEarly h (leftEarly hp))
                                      (fun h => runNotEarly h (leftEarly hp))
#print axioms twoGroupsDisjoint

private theorem runNodup {s : ℕ} (hs : s=62 ∨ s=202) (a : ℕ) : (run s a).Nodup := by
  unfold run
  apply List.Nodup.filter
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  rcases hs with rfl | rfl <;> omega

theorem nodupXs : xs.Nodup :=
  ((runNodup (Or.inl rfl) 1).append (runNodup (Or.inl rfl) 61)
    (sameStepDisjoint (by decide) (by decide) (by decide))).append
    ((runNodup (Or.inr rfl) 1).append (runNodup (Or.inr rfl) 201)
      (sameStepDisjoint (by decide) (by decide) (by decide))) twoGroupsDisjoint
#print axioms nodupXs

private theorem rangeRun {s a p : ℕ} (h : p ∈ run s a) : 1001 < p ∧ p < boundary := by
  have hp := (List.mem_filter.mp h).2
  have hb : basePass p = true := (Bool.and_eq_true_iff.mp hp).1
  unfold basePass at hb
  exact of_decide_eq_true ((Bool.and_eq_true_iff.mp hb).1)

private theorem xsRange (p : ℕ) (hp : p ∈ xs) : 1001 < p ∧ p < boundary :=
  (List.mem_append.mp hp).elim
    (fun h => (List.mem_append.mp h).elim rangeRun rangeRun)
    (fun h => (List.mem_append.mp h).elim rangeRun rangeRun)

private def runSlice (s a base len : ℕ) : List ℕ :=
  ((List.range' base len).map (fun j => a + s*j)).filter (pass s)

private theorem runSlice_join (s a base k l : ℕ) :
    runSlice s a base (k+l) = runSlice s a base k ++ runSlice s a (base+k) l := by
  unfold runSlice
  rw [← List.range'_append_1 (s:=base) (m:=k) (n:=l),List.map_append,List.filter_append]

private def runChunks (s a base : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => runSlice s a base 40 ++ runChunks s a (base+40) k

private theorem runChunks_eq_slice (s a base k : ℕ) :
    runChunks s a base k = runSlice s a base (40*k) := by
  induction k generalizing base with
  | zero => simp [runChunks,runSlice]
  | succ k ih =>
    rw [runChunks,ih,Nat.mul_succ,Nat.add_comm (40*k) 40,runSlice_join]

private theorem run62_eq (a : ℕ) : run 62 a = runChunks 62 a 0 73 := by
  rw [runChunks_eq_slice]
  change ((List.range 2920).map (fun j => a+62*j)).filter (pass 62) =
    ((List.range' 0 2920).map (fun j => a+62*j)).filter (pass 62)
  rw [List.range_eq_range']

private theorem run202_eq (a : ℕ) : run 202 a = runChunks 202 a 0 23 := by
  rw [runChunks_eq_slice]
  change ((List.range 920).map (fun j => a+202*j)).filter (pass 202) =
    ((List.range' 0 920).map (fun j => a+202*j)).filter (pass 202)
  rw [List.range_eq_range']

private abbrev Stats := ℕ × ℕ × ℕ
private def stats (l : List ℕ) : Stats :=
  (l.length,l.prod,(l.map (fun p => p-1)).prod)
private def merge (a b : Stats) : Stats :=
  (a.1+b.1,a.2.1*b.2.1,a.2.2*b.2.2)
private theorem stats_append (a b : List ℕ) :
    stats (a++b) = merge (stats a) (stats b) := by
  simp only [stats,merge,List.length_append,List.prod_append,List.map_append]
private theorem stats_nil : stats [] = (0,1,1) := rfl

private def boxA0 : Stats := (3,7075226101,7064041920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA0 : stats (runSlice 62 1 0 40) = boxA0 := by decide +kernel

private def boxA1 : Stats := (9,70308272959931965156237371414253,70121484434005645293252052992000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA1 : stats (runSlice 62 1 40 40) = boxA1 := by decide +kernel

private def boxA2 : Stats := (12,1861539203676701311773150422959008554305057483,1857742018464623259278399466254560335620997120)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA2 : stats (runSlice 62 1 80 40) = boxA2 := by decide +kernel

private def boxA3 : Stats := (7,4036267629357595020767006333,4033044832355032458744299520)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA3 : stats (runSlice 62 1 120 40) = boxA3 := by decide +kernel

private def boxA4 : Stats := (7,23557729726809988529808174761,23543119120935792217912934400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA4 : stats (runSlice 62 1 160 40) = boxA4 := by decide +kernel

private def boxA5 : Stats := (6,6486881479476867079896017,6484026521518188513024000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA5 : stats (runSlice 62 1 200 40) = boxA5 := by decide +kernel

private def boxA6 : Stats := (9,80076852725723548615819807768143170681,80032546446644512485689322543517532160)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA6 : stats (runSlice 62 1 240 40) = boxA6 := by decide +kernel

private def boxA7 : Stats := (12,1790731181387780037439328902319570452471679781985603,1789579708915928927366031621667486475190019817472000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA7 : stats (runSlice 62 1 280 40) = boxA7 := by decide +kernel

private def boxA8 : Stats := (11,369347980334281985059842763765126960763371901393,369155365534161666091629398271264744642969600000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA8 : stats (runSlice 62 1 320 40) = boxA8 := by decide +kernel

private def boxA9 : Stats := (9,2231879885409346092774464461026831123913,2231027014862589613491528775279411200000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA9 : stats (runSlice 62 1 360 40) = boxA9 := by decide +kernel

private def boxA10 : Stats := (5,11821085313148999392103,11818809409709436825600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA10 : stats (runSlice 62 1 400 40) = boxA10 := by decide +kernel

private def boxA11 : Stats := (9,11482634392544754015484675721878468863679,11478976286962095235965772058482114560000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA11 : stats (runSlice 62 1 440 40) = boxA11 := by decide +kernel

private def boxA12 : Stats := (8,763344270354387358452367073470174381,763144490442565744595191977128755200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA12 : stats (runSlice 62 1 480 40) = boxA12 := by decide +kernel

private def boxA13 : Stats := (3,37155293358247,37151952134040)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA13 : stats (runSlice 62 1 520 40) = boxA13 := by decide +kernel

private def boxA14 : Stats := (10,3697923372127216876900818868980324827118526153,3696897268548568953212069841937400386619965440)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA14 : stats (runSlice 62 1 560 40) = boxA14 := by decide +kernel

private def boxA15 : Stats := (7,119297694868251914118207718298531,119275845935109688369046430720000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA15 : stats (runSlice 62 1 600 40) = boxA15 := by decide +kernel

private def boxA16 : Stats := (7,193403429346372910045024537243687,193370373937937840312055873024000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA16 : stats (runSlice 62 1 640 40) = boxA16 := by decide +kernel

private def boxA17 : Stats := (11,1024319090926250155918115458310990925163414244314129,1024059350061087439368546609750075548629432428134400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA17 : stats (runSlice 62 1 680 40) = boxA17 := by decide +kernel

private def boxA18 : Stats := (10,42797759455207361762604910389731932931846307259,42788463174359800728476348786049901316564582400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA18 : stats (runSlice 62 1 720 40) = boxA18 := by decide +kernel

private def boxA19 : Stats := (7,631862035819167384346009629801139,631770848899833511446452369510400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA19 : stats (runSlice 62 1 760 40) = boxA19 := by decide +kernel

private def boxA20 : Stats := (8,42840153297483471519783397810747584379,42833377319089859055995180758824960000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA20 : stats (runSlice 62 1 800 40) = boxA20 := by decide +kernel

private def boxA21 : Stats := (12,518872860554935201770930853592611232915852812440688192121,518755911733311212205552858963992265941596470037708800000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA21 : stats (runSlice 62 1 840 40) = boxA21 := by decide +kernel

private def boxA22 : Stats := (6,29739677992203105074323098179,29736472083726345716350978560)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA22 : stats (runSlice 62 1 880 40) = boxA22 := by decide +kernel

private def boxA23 : Stats := (7,2306666285183079346333517060427601,2306389612796615942738248126464000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA23 : stats (runSlice 62 1 920 40) = boxA23 := by decide +kernel

private def boxA24 : Stats := (5,810393804998230977233923,810326826873248793292800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA24 : stats (runSlice 62 1 960 40) = boxA24 := by decide +kernel

private def boxA25 : Stats := (10,1025758190448761439552934174966046665970333709107,1025596035003798713037924598335461989185355776000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA25 : stats (runSlice 62 1 1000 40) = boxA25 := by decide +kernel

private def boxA26 : Stats := (6,78963307015604412867200224943,78956073447371831547230284800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA26 : stats (runSlice 62 1 1040 40) = boxA26 := by decide +kernel

private def boxA27 : Stats := (8,485594260703433494725970681805758832299,485537560782738662676734873024937984000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA27 : stats (runSlice 62 1 1080 40) = boxA27 := by decide +kernel

private def boxA28 : Stats := (8,626604216955180981722518193672991170707,626533349087514998920129199541715507200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA28 : stats (runSlice 62 1 1120 40) = boxA28 := by decide +kernel

private def boxA29 : Stats := (5,2027380106007051477830483,2027240623887742979953920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA29 : stats (runSlice 62 1 1160 40) = boxA29 := by decide +kernel

private def boxA30 : Stats := (10,6093525019121420626830675166013624783159425032623,6092718941299169224608194918185036205678965555200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA30 : stats (runSlice 62 1 1200 40) = boxA30 := by decide +kernel

private def boxA31 : Stats := (10,8230976273189035918796349440411574444946604958971,8229919709379396887463896889441943718553196953600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA31 : stats (runSlice 62 1 1240 40) = boxA31 := by decide +kernel

private def boxA32 : Stats := (7,21857013581869756344681174749565941,21855112359894558882222609115791360)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA32 : stats (runSlice 62 1 1280 40) = boxA32 := by decide +kernel

private def boxA33 : Stats := (4,48972080022033935843,48969738405435996000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA33 : stats (runSlice 62 1 1320 40) = boxA33 := by decide +kernel

private def boxA34 : Stats := (6,401146775215094515433182945399,401118748449869327536692633600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA34 : stats (runSlice 62 1 1360 40) = boxA34 := by decide +kernel

private def boxA35 : Stats := (7,40166055454396320876764792859742939,40162852567990259386879870225612800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA35 : stats (runSlice 62 1 1400 40) = boxA35 := by decide +kernel

private def boxA36 : Stats := (10,36402777095076894997584295351289302589002558133923,36398749830126299365183885650124039690495284019200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA36 : stats (runSlice 62 1 1440 40) = boxA36 := by decide +kernel

private def boxA37 : Stats := (11,4479233092031398668351517255554598567848047443621231487,4478703070094394981980393178527547893186660471930880000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA37 : stats (runSlice 62 1 1480 40) = boxA37 := by decide +kernel

private def boxA38 : Stats := (5,7776676601441588142392707,7776267715399942888980480)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA38 : stats (runSlice 62 1 1520 40) = boxA38 := by decide +kernel

private def boxA39 : Stats := (6,895939219839678884063390554021,895884469627864788013767552000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA39 : stats (runSlice 62 1 1560 40) = boxA39 := by decide +kernel

private def boxA40 : Stats := (5,10259997896384984803118009,10259487529685839070613504)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA40 : stats (runSlice 62 1 1600 40) = boxA40 := by decide +kernel

private def boxA41 : Stats := (10,130477587498269551821714406422494160676457266493969,130464882610314287757530373482401640441276006400000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA41 : stats (runSlice 62 1 1640 40) = boxA41 := by decide +kernel

private def boxA42 : Stats := (8,15032718414705730172942150828746074541637,15031575548692067088617535439618867200000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA42 : stats (runSlice 62 1 1680 40) = boxA42 := by decide +kernel

private def boxA43 : Stats := (8,18093078398007852353907296093946714097601,18091734377897570391172591482922087219200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA43 : stats (runSlice 62 1 1720 40) = boxA43 := by decide +kernel

private def boxA44 : Stats := (8,22137320931382909713843988690264997662679,22135717423847931366236634467213967360000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA44 : stats (runSlice 62 1 1760 40) = boxA44 := by decide +kernel

private def boxA45 : Stats := (7,235236739190895412474712212629450961,235222166913423441360785177873743872)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA45 : stats (runSlice 62 1 1800 40) = boxA45 := by decide +kernel

private def boxA46 : Stats := (10,416800763395481177276777029416077195674151806382441,416764628428906333089112079654704645687997654630400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA46 : stats (runSlice 62 1 1840 40) = boxA46 := by decide +kernel

private def boxA47 : Stats := (5,22445081712284411677883117,22444127007652319341413888)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA47 : stats (runSlice 62 1 1880 40) = boxA47 := by decide +kernel

private def boxA48 : Stats := (4,205767870280801667087,205760998179196835040)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA48 : stats (runSlice 62 1 1920 40) = boxA48 := by decide +kernel

private def boxA49 : Stats := (4,224598575022580141049,224591236467760229760)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA49 : stats (runSlice 62 1 1960 40) = boxA49 := by decide +kernel

private def boxA50 : Stats := (8,60671477144055111728979446850539189201363,60667602809013615056206556007220838400000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA50 : stats (runSlice 62 1 2000 40) = boxA50 := by decide +kernel

private def boxA51 : Stats := (5,33933803591776477351729447,33932474733924310469990400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA51 : stats (runSlice 62 1 2040 40) = boxA51 := by decide +kernel

private def boxA52 : Stats := (8,80555912430653549626304998075686187022917,80550947429893397713437261284814618624000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA52 : stats (runSlice 62 1 2080 40) = boxA52 := by decide +kernel

private def boxA53 : Stats := (7,713713148635995780759073581187366757,713675418697230986124796871747174400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA53 : stats (runSlice 62 1 2120 40) = boxA53 := by decide +kernel

private def boxA54 : Stats := (10,2046725645352704359554503436340918570576159161673843,2046574308898131998306386281697945837906221072384000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA54 : stats (runSlice 62 1 2160 40) = boxA54 := by decide +kernel

private def boxA55 : Stats := (8,126673107254459199263878415401812802384627,126665729327858959090727149669220568268800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA55 : stats (runSlice 62 1 2200 40) = boxA55 := by decide +kernel

private def boxA56 : Stats := (6,7547955955327392402409154119529,7547632604414191874759166720000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA56 : stats (runSlice 62 1 2240 40) = boxA56 := by decide +kernel

private def boxA57 : Stats := (7,1218971673005226796735758275000784533,1218911977029349137961790357478912000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA57 : stats (runSlice 62 1 2280 40) = boxA57 := by decide +kernel

private def boxA58 : Stats := (8,200248179202846420574913452534355198023623,200237164938028899030527844122498144256000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA58 : stats (runSlice 62 1 2320 40) = boxA58 := by decide +kernel

private def boxA59 : Stats := (5,70220498229602331932095547,70218120609839470580081280)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA59 : stats (runSlice 62 1 2360 40) = boxA59 := by decide +kernel

private def boxA60 : Stats := (8,255872125945763628150263404822275231488447,255858476811975887273577351064538800128000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA60 : stats (runSlice 62 1 2400 40) = boxA60 := by decide +kernel

private def boxA61 : Stats := (3,3504903283782737,3504834062808400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA61 : stats (runSlice 62 1 2440 40) = boxA61 := by decide +kernel

private def boxA62 : Stats := (5,88824032018600293599708577,88821162616897910248857600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA62 : stats (runSlice 62 1 2480 40) = boxA62 := by decide +kernel

private def boxA63 : Stats := (6,15162619836535756757585604190067,15162041570510771280182581585920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA63 : stats (runSlice 62 1 2520 40) = boxA63 := by decide +kernel

private def boxA64 : Stats := (4,654198514102016946457,654182151942317828544)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA64 : stats (runSlice 62 1 2560 40) = boxA64 := by decide +kernel

private def boxA65 : Stats := (10,12674094439069107343194725465241885534516867043432289,12673313496391872270335353589105010180466163712000000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA65 : stats (runSlice 62 1 2600 40) = boxA65 := by decide +kernel

private def boxA66 : Stats := (7,3329433214011697515173690920577893951,3329291965678659124338764268431884800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA66 : stats (runSlice 62 1 2640 40) = boxA66 := by decide +kernel

private def boxA67 : Stats := (11,2865991464939871234999072042634947790320963874958762382919,2865802983033140334952659578031346058083457635925360640000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA67 : stats (runSlice 62 1 2680 40) = boxA67 := by decide +kernel

private def boxA68 : Stats := (5,142312493633165570891986637,142308309914916972225564672)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA68 : stats (runSlice 62 1 2720 40) = boxA68 := by decide +kernel

private def boxA69 : Stats := (7,4540199358494094371379338092748255423,4540015092811389909406597635146035200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA69 : stats (runSlice 62 1 2760 40) = boxA69 := by decide +kernel

private def boxA70 : Stats := (5,163497353068054672148342401,163492678124738683271765760)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA70 : stats (runSlice 62 1 2800 40) = boxA70 := by decide +kernel

private def boxA71 : Stats := (6,30716672107017855137454873889813,30715630685085381824826008524800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA71 : stats (runSlice 62 1 2840 40) = boxA71 := by decide +kernel

private def boxA72 : Stats := (7,5925663100335291473929798051487325013,5925431584623695132148935681507328000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsA72 : stats (runSlice 62 1 2880 40) = boxA72 := by decide +kernel

private def summaryA : Stats := (merge boxA0 (merge boxA1 (merge boxA2 (merge boxA3 (merge boxA4 (merge boxA5 (merge boxA6 (merge boxA7 (merge boxA8 (merge boxA9 (merge boxA10 (merge boxA11 (merge boxA12 (merge boxA13 (merge boxA14 (merge boxA15 (merge boxA16 (merge boxA17 (merge boxA18 (merge boxA19 (merge boxA20 (merge boxA21 (merge boxA22 (merge boxA23 (merge boxA24 (merge boxA25 (merge boxA26 (merge boxA27 (merge boxA28 (merge boxA29 (merge boxA30 (merge boxA31 (merge boxA32 (merge boxA33 (merge boxA34 (merge boxA35 (merge boxA36 (merge boxA37 (merge boxA38 (merge boxA39 (merge boxA40 (merge boxA41 (merge boxA42 (merge boxA43 (merge boxA44 (merge boxA45 (merge boxA46 (merge boxA47 (merge boxA48 (merge boxA49 (merge boxA50 (merge boxA51 (merge boxA52 (merge boxA53 (merge boxA54 (merge boxA55 (merge boxA56 (merge boxA57 (merge boxA58 (merge boxA59 (merge boxA60 (merge boxA61 (merge boxA62 (merge boxA63 (merge boxA64 (merge boxA65 (merge boxA66 (merge boxA67 (merge boxA68 (merge boxA69 (merge boxA70 (merge boxA71 (merge boxA72 (0,1,1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 60000 in
private theorem statsRunA : stats (run 62 1) = summaryA := by
  rw [run62_eq]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,statsA0,statsA1,statsA2,statsA3,statsA4,statsA5,statsA6,statsA7,statsA8,statsA9,statsA10,statsA11,statsA12,statsA13,statsA14,statsA15,statsA16,statsA17,statsA18,statsA19,statsA20,statsA21,statsA22,statsA23,statsA24,statsA25,statsA26,statsA27,statsA28,statsA29,statsA30,statsA31,statsA32,statsA33,statsA34,statsA35,statsA36,statsA37,statsA38,statsA39,statsA40,statsA41,statsA42,statsA43,statsA44,statsA45,statsA46,statsA47,statsA48,statsA49,statsA50,statsA51,statsA52,statsA53,statsA54,statsA55,statsA56,statsA57,statsA58,statsA59,statsA60,statsA61,statsA62,statsA63,statsA64,statsA65,statsA66,statsA67,statsA68,statsA69,statsA70,statsA71,statsA72,stats_nil,summaryA]

private def boxB0 : Stats := (3,8584838369,8572006656)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB0 : stats (runSlice 62 61 0 40) = boxB0 := by decide +kernel

private def boxB1 : Stats := (12,6443854800333852647991179447741753899146371,6422646353308408425665379543850045734912000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB1 : stats (runSlice 62 61 40 40) = boxB1 := by decide +kernel

private def boxB2 : Stats := (9,11853438124533123497533562344723909,11835867763919137128248997937152000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB2 : stats (runSlice 62 61 80 40) = boxB2 := by decide +kernel

private def boxB3 : Stats := (10,2425387695823443278789274644072912299211,2422584848631190887233858753528227430400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB3 : stats (runSlice 62 61 120 40) = boxB3 := by decide +kernel

private def boxB4 : Stats := (9,2761791989220721040948284335050876729,2759570035750963145556378645022310400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB4 : stats (runSlice 62 61 160 40) = boxB4 := by decide +kernel

private def boxB5 : Stats := (8,1328892895133653867106485384298447,1328122858811560995021211544371200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB5 : stats (runSlice 62 61 200 40) = boxB5 := by decide +kernel

private def boxB6 : Stats := (6,18973488759692865955006981,18966512805988643786981376)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB6 : stats (runSlice 62 61 240 40) = boxB6 := by decide +kernel

private def boxB7 : Stats := (9,255009676502799305339027316681266681249,254885616968746020310978119526986547200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB7 : stats (runSlice 62 61 280 40) = boxB7 := by decide +kernel

private def boxB8 : Stats := (6,79507118816861773256221129,79484103623799245346877440)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB8 : stats (runSlice 62 61 320 40) = boxB8 := by decide +kernel

private def boxB9 : Stats := (12,27922584444521715707821403532672969201554701783290283,27908303156053255146048750213581107225082113228800000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB9 : stats (runSlice 62 61 360 40) = boxB9 := by decide +kernel

private def boxB10 : Stats := (7,7861904345240759393053783790587,7859780468758140070102537766400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB10 : stats (runSlice 62 61 400 40) = boxB10 := by decide +kernel

private def boxB11 : Stats := (8,484112588389801398133556511931373353,483978462850500897105217800105984000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB11 : stats (runSlice 62 61 440 40) = boxB11 := by decide +kernel

private def boxB12 : Stats := (5,29537826178798516997603,29533091534506188195840)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB12 : stats (runSlice 62 61 480 40) = boxB12 := by decide +kernel

private def boxB13 : Stats := (8,1476572771734176046671620027275744459,1476216956826594633047520235083840000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB13 : stats (runSlice 62 61 520 40) = boxB13 := by decide +kernel

private def boxB14 : Stats := (10,3447241526163280828978671308192646745687855633,3446278188792335543650582923152340693417984000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB14 : stats (runSlice 62 61 560 40) = boxB14 := by decide +kernel

private def boxB15 : Stats := (8,4675746241300108339384065542821916411,4674770698998966524077839942942720000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB15 : stats (runSlice 62 61 600 40) = boxB15 := by decide +kernel

private def boxB16 : Stats := (8,7766905781687404725868195824988083731,7765384928363515374531828834218803200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB16 : stats (runSlice 62 61 640 40) = boxB16 := by decide +kernel

private def boxB17 : Stats := (8,11952072304274979939767467488553398959,11949854651777319117595447903741440000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB17 : stats (runSlice 62 61 680 40) = boxB17 := by decide +kernel

private def boxB18 : Stats := (12,88451355166163424620025647651270962089887521920196036321,88428251491827425362277178778578027718402339894198272000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB18 : stats (runSlice 62 61 720 40) = boxB18 := by decide +kernel

private def boxB19 : Stats := (5,270482218567721326895119,270454375784264723251200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB19 : stats (runSlice 62 61 760 40) = boxB19 := by decide +kernel

private def boxB20 : Stats := (7,904391942146308071934011906496413,904267944973274250005307378892800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB20 : stats (runSlice 62 61 800 40) = boxB20 := by decide +kernel

private def boxB21 : Stats := (7,1346535766183755411797308953302683,1346361361223789524987712102400000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB21 : stats (runSlice 62 61 840 40) = boxB21 := by decide +kernel

private def boxB22 : Stats := (5,535957107616917716786131,535908991997829580479360)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB22 : stats (runSlice 62 61 880 40) = boxB22 := by decide +kernel

private def boxB23 : Stats := (9,7683291116770287355382554292408121464564159,7682103327112817724117842011250867316817920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB23 : stats (runSlice 62 61 920 40) = boxB23 := by decide +kernel

private def boxB24 : Stats := (11,42831916012941689807833274809424669557035917020540531,42824181204292710164698775887577219543825645568000000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB24 : stats (runSlice 62 61 960 40) = boxB24 := by decide +kernel

private def boxB25 : Stats := (5,1024183612772779254801749,1024102838398252249900800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB25 : stats (runSlice 62 61 1000 40) = boxB25 := by decide +kernel

private def boxB26 : Stats := (8,361883662910681420120226114090493389121,361839826967213320829090066861819541504)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB26 : stats (runSlice 62 61 1040 40) = boxB26 := by decide +kernel

private def boxB27 : Stats := (10,2284621030078807167396128926912050395540473983413,2284287659111939354565699212320257018937589760000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB27 : stats (runSlice 62 61 1080 40) = boxB27 := by decide +kernel

private def boxB28 : Stats := (5,1758767947053679318813417,1758643454170394376076800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB28 : stats (runSlice 62 61 1120 40) = boxB28 := by decide +kernel

private def boxB29 : Stats := (7,10701483640769063340543678252761857,10700452799086824184153431546224640)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB29 : stats (runSlice 62 61 1160 40) = boxB29 := by decide +kernel

private def boxB30 : Stats := (7,14348328643627347634978480469081539,14347003219809296376632012937216000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB30 : stats (runSlice 62 61 1200 40) = boxB30 := by decide +kernel

private def boxB31 : Stats := (6,227219474785472317864275843533,227202022281409243489138106880)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB31 : stats (runSlice 62 61 1240 40) = boxB31 := by decide +kernel

private def boxB32 : Stats := (9,146954467456180171306418499928788714995450153,146938101056240394942345758399230833595514880)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB32 : stats (runSlice 62 61 1280 40) = boxB32 := by decide +kernel

private def boxB33 : Stats := (5,4013324320170308146991653,4013083449825190296192000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB33 : stats (runSlice 62 61 1320 40) = boxB33 := by decide +kernel

private def boxB34 : Stats := (7,33047653483338493803737530221667261,33044943713809535701239817060992000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB34 : stats (runSlice 62 61 1360 40) = boxB34 := by decide +kernel

private def boxB35 : Stats := (8,3562627826624666559181331756834453944937,3562303571427222668238443254690283520000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB35 : stats (runSlice 62 61 1400 40) = boxB35 := by decide +kernel

private def boxB36 : Stats := (7,49884629366992158371601843553619401,49880772693993050761194797063627520)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB36 : stats (runSlice 62 61 1440 40) = boxB36 := by decide +kernel

private def boxB37 : Stats := (5,6909766893857157952281719,6909394898508699979751040)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB37 : stats (runSlice 62 61 1480 40) = boxB37 := by decide +kernel

private def boxB38 : Stats := (6,762017144042689465806225286163,761969305230422260511377918080)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB38 : stats (runSlice 62 61 1520 40) = boxB38 := by decide +kernel

private def boxB39 : Stats := (8,8689513711757214290393224567865985621751,8688806249293831932860420377521841766400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB39 : stats (runSlice 62 61 1560 40) = boxB39 := by decide +kernel

private def boxB40 : Stats := (6,1020848951540682115654884668627,1020787911499545837825408000000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB40 : stats (runSlice 62 61 1600 40) = boxB40 := by decide +kernel

private def boxB41 : Stats := (6,1179001302767320060310475772063,1178932477927166064427449801600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB41 : stats (runSlice 62 61 1640 40) = boxB41 := by decide +kernel

private def boxB42 : Stats := (7,145151492542529359064093076238698431,145141858671544019139940127374295040)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB42 : stats (runSlice 62 61 1680 40) = boxB42 := by decide +kernel

private def boxB43 : Stats := (7,168085365962062171823226347254029479,168074441453160700837308632999761920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB43 : stats (runSlice 62 61 1720 40) = boxB43 := by decide +kernel

private def boxB44 : Stats := (8,22485319423681264541419761359222060914343,22483693889383048600498970695347358794240)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB44 : stats (runSlice 62 61 1760 40) = boxB44 := by decide +kernel

private def boxB45 : Stats := (3,1428804628694903,1428766571383200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB45 : stats (runSlice 62 61 1800 40) = boxB45 := by decide +kernel

private def boxB46 : Stats := (6,2307753189883308530235106399007,2307632740460748290240052864000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB46 : stats (runSlice 62 61 1840 40) = boxB46 := by decide +kernel

private def boxB47 : Stats := (6,2685860497126602377335809231817,2685723812375209101066439065600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB47 : stats (runSlice 62 61 1880 40) = boxB47 := by decide +kernel

private def boxB48 : Stats := (7,366579867140372525128425238271431177,366558552884812367993014131174144000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB48 : stats (runSlice 62 61 1920 40) = boxB48 := by decide +kernel

private def boxB49 : Stats := (7,419670961233707996139974283768565271,419647027357989617567652455875891200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB49 : stats (runSlice 62 61 1960 40) = boxB49 := by decide +kernel

private def boxB50 : Stats := (8,59208837652713880205640813992027629999217,59205045173705614179391969369353122611200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB50 : stats (runSlice 62 61 2000 40) = boxB50 := by decide +kernel

private def boxB51 : Stats := (10,1144691484128626833581669132707821175521790691618753,1144601780233759173866281184592552022736452976640000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB51 : stats (runSlice 62 61 2040 40) = boxB51 := by decide +kernel

private def boxB52 : Stats := (8,82138355006669341273479165153564648571531,82133304778492401327900488496456435302400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB52 : stats (runSlice 62 61 2080 40) = boxB52 := by decide +kernel

private def boxB53 : Stats := (9,12667885493676288976387969751581522008321838279,12667025649642519830055233323393172483251200000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB53 : stats (runSlice 62 61 2120 40) = boxB53 := by decide +kernel

private def boxB54 : Stats := (11,279114863519744147935736466241167173286224352005077848673,279092178863479591910187690524638009178478821580472320000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB54 : stats (runSlice 62 61 2160 40) = boxB54 := by decide +kernel

private def boxB55 : Stats := (7,927335754696001566340319745075124831,927288531612670445812240654058827776)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB55 : stats (runSlice 62 61 2200 40) = boxB55 := by decide +kernel

private def boxB56 : Stats := (7,1068341584544977484560893489462790153,1068288270065871728136307638420234240)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB56 : stats (runSlice 62 61 2240 40) = boxB56 := by decide +kernel

private def boxB57 : Stats := (7,1200430439730552802196153557665008617,1200371522639006914946580336810393600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB57 : stats (runSlice 62 61 2280 40) = boxB57 := by decide +kernel

private def boxB58 : Stats := (6,9488839860291747300955751882911,9488448578032385985535680460800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB58 : stats (runSlice 62 61 2320 40) = boxB58 := by decide +kernel

private def boxB59 : Stats := (3,3197936410709773,3197871292215600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB59 : stats (runSlice 62 61 2360 40) = boxB59 := by decide +kernel

private def boxB60 : Stats := (11,874543393647349510364241003839627905088987613230113882031,874479326001720653955842330017276639583925361575985152000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB60 : stats (runSlice 62 61 2400 40) = boxB60 := by decide +kernel

private def boxB61 : Stats := (8,296506129999393987806318355832330541446179,296490602096182222754142239269759890432000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB61 : stats (runSlice 62 61 2440 40) = boxB61 := by decide +kernel

private def boxB62 : Stats := (3,3744679580346239,3744607237513920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB62 : stats (runSlice 62 61 2480 40) = boxB62 := by decide +kernel

private def boxB63 : Stats := (5,96808352821062996524464693,96805278843937960391884800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB63 : stats (runSlice 62 61 2520 40) = boxB63 := by decide +kernel

private def boxB64 : Stats := (6,16776328123838241502975058043877,16775699008954275413427692749824)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB64 : stats (runSlice 62 61 2560 40) = boxB64 := by decide +kernel

private def boxB65 : Stats := (8,488989894973444209551593495792967215238619,488965839042428626211424538260461991383040)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB65 : stats (runSlice 62 61 2600 40) = boxB65 := by decide +kernel

private def boxB66 : Stats := (7,3248732443007007549990281332809078911,3248594134672495568629139901849600000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB66 : stats (runSlice 62 61 2640 40) = boxB66 := by decide +kernel

private def boxB67 : Stats := (5,132521817637041561161977759,132517865815882927499808000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB67 : stats (runSlice 62 61 2680 40) = boxB67 := by decide +kernel

private def boxB68 : Stats := (8,689291194458193826600922861319742839618199,689258709237195739940390531101917736796160)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB68 : stats (runSlice 62 61 2720 40) = boxB68 := by decide +kernel

private def boxB69 : Stats := (8,774368520555594824004208166915935530009041,774332552800536616033774212559702346956800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB69 : stats (runSlice 62 61 2760 40) = boxB69 := by decide +kernel

private def boxB70 : Stats := (8,867582243441170998789711712553164202719561,867542514596705075880957969949307781120000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB70 : stats (runSlice 62 61 2800 40) = boxB70 := by decide +kernel

private def boxB71 : Stats := (10,30985307701383477388081771484235574643817956199759697,30983561745740012850036298079919246120021960130560000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB71 : stats (runSlice 62 61 2840 40) = boxB71 := by decide +kernel

private def boxB72 : Stats := (7,6009569714702110859731096987043700089,6009335390714810879001474484832563200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsB72 : stats (runSlice 62 61 2880 40) = boxB72 := by decide +kernel

private def summaryB : Stats := (merge boxB0 (merge boxB1 (merge boxB2 (merge boxB3 (merge boxB4 (merge boxB5 (merge boxB6 (merge boxB7 (merge boxB8 (merge boxB9 (merge boxB10 (merge boxB11 (merge boxB12 (merge boxB13 (merge boxB14 (merge boxB15 (merge boxB16 (merge boxB17 (merge boxB18 (merge boxB19 (merge boxB20 (merge boxB21 (merge boxB22 (merge boxB23 (merge boxB24 (merge boxB25 (merge boxB26 (merge boxB27 (merge boxB28 (merge boxB29 (merge boxB30 (merge boxB31 (merge boxB32 (merge boxB33 (merge boxB34 (merge boxB35 (merge boxB36 (merge boxB37 (merge boxB38 (merge boxB39 (merge boxB40 (merge boxB41 (merge boxB42 (merge boxB43 (merge boxB44 (merge boxB45 (merge boxB46 (merge boxB47 (merge boxB48 (merge boxB49 (merge boxB50 (merge boxB51 (merge boxB52 (merge boxB53 (merge boxB54 (merge boxB55 (merge boxB56 (merge boxB57 (merge boxB58 (merge boxB59 (merge boxB60 (merge boxB61 (merge boxB62 (merge boxB63 (merge boxB64 (merge boxB65 (merge boxB66 (merge boxB67 (merge boxB68 (merge boxB69 (merge boxB70 (merge boxB71 (merge boxB72 (0,1,1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 60000 in
private theorem statsRunB : stats (run 62 61) = summaryB := by
  rw [run62_eq]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,statsB0,statsB1,statsB2,statsB3,statsB4,statsB5,statsB6,statsB7,statsB8,statsB9,statsB10,statsB11,statsB12,statsB13,statsB14,statsB15,statsB16,statsB17,statsB18,statsB19,statsB20,statsB21,statsB22,statsB23,statsB24,statsB25,statsB26,statsB27,statsB28,statsB29,statsB30,statsB31,statsB32,statsB33,statsB34,statsB35,statsB36,statsB37,statsB38,statsB39,statsB40,statsB41,statsB42,statsB43,statsB44,statsB45,statsB46,statsB47,statsB48,statsB49,statsB50,statsB51,statsB52,statsB53,statsB54,statsB55,statsB56,statsB57,statsB58,statsB59,statsB60,statsB61,statsB62,statsB63,statsB64,statsB65,statsB66,statsB67,statsB68,statsB69,statsB70,statsB71,statsB72,stats_nil,summaryB]

private def boxC0 : Stats := (6,23864069047545647482487,23836450267635623654400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC0 : stats (runSlice 202 1 0 40) = boxC0 := by decide +kernel

private def boxC1 : Stats := (9,2157965724168380212624498289700963203,2156143301441551705911218373781094400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC1 : stats (runSlice 202 1 40 40) = boxC1 := by decide +kernel

private def boxC2 : Stats := (7,1332583060747834509702844756183,1332116614732122703840527360000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC2 : stats (runSlice 202 1 80 40) = boxC2 := by decide +kernel

private def boxC3 : Stats := (7,11205507566212644499729334333341,11202616177174065745419923404800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC3 : stats (runSlice 202 1 120 40) = boxC3 := by decide +kernel

private def boxC4 : Stats := (7,54424423697284002389014477730111,54413268798874877171537028710400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC4 : stats (runSlice 202 1 160 40) = boxC4 := by decide +kernel

private def boxC5 : Stats := (5,167457615941772195760537,167438618357244889374720)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC5 : stats (runSlice 202 1 200 40) = boxC5 := by decide +kernel

private def boxC6 : Stats := (5,388433136378664712106041,388395908179861929984000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC6 : stats (runSlice 202 1 240 40) = boxC6 := by decide +kernel

private def boxC7 : Stats := (7,2991101860571030732768983315101559,2990755867152720013453164883968000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC7 : stats (runSlice 202 1 280 40) = boxC7 := by decide +kernel

private def boxC8 : Stats := (6,100932141061518615043632912689,100923260735037450881957760000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC8 : stats (runSlice 202 1 320 40) = boxC8 := by decide +kernel

private def boxC9 : Stats := (8,1108913796781551013603642466954062364629,1108796960786354922431469169905712496640)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC9 : stats (runSlice 202 1 360 40) = boxC9 := by decide +kernel

private def boxC10 : Stats := (5,4058734742749919618837459,4058491678629115991421312)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC10 : stats (runSlice 202 1 400 40) = boxC10 := by decide +kernel

private def boxC11 : Stats := (7,55730555086330656763885892070163607,55726312480395600008721885373440000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC11 : stats (runSlice 202 1 440 40) = boxC11 := by decide +kernel

private def boxC12 : Stats := (6,1039518498321566534930673304309,1039456520429028399533254003200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC12 : stats (runSlice 202 1 480 40) = boxC12 := by decide +kernel

private def boxC13 : Stats := (6,1738925558492509995780130083341,1738830392039231042009880913920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC13 : stats (runSlice 202 1 520 40) = boxC13 := by decide +kernel

private def boxC14 : Stats := (3,1596899348488501,1596858360152592)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC14 : stats (runSlice 202 1 560 40) = boxC14 := by decide +kernel

private def boxC15 : Stats := (6,3999811360471216103487577542451,3999620846553875592778284595200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC15 : stats (runSlice 202 1 600 40) = boxC15 := by decide +kernel

private def boxC16 : Stats := (6,5408942573477347268882205353957,5408697586474722401167933440000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC16 : stats (runSlice 202 1 640 40) = boxC16 := by decide +kernel

private def boxC17 : Stats := (7,1100676257606373782855889115225707277,1100621557874487885687781268531281920)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC17 : stats (runSlice 202 1 680 40) = boxC17 := by decide +kernel

private def boxC18 : Stats := (7,1594820460058902251590086573811163753,1594745286781869337654012179776716800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC18 : stats (runSlice 202 1 720 40) = boxC18 := by decide +kernel

private def boxC19 : Stats := (6,14371919683454122482096030907157,14371366598607887365236719616000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC19 : stats (runSlice 202 1 760 40) = boxC19 := by decide +kernel

private def boxC20 : Stats := (6,20370899014452984907268992938367,20370159385448753787230645798400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC20 : stats (runSlice 202 1 800 40) = boxC20 := by decide +kernel

private def boxC21 : Stats := (5,158316613675054017408761023,158312057143396648957678080)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC21 : stats (runSlice 202 1 840 40) = boxC21 := by decide +kernel

private def boxC22 : Stats := (3,5713201630950287,5713105755132160)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsC22 : stats (runSlice 202 1 880 40) = boxC22 := by decide +kernel

private def summaryC : Stats := (merge boxC0 (merge boxC1 (merge boxC2 (merge boxC3 (merge boxC4 (merge boxC5 (merge boxC6 (merge boxC7 (merge boxC8 (merge boxC9 (merge boxC10 (merge boxC11 (merge boxC12 (merge boxC13 (merge boxC14 (merge boxC15 (merge boxC16 (merge boxC17 (merge boxC18 (merge boxC19 (merge boxC20 (merge boxC21 (merge boxC22 (0,1,1))))))))))))))))))))))))
set_option maxRecDepth 60000 in
private theorem statsRunC : stats (run 202 1) = summaryC := by
  rw [run202_eq]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,statsC0,statsC1,statsC2,statsC3,statsC4,statsC5,statsC6,statsC7,statsC8,statsC9,statsC10,statsC11,statsC12,statsC13,statsC14,statsC15,statsC16,statsC17,statsC18,statsC19,statsC20,statsC21,statsC22,stats_nil,summaryC]

private def boxD0 : Stats := (6,3614765412008500398911,3608668798060393267200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD0 : stats (runSlice 202 201 0 40) = boxD0 := by decide +kernel

private def boxD1 : Stats := (9,5984834805531222192260426325124287013,5980341975329667971320681018913280000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD1 : stats (runSlice 202 201 40 40) = boxD1 := by decide +kernel

private def boxD2 : Stats := (11,248788696156341481447972477593679751228480070887,248653143004397420195646572997587311745826816000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD2 : stats (runSlice 202 201 80 40) = boxD2 := by decide +kernel

private def boxD3 : Stats := (6,616774799130219489443555789,616647770112180521318123520)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD3 : stats (runSlice 202 201 120 40) = boxD3 := by decide +kernel

private def boxD4 : Stats := (5,65930967168271759926223,65921954106070982393856)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD4 : stats (runSlice 202 201 160 40) = boxD4 := by decide +kernel

private def boxD5 : Stats := (6,7847391835471843291824819161,7846334181279550516744477440)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD5 : stats (runSlice 202 201 200 40) = boxD5 := by decide +kernel

private def boxD6 : Stats := (7,1072688156090879639550078545839559,1072544555778820106541597809971200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD6 : stats (runSlice 202 201 240 40) = boxD6 := by decide +kernel

private def boxD7 : Stats := (11,37288188922200248674467593888208331649936200870101703,37281365239742261324293640796896350471575198907760640)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD7 : stats (runSlice 202 201 280 40) = boxD7 := by decide +kernel

private def boxD8 : Stats := (6,101120180215599166922705058427,101111284813009145053691520000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD8 : stats (runSlice 202 201 320 40) = boxD8 := by decide +kernel

private def boxD9 : Stats := (5,2790955246238332444372259,2790775095639170940518400)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD9 : stats (runSlice 202 201 360 40) = boxD9 := by decide +kernel

private def boxD10 : Stats := (4,49267084701668592901,49264731152260272000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD10 : stats (runSlice 202 201 400 40) = boxD10 := by decide +kernel

private def boxD11 : Stats := (10,52499662153353797424937027822497028446098323331227,52494061362267545744621977372738450514281923870720)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD11 : stats (runSlice 202 201 440 40) = boxD11 := by decide +kernel

private def boxD12 : Stats := (7,109030946426118956617661309267535029,109023406997492762880280563299788800)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD12 : stats (runSlice 202 201 480 40) = boxD12 := by decide +kernel

private def boxD13 : Stats := (5,15609034296378984484506799,15608320305325346546640000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD13 : stats (runSlice 202 201 520 40) = boxD13 := by decide +kernel

private def boxD14 : Stats := (7,329333950225994160879069224531338061,329314504993474789802589388600320000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD14 : stats (runSlice 202 201 560 40) = boxD14 := by decide +kernel

private def boxD15 : Stats := (6,3800330837080048564136747580851,3800148288780846614291687669760)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD15 : stats (runSlice 202 201 600 40) = boxD15 := by decide +kernel

private def boxD16 : Stats := (9,13632680700706040016740832287361952937135941669,13631762759697029595531992939281818417249239040)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD16 : stats (runSlice 202 201 640 40) = boxD16 := by decide +kernel

private def boxD17 : Stats := (4,400798327202403274289,400786996029942297600)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD17 : stats (runSlice 202 201 680 40) = boxD17 := by decide +kernel

private def boxD18 : Stats := (8,245419271702558138628859789615305619161439,245406110859539142410331562372813124075520)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD18 : stats (runSlice 202 201 720 40) = boxD18 := by decide +kernel

private def boxD19 : Stats := (8,380450336883713158341797458916075529676993,380431022271668803722171854378837708467200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD19 : stats (runSlice 202 201 760 40) = boxD19 := by decide +kernel

private def boxD20 : Stats := (6,20372480058365156061690555490171,20371740400143897357673993651200)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD20 : stats (runSlice 202 201 800 40) = boxD20 := by decide +kernel

private def boxD21 : Stats := (6,27473225436787699034930397594509,27472276438564392936330407424000)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD21 : stats (runSlice 202 201 840 40) = boxD21 := by decide +kernel

private def boxD22 : Stats := (4,1035236053856891797109,1035212968426828322880)
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem statsD22 : stats (runSlice 202 201 880 40) = boxD22 := by decide +kernel

private def summaryD : Stats := (merge boxD0 (merge boxD1 (merge boxD2 (merge boxD3 (merge boxD4 (merge boxD5 (merge boxD6 (merge boxD7 (merge boxD8 (merge boxD9 (merge boxD10 (merge boxD11 (merge boxD12 (merge boxD13 (merge boxD14 (merge boxD15 (merge boxD16 (merge boxD17 (merge boxD18 (merge boxD19 (merge boxD20 (merge boxD21 (merge boxD22 (0,1,1))))))))))))))))))))))))
set_option maxRecDepth 60000 in
private theorem statsRunD : stats (run 202 201) = summaryD := by
  rw [run202_eq]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,statsD0,statsD1,statsD2,statsD3,statsD4,statsD5,statsD6,statsD7,statsD8,statsD9,statsD10,statsD11,statsD12,statsD13,statsD14,statsD15,statsD16,statsD17,statsD18,statsD19,statsD20,statsD21,statsD22,stats_nil,summaryD]

private def summary : Stats := merge (merge summaryA summaryB) (merge summaryC summaryD)
private theorem exactStats : stats xs = summary := by
  simp only [xs,leftGroup,rightGroup,stats_append,statsRunA,statsRunB,statsRunC,statsRunD,summary]
set_option maxRecDepth 60000 in
theorem candidate_count : xs.length = 1372 := by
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
theorem budget_exact : (2:ℕ)^21917 < boundary * D := by decide +kernel

#print axioms budget_exact

private theorem fibEq : ∀ n, WiderFibCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by rw [WiderFibCore.fib_add_two,Nat.fib_add_two,fibEq n,fibEq (n+1)]

set_option maxRecDepth 60000 in
private theorem fibBudget : f < boundary * (∏ q ∈ Q,q) := by
  rw [dProd]
  have hh := WiderFibCore.fib_binaryEnvelope 31310 (by decide)
  have expEq : WiderFibCore.binaryExponent 31310 = 21917 := by decide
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
private theorem exactFrontF : WiderFrontBridge.front 31310 = L := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem exactFrontG : WiderFrontBridge.front 31311 = U := by decide +kernel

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
theorem comparison : (Nat.fib 31310).totient ≠ (Nat.fib 31311).totient := by
  change f.totient ≠ g.totient
  let r := WiderFrontBaseline.smallRow 31310 false
  have hr : 1000000*g ≤ 1618034*f := WiderResidualData.ratio_from_index r (by decide)
  exact Ne.symm (comparisonGeneric (Nat.fib_pos.mpr (by decide)) hr lower upper exactGap)
#print axioms comparison

end WiderRankWheel31310MultiV2
