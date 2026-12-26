import WiderRankWheelProductV1

namespace WiderRankWheel18151V5
open scoped BigOperators
open WiderRankWheelProductV1
open WiderOrdinaryWheelRankCounts WiderWheeledDyadicEuler

private abbrev f := Nat.fib 18152
private abbrev g := Nat.fib 18151
private def boundary : ℕ := 3671243
private def pass (q : ℕ) : Bool :=
  decide (1001 < q ∧ q < boundary ∧ q.Coprime 30030)
private def run (a : ℕ) : List ℕ :=
  ((List.range 810).map (fun j => a + 4538*j)).filter pass
private def xs : List ℕ := run 1 ++ run 4537
private def Q := xs.toFinset
private def T := f.primeFactors.filter (fun p => 1001 < p)
private def L : List ℕ := [3,7]
private def U : List ℕ := [13]

private theorem coversRun {a p : ℕ} (ha : a ≤ 4537)
    (hp : 1001 < p) (hc : p < boundary) (hw : p.Coprime 30030)
    (h : ∃ j, p = a+4538*j) : p ∈ run a := by
  obtain ⟨j,ej⟩ := h
  have hj : j < 810 := by unfold boundary at hc; omega
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr hj,ej.symm⟩,
    decide_eq_true_eq.mpr ⟨hp,hc,hw⟩⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankGate : (ranks 18152 smooth1001).all (fun r => decide (2269 ∣ r)) = true := by
  decide +kernel

theorem coverage (p : ℕ) (hp : p ∈ T) (hc : p < boundary) : p ∈ Q := by
  have h := Finset.mem_filter.mp hp
  have hpP := Nat.prime_of_mem_primeFactors h.1
  have hpD := Nat.dvd_of_mem_primeFactors h.1
  have h5 : 5 < p := by omega
  obtain ⟨r,hr0,hrM,hrP,hres⟩ :=
    WiderFibRankResidue.fib_prime_divisor_index (m:=18152) (by decide) hpP h5 hpD
  have hnS : r ∉ smooth1001 := fun hr => (Nat.not_le_of_gt h.2) (smooth_safe r hr p hpP hrP)
  have hd := (WiderSmallDivisor.divs178_spec (q:=r) (by decide : 0 < 18152) (by decide)).mpr ⟨hr0,hrM⟩
  have hR : r ∈ ranks 18152 smooth1001 :=
    List.mem_filter.mpr ⟨hd,decide_eq_true_eq.mpr hnS⟩
  have hsmall := decide_eq_true_eq.mp ((List.all_eq_true.mp rankGate) r hR)
  have hres' : 2269 ∣ p-1 ∨ 2269 ∣ p+1 := hres.elim (fun h => Or.inl (hsmall.trans h)) (fun h => Or.inr (hsmall.trans h))
  have hpodd := Nat.odd_iff.mp (hpP.odd_of_ne_two (by omega))
  have hx := WiderRankPositiveAP.in_two_APs (m:=18152) (r:=2269)
    (by decide) (by decide) hpP.one_lt hpodd
    (fun he => False.elim ((by decide : 18152 % 2 ≠ 1) he)) hres'
  have hw := WiderWheeledAP.large_prime_coprime hpP h.2 (dvd_refl 30030)
  apply List.mem_toFinset.mpr
  apply List.mem_append.mpr
  rcases hx with hpos | hneg
  · exact Or.inl (coversRun (by decide) h.2 hc hw hpos)
  · exact Or.inr (coversRun (by decide) h.2 hc hw hneg)

#print axioms coverage

private theorem xsRange (p : ℕ) (hp : p ∈ xs) : 1001 < p ∧ p < boundary := by
  have h : p ∈ run 1 ∨ p ∈ run 4537 := List.mem_append.mp hp
  have sub (a : ℕ) (ha : p ∈ run a) : 1001 < p ∧ p < boundary := by
    have wh : 1001 < p ∧ p < boundary ∧ p.Coprime 30030 :=
      of_decide_eq_true (List.mem_filter.mp ha).2
    exact ⟨wh.1,wh.2.1⟩
  exact h.elim (sub 1) (sub 4537)

private theorem runForm {a p : ℕ} (h : p ∈ run a) :
    ∃ j, j < 810 ∧ p = a + 4538*j := by
  obtain ⟨j,hj,hp⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨j,List.mem_range.mp hj,hp.symm⟩

private theorem runNodup (a : ℕ) : (run a).Nodup := by
  unfold run
  apply List.Nodup.filter
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  omega

theorem nodupXs : xs.Nodup := by
  apply (runNodup 1).append (runNodup 4537)
  rw [List.disjoint_iff_ne]
  intro p hp q hq neq
  obtain ⟨i,hi,ei⟩ := runForm hp
  obtain ⟨j,hj,ej⟩ := runForm hq
  omega
#print axioms nodupXs


private def runSlice (a base len : ℕ) : List ℕ :=
  ((List.range' base len).map (fun j => a + 4538*j)).filter pass

private theorem runSlice_join (a base k l : ℕ) :
    runSlice a base (k+l) = runSlice a base k ++ runSlice a (base+k) l := by
  unfold runSlice
  rw [← List.range'_append_1 (s:=base) (m:=k) (n:=l),List.map_append,List.filter_append]

private def runChunks (a base : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => runSlice a base 45 ++ runChunks a (base+45) k

private theorem runChunks_eq_slice (a base k : ℕ) :
    runChunks a base k = runSlice a base (45*k) := by
  induction k generalizing base with
  | zero => simp [runChunks,runSlice]
  | succ k ih =>
    rw [runChunks,ih,Nat.mul_succ,Nat.add_comm (45*k) 45,runSlice_join]

private theorem run_eq_chunks (a : ℕ) : run a = runChunks a 0 18 := by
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

private def boxL0 : Stats := (17,740449395525264692520612776002841329211713112652812622880554209923779246641758672843,740213343661180883577779581765230244924642685212868933751399489648438456184995840000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL0 : stats (runSlice 1 0 45) = boxL0 := by decide +kernel

private def boxL1 : Stats := (15,11035616923821065087581307970325275656520972506527527933593251731564757660724911507,11035045844032809180420577822294854608969594653177775267602723391014255837839360000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL1 : stats (runSlice 1 45 45) = boxL1 := by decide +kernel

private def boxL2 : Stats := (18,4703477382232659469403483998684970659893670584598010130457444388946588375073170505710717132733341842257,4703308894384084111467802148818598886286164210408222363049318199124548909015882905644002149662720000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL2 : stats (runSlice 1 90 45) = boxL2 := by decide +kernel

private def boxL3 : Stats := (17,2957733456874698002489614053146957381155404608596752159611860014896238753905907596724348935521477817,2957662356083906962130270041382139571646206097087032495061072684507029616123969772190605162577920000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL3 : stats (runSlice 1 135 45) = boxL3 := by decide +kernel

private def boxL4 : Stats := (19,217858446134945203479619271509816916099208929376793633996153555358954335171415958428022742792610168034960720746267,217853950815432041936565352353111994981160292762768325969113896676617341141097851815485842423803912130658304000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL4 : stats (runSlice 1 180 45) = boxL4 := by decide +kernel

private def boxL5 : Stats := (17,7248403792618016198469735042965733704719695609192333381031387531680428216720608756744836617484116526407,7248293967754041059702448506075523158259150695038680410952008368394804274999007146529691325274521600000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL5 : stats (runSlice 1 225 45) = boxL5 := by decide +kernel

private def boxL6 : Stats := (16,96527054918419523307678289449864929586496249914680397348236666735556241250000049112990932770748457,96525893039394795985840615398227091971349527721931630308306605247217982892187714642130239488000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL6 : stats (runSlice 1 270 45) = boxL6 := by decide +kernel

private def boxL7 : Stats := (19,3469493630781553451185053885531032152240604433806157986667792151959090994199861099116525721788062328621437331427580371,3469450675301871504277138830782942685765482162720476030433452432303814048451365465277976132754517100927129328025600000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL7 : stats (runSlice 1 315 45) = boxL7 := by decide +kernel

private def boxL8 : Stats := (17,11719622200748747266240974046426935741637112297904664656625404122884689620423281531495584782310599186398289,11719507316296427367705484043501608490924659996384302578737325089056284016185446502381659824328802304000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL8 : stats (runSlice 1 360 45) = boxL8 := by decide +kernel

private def boxL9 : Stats := (18,140277503287240431820644810194618881320699532011519329214031256696255910644011264238063299711567381298265056976347,140276195686978251524965358809605489050925950919385408122630081241853160268785851339167874864085596438003712000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL9 : stats (runSlice 1 405 45) = boxL9 := by decide +kernel

private def boxL10 : Stats := (17,402277962394810602263183103568997652387629005178315868400434104949514868890129423836190760964736452857649083,402274759797460712260258260745848362412098321532575924675598452738933911548639234364196856762743547494400000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL10 : stats (runSlice 1 450 45) = boxL10 := by decide +kernel

private def boxL11 : Stats := (16,898418448850322604426107343796000437038608280029850266591726544102044370310526012862308210643156369641,898412344286552577826734227818584866992016939188029259332134373288271364384045560218056892245606400000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL11 : stats (runSlice 1 495 45) = boxL11 := by decide +kernel

private def boxL12 : Stats := (18,21131415399996842608899591768476839173547529066051141214884418409968940554241849321034678346495963549980084244497413,21131266344179259750749137272932230157479708208637909134051845121734375693906635472245656864690429548599391027200000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL12 : stats (runSlice 1 540 45) = boxL12 := by decide +kernel

private def boxL13 : Stats := (18,83809723120732830650860223852441965456584687071446532061167369114619150086410073242722338148940954604076082663304933,83809175485499022142281174953937372386907129015045869052085964959970691993194285417637562128620395365245386752000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL13 : stats (runSlice 1 585 45) = boxL13 := by decide +kernel

private def boxL14 : Stats := (19,891331897339674423418555181390884454031830861615362220803434864091956421522487580009609569039592998305506564733395274695259,891326171626610338669019014032542121407636826134748962434414655520684700076525653655605969582427549096930910425579520000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL14 : stats (runSlice 1 630 45) = boxL14 := by decide +kernel

private def boxL15 : Stats := (15,31561093209671377882536735989398893345655941684349278697291975619760972509615520595610199141518371,31560943458728073360725149850058723425636659482734102789171082549420944015595967631578185596928000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL15 : stats (runSlice 1 675 45) = boxL15 := by decide +kernel

private def boxL16 : Stats := (18,3077982946726609667720290436856455948865661839306800330103679391035021350044669808489645464252191866717656174585634661,3077966484472496693063379020371333058910244065496310600072576053950685545887034230468703865413829920579586621440000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL16 : stats (runSlice 1 720 45) = boxL16 := by decide +kernel

private def boxL17 : Stats := (18,8644127200836056351743681638141489485442633920943022612975491951442691336054453910831431758229546637325390873375477241,8644083547707296194277942899238205635798897043447392964235861698101819836517922978592475317212817167392132038656000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsL17 : stats (runSlice 1 765 45) = boxL17 := by decide +kernel

private def summaryL : Stats := (merge boxL0 (merge boxL1 (merge boxL2 (merge boxL3 (merge boxL4 (merge boxL5 (merge boxL6 (merge boxL7 (merge boxL8 (merge boxL9 (merge boxL10 (merge boxL11 (merge boxL12 (merge boxL13 (merge boxL14 (merge boxL15 (merge boxL16 (merge boxL17 (0,1,1)))))))))))))))))))
private theorem statsRunL : stats (run 1) = summaryL := by
  rw [run_eq_chunks]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,statsL0,statsL1,statsL2,statsL3,statsL4,statsL5,statsL6,statsL7,statsL8,statsL9,statsL10,statsL11,statsL12,statsL13,statsL14,statsL15,statsL16,statsL17,stats_nil,summaryL]

private def boxR0 : Stats := (16,10210238595156966173482341338404246701833441102156089070696852547077282488393907,10207595559313773047784579510477153564885932624290765844497420335939669983232000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR0 : stats (runSlice 4537 0 45) = boxR0 := by decide +kernel

private def boxR1 : Stats := (17,834931123792718545328296447740217491981476818440341887674274323110221540240127715571130181289,834881790670594464403614011089641920571813815996104039806407196348092138626916101914624000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR1 : stats (runSlice 4537 45 45) = boxR1 := by decide +kernel

private def boxR2 : Stats := (19,2060600886704967390340273818151124508561449417646811282437537957747550599058755629770347590048981722513696759,2060522308511751470243366689387082300804689019845411488876796044628714213630335797060718762697754148864000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR2 : stats (runSlice 4537 90 45) = boxR2 := by decide +kernel

private def boxR3 : Stats := (18,2347640516081808024960524730730136996119069037182166451208960137610538139843983479683957907843679079172673,2347581142056210732585323556340158875218002996913031571170173655873972313220079458824323175146323968000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR3 : stats (runSlice 4537 135 45) = boxR3 := by decide +kernel

private def boxR4 : Stats := (17,291434878205271878170429836783405721938650936857424524629193032049371166510500904475165537119867556693,291429540437261613050457400554690742022506148932184602627947762347208765098958433642949319327744000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR4 : stats (runSlice 4537 180 45) = boxR4 := by decide +kernel

private def boxR5 : Stats := (16,5900768988454886174585789672967519122187420902184068528811762790483590487033545688701898385400227,5900684372543692431066002921211728438143315062656181169986747399519195782165760729827141222400000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR5 : stats (runSlice 4537 225 45) = boxR5 := by decide +kernel

private def boxR6 : Stats := (17,111797398140571933016702475351215440402938109369804613959596652841700158705799560750133815604956802891749,111795956631492233591267592463497219663773531495519324859810903407401520583505531686650786044968960000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR6 : stats (runSlice 4537 270 45) = boxR6 := by decide +kernel

private def boxR7 : Stats := (17,1453973525731271050334589553267313245255965775765379574223223806232213928875899058605153329001378316549263,1453957407273829148377616036418682553555165497846433989119639782539002864822979420018917011212858294272000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR7 : stats (runSlice 4537 315 45) = boxR7 := by decide +kernel

private def boxR8 : Stats := (17,11688190169008595347669424150642463209034446256774867155216364159086955343456687944809276447450221966028021,11688075574218754881512011728322435352748618569360169958638418614554553072788208480527934786644213760000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR8 : stats (runSlice 4537 360 45) = boxR8 := by decide +kernel

private def boxR9 : Stats := (18,150847861645391250197845132773159643345821150956380590585166563073949819546553668202165541217245266093176614745743,150846460994753671444099429145173040576843110700772925293709422533946117612890542068131874308512492400777625600000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR9 : stats (runSlice 4537 405 45) = boxR9 := by decide +kernel

private def boxR10 : Stats := (15,95885058140831726716739309778448840422464579272207959783109040276040511974605700186862383162751,95884388435224761705341669206733689240114642161154939557461703635120906901687212244467712000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR10 : stats (runSlice 4537 450 45) = boxR10 := by decide +kernel

private def boxR11 : Stats := (19,11004869726915201317058371742420396394433114482166941424676064402278097453260098358914444651863152733496260660510797679671,11004780628505368385395041731783217449191008551026425741422277002130821725793766844459626470411382748444683325837148160000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR11 : stats (runSlice 4537 495 45) = boxR11 := by decide +kernel

private def boxR12 : Stats := (16,3249107177855885885690780216306713629727307569225982664045024267428441095698028453558300158245081240221,3249086807653869129946342331608886714707683730911155044227491556507242017719884192636108034539520000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR12 : stats (runSlice 4537 540 45) = boxR12 := by decide +kernel

private def boxR13 : Stats := (19,229380766804055199716605687256432351991319812421161306829131547328593203189454275326591193378333176120358690537824653217029,229379184176901059963762864743158453705322761429001147001323864174625667751246429217704792560530915293307268791009280000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR13 : stats (runSlice 4537 585 45) = boxR13 := by decide +kernel

private def boxR14 : Stats := (16,34228181807924460786534387058921946167194506146664344936161082313395360636518463891163123834288841760007,34227996586274868627102541692029949721432146803318409229029032480409912330807971054458367491996385280000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR14 : stats (runSlice 4537 630 45) = boxR14 := by decide +kernel

private def boxR15 : Stats := (17,319286223458125190185786368738591673832824052012059771080823290014949985312023234700960651744446106344884334797,319284507711603854243913296241645647761871587884838138865675259159943015995714202499018318706765868302336000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR15 : stats (runSlice 4537 675 45) = boxR15 := by decide +kernel

private def boxR16 : Stats := (19,10309315422163060156522712318506104122899847064673381121321326583916198682203178403718487573211590208691176747116236593576507,10309257206294689723718219992704304501339353458496174772512246940100310084156061591244256402652074152336252307992110694400000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR16 : stats (runSlice 4537 720 45) = boxR16 := by decide +kernel

private def boxR17 : Stats := (17,2522076375127118992242809088453678598372864913293206743521390336057305195115139729305272612978492680775712109993,2522064374172709280749001981535844209282769852076797300154446557360958652776855858279500684558154453745664000000)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem statsR17 : stats (runSlice 4537 765 45) = boxR17 := by decide +kernel

private def summaryR : Stats := (merge boxR0 (merge boxR1 (merge boxR2 (merge boxR3 (merge boxR4 (merge boxR5 (merge boxR6 (merge boxR7 (merge boxR8 (merge boxR9 (merge boxR10 (merge boxR11 (merge boxR12 (merge boxR13 (merge boxR14 (merge boxR15 (merge boxR16 (merge boxR17 (0,1,1)))))))))))))))))))
private theorem statsRunR : stats (run 4537) = summaryR := by
  rw [run_eq_chunks]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,statsR0,statsR1,statsR2,statsR3,statsR4,statsR5,statsR6,statsR7,statsR8,statsR9,statsR10,statsR11,statsR12,statsR13,statsR14,statsR15,statsR16,statsR17,stats_nil,summaryR]


private def summary : Stats := merge summaryL summaryR
private theorem exactStats : stats xs = summary := by
  simp only [xs,stats_append,statsRunL,statsRunR,summary]
set_option maxRecDepth 60000 in
theorem candidate_count : xs.length = 622 := by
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
theorem budget_exact : (2:ℕ)^12706 < boundary * D := by decide +kernel

#print axioms budget_exact

private theorem fibEq : ∀ n, WiderFibCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by rw [WiderFibCore.fib_add_two,Nat.fib_add_two,fibEq n,fibEq (n+1)]

set_option maxRecDepth 60000 in
private theorem fibBudget : f < boundary * (∏ q ∈ Q,q) := by
  rw [dProd]
  have hh := WiderFibCore.fib_binaryEnvelope 18152 (by decide)
  have expEq : WiderFibCore.binaryExponent 18152 = 12706 := by decide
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
private theorem exactFrontF : WiderFrontBridge.front 18152 = L := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem exactFrontG : WiderFrontBridge.front 18151 = U := by decide +kernel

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
    1000000 * WiderEulerCore.numer U * L.prod * D <
      1618033 * WiderEulerCore.numer L * U.prod * N := by decide +kernel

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
theorem comparison : (Nat.fib 18151).totient ≠ (Nat.fib 18152).totient := by
  change g.totient ≠ f.totient
  let r := WiderFrontBaseline.smallRow 18151 true
  have hr : 1618033*g ≤ 1000000*f := WiderResidualData.ratio_from_index r (by decide)
  exact comparisonGeneric (Nat.fib_pos.mpr (by decide)) hr lower upper exactGap

#print axioms comparison

end WiderRankWheel18151V5
