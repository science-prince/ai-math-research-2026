import Init
namespace CubicPhaseTile

def widthMask (w : Nat) : Nat := 2^w-1

def tile (ell pattern : Nat) : Nat → Nat
  | 0 => pattern &&& widthMask ell
  | k+1 =>
     let u := tile ell pattern k
     u ||| (u <<< (ell * 2^k))

theorem tile_spec (ell pattern k j : Nat) :
    (tile ell pattern k).testBit j =
      (decide (j < ell * 2^k) && pattern.testBit (j%ell)) := by
  induction k generalizing j with
  | zero =>
      by_cases hj : j<ell
      · simp [tile,widthMask,hj,Nat.mod_eq_of_lt hj]
      · simp [tile,widthMask,hj]
  | succ k ih =>
      let f := ell*2^k
      change (tile ell pattern k ||| (tile ell pattern k <<< f)).testBit j = _
      have hc : ell*2^(k+1)=f+f := by
        change ell*2^(k+1)=ell*2^k+ell*2^k
        rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih j,ih (j-f),hc]
      change ((decide (j<f) && pattern.testBit (j%ell)) ||
        (decide (f≤j) && (decide (j-f<f) && pattern.testBit ((j-f)%ell)))) =
        (decide (j<f+f) && pattern.testBit (j%ell))
      by_cases hj : j<f
      · have hf := Nat.not_le_of_lt hj
        have hs := Nat.lt_of_lt_of_le hj (Nat.le_add_right f f)
        simp [hj,hf,hs]
      · have hf := Nat.le_of_not_lt hj
        have hs := Nat.sub_lt_iff_lt_add (b:=f) (c:=f) hf
        have hr : (j-f)%ell=j%ell := by
          calc
           (j-f)%ell = ((j-f)+ell*2^k)%ell :=
             (Nat.add_mul_mod_self_left _ _ _).symm
           _ = j%ell := by
             change ((j-f)+f)%ell=j%ell
             rw [Nat.sub_add_cancel hf]
        simp [hj,hf,hs,hr]

def shifted (ell pattern k J w : Nat) : Nat :=
  ((tile ell pattern k) >>> (J%ell)) &&& widthMask w

theorem shifted_spec (ell pattern k J w j : Nat) :
    (shifted ell pattern k J w).testBit j =
      ((decide (J%ell+j<ell*2^k) && pattern.testBit ((J+j)%ell)) &&
       decide (j<w)) := by
  simp only [shifted,widthMask,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,tile_spec,Nat.mod_add_mod]

theorem grid_mod_period (A B J j ell : Nat) :
    (A+B*(J+j))%ell=(A+B*((J+j)%ell))%ell := by
  let M := (J+j)%ell
  let Q := (J+j)/ell
  have decomp : J+j=M+ell*Q := (Nat.mod_add_div (J+j) ell).symm
  calc
    _ = ((A+B*M)+ell*(B*Q))%ell := by
      rw [decomp,Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm B ell]
    _ = _ := Nat.add_mul_mod_self_left _ _ _

theorem one_factor_mask (ell r k J w j : Nat)
    (root : (25+24*r)%ell=0)
    (hit : (shifted ell (2^r) k J w).testBit j=true) :
    ell ∣ (25+24*(J+j)) := by
  rw [shifted_spec] at hit
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
  have hr : r=(J+j)%ell := by
    rw [Nat.testBit_two_pow] at h
    exact of_decide_eq_true h
  apply Nat.dvd_of_mod_eq_zero
  rw [grid_mod_period,←hr,root]

theorem shifted_first_word :
    shifted 5 5 2 3 16=0x5294 := by decide +kernel

#print axioms tile_spec
#print axioms shifted_spec
#print axioms grid_mod_period
#print axioms one_factor_mask
#print axioms shifted_first_word

end CubicPhaseTile
namespace CubicInitPhaseRows
def bitsOf (f : Nat→Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun a w=>2^(f a) ||| w) 0

theorem bits_spec (f : Nat→Nat) (xs : List Nat) (j : Nat) :
    (bitsOf f xs).testBit j=true ↔ ∃ a, a∈xs ∧ f a=j := by
  induction xs with
  | nil => simp [bitsOf]
  | cons a xs ih =>
    change ((2^(f a)) ||| bitsOf f xs).testBit j=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_iff,ih]
    constructor
    · rintro (h|⟨b,hb,z⟩)
      · exact ⟨a,List.mem_cons_self,h⟩
      · exact ⟨b,List.mem_cons_of_mem a hb,z⟩
    · rintro ⟨b,hb,z⟩
      rcases List.mem_cons.mp hb with h|h
      · exact Or.inl (h ▸ z)
      · exact Or.inr ⟨b,h,z⟩

end CubicInitPhaseRows

namespace CubicAllEvenQWheel
theorem period_reduction_checked {r q D : Nat} (r1 : 1<r)
    (per : q^D%r=1) (m : Nat) : q^m%r=q^(m%D)%r := by
  calc
    q^m%r = q^(m%D+D*(m/D))%r :=
      congrArg (fun k : Nat=>q^k%r) (Nat.mod_add_div m D).symm
    _ = (q^(m%D)*(q^D)^(m/D))%r := by rw [Nat.pow_add,Nat.pow_mul]
    _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (q^D),per,Nat.one_pow,
      Nat.mod_eq_of_lt r1,Nat.mul_one,Nat.mod_mod]
end CubicAllEvenQWheel

namespace CubicJointPhaseWheel
open CubicAllEvenQWheel CubicPhaseTile CubicInitPhaseRows
def phases : List Nat := (List.range 120).filter (fun e=>decide (e%6=2∨e%6=4))
def phaseWord : Nat := bitsOf id phases

theorem both_even_phase_mem {m : Nat} (hm : m%6=2∨m%6=4) : m%120∈phases := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  change decide ((m%120)%6=2∨(m%120)%6=4)=true
  rw [Nat.mod_mod_of_dvd _ (by decide : 6∣120)]
  exact decide_eq_true hm

def reachable (r a e : Nat) : Bool :=
  (List.range r).any (fun x => decide ((x^3+a)%r=(a^e%r+x)%r))

def localWord (r D a : Nat) : Nat :=
  if (0<D ∧ 120∣D) ∧ a^D%r=1 then
    bitsOf id (phases.filter (fun e =>
      (List.range (D/120)).any (fun k=>reachable r a (e+120*k))))
  else phaseWord

theorem localWord_keeps {r D p q m : Nat} (hr : 1<r) (hm : m%6=2∨m%6=4)
    (H : p^3+q=q^m+p) : (localWord r D (q%r)).testBit (m%120)=true := by
  let e := m%120
  let fine := m%D
  have M : e∈phases := both_even_phase_mem hm
  unfold localWord
  by_cases C : (0<D ∧ 120∣D) ∧ (q%r)^D%r=1
  · rw [if_pos C]
    apply (bits_spec id _ e).mpr
    refine ⟨e,List.mem_filter.mpr ⟨M,?_⟩,rfl⟩
    have fine_mod : fine%120=e := Nat.mod_mod_of_dvd m C.1.2
    have fine_lt : fine<D := Nat.mod_lt m C.1.1
    have div0 : D%120=0 := Nat.mod_eq_zero_of_dvd C.1.2
    have D_e : 120*(D/120)=D := by
      have S := Nat.mod_add_div D 120
      rw [div0,Nat.zero_add] at S
      exact S
    have k_lt : fine/120 < D/120 := by omega
    have fineE : e+120*(fine/120)=fine := by
      have F := Nat.mod_add_div fine 120
      rwa [fine_mod] at F
    apply List.any_eq_true.mpr
    refine ⟨fine/120,List.mem_range.mpr k_lt,?_⟩
    rw [fineE]
    unfold reachable
    apply List.any_eq_true.mpr
    refine ⟨p%r,List.mem_range.mpr (Nat.mod_lt p (by omega)),?_⟩
    apply decide_eq_true
    have pwr : q^m%r=(q%r)^fine%r := by
      rw [Nat.pow_mod q m r]
      exact period_reduction_checked hr C.2 m
    rw [←pwr]
    calc
      ((p%r)^3+q%r)%r = (p^3+q)%r := by
        rw [Nat.add_mod_mod,←Nat.mod_add_mod ((p%r)^3) r q,←Nat.pow_mod p 3 r,Nat.mod_add_mod]
      _ = (q^m+p)%r := congrArg (fun v : Nat => v%r) H
      _ = (q^m%r+p%r)%r := Nat.add_mod _ _ _
  · rw [if_neg C]
    exact (bits_spec id _ e).mpr ⟨e,M,rfl⟩

structure TruthTable where
  ell : Nat
  phasePeriod : Nat
  words : Array Nat

def makeTable (r D : Nat) : Array Nat :=
  ((List.range r).map (fun a=>localWord r D a)).toArray
def tableReady (t : TruthTable) : Bool :=
  decide (1<t.ell ∧ t.words=makeTable t.ell t.phasePeriod)
def readTable (t : TruthTable) (q : Nat) : Nat :=
  (t.words[q%t.ell]?).getD phaseWord

theorem readTable_exact (t : TruthTable) (q : Nat) (H : tableReady t=true) :
    readTable t q=localWord t.ell t.phasePeriod (q%t.ell) := by
  obtain ⟨r1,E⟩ := of_decide_eq_true H
  unfold readTable
  rw [E,makeTable,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range (Nat.mod_lt _ (by omega : 0<t.ell))]
  rfl

def joint (ts : List TruthTable) (q : Nat) : Nat :=
  ts.foldr (fun t w => readTable t q &&& w) phaseWord

theorem joint_good_bit (ts : List TruthTable) (p q m : Nat)
    (ok : ts.all tableReady=true) (hm : m%6=2∨m%6=4) (H : p^3+q=q^m+p) :
    (joint ts q).testBit (m%120)=true := by
  induction ts with
  | nil =>
    exact (bits_spec id _ (m%120)).mpr ⟨m%120,both_even_phase_mem hm,rfl⟩
  | cons u us ih =>
    change (tableReady u && us.all tableReady)=true at ok
    obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨r1,_⟩ := of_decide_eq_true A
    change (readTable u q &&& joint us q).testBit (m%120)=true
    rw [Nat.testBit_and,readTable_exact u q A]
    exact Bool.and_eq_true_iff.mpr ⟨localWord_keeps r1 hm H,ih B⟩

theorem joint_periodic (ts : List TruthTable) (M q q' : Nat)
    (H : ∀ t∈ts, t.ell ∣ M) (E : q%M=q'%M) : joint ts q=joint ts q' := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have Dr : t.ell∣M := H t (by simp)
    have Rem : q%t.ell=q'%t.ell := by
       rw [←Nat.mod_mod_of_dvd q Dr,←Nat.mod_mod_of_dvd q' Dr,E]
    have J := ih (fun u hu => H u (List.mem_cons_of_mem _ hu))
    change readTable t q &&& joint ts q=readTable t q' &&& joint ts q'
    rw [J,readTable,readTable,Rem]

structure JoinPacket where
  modulus : Nat
  tables : List TruthTable
  killed : List Nat  -- grid lane indices at zero origin, modulo modulus

def packetReady (P : JoinPacket) : Bool :=
  (P.tables.all (fun t => decide (t.ell∣P.modulus))) &&
  (P.killed.all (fun j=>decide (j<P.modulus) && (joint P.tables (25+24*j)==0)))

def transfer (P : JoinPacket) (J w fuel : Nat) : Nat :=
  shifted P.modulus (bitsOf id P.killed) fuel J w

theorem joint_transfer_sound (P : JoinPacket) (p m J w fuel j : Nat)
    (tables : P.tables.all tableReady=true) (ok : packetReady P=true)
    (B : (transfer P J w fuel).testBit j=true) (hm : m%6=2∨m%6=4) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  intro H
  have G := joint_good_bit P.tables p (25+24*(J+j)) m tables hm H
  obtain ⟨PD,PP⟩ := Bool.and_eq_true_iff.mp ok
  rw [transfer,shifted_spec] at B
  have bit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp B).1).2
  obtain ⟨v,hv,EV⟩ := (bits_spec id P.killed ((J+j)%P.modulus)).mp bit
  have Ev : v=(J+j)%P.modulus := EV
  have E := grid_mod_period 25 24 J j P.modulus
  rw [←Ev] at E
  have EQ := joint_periodic P.tables P.modulus _ _
    (fun t h=>of_decide_eq_true ((List.all_eq_true.mp PD) t h)) E
  have Z := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp PP) v hv)).2
  rw [EQ,Z,Nat.zero_testBit] at G
  contradiction

def t5 : TruthTable := ⟨5,120,#[0x514514514514514514514514514514,0x514514514514514514514514514514,0x110110110110110110110110110110,0x404404404404404404404404404404,0x0]⟩
#time theorem t5Ready : tableReady t5=true := by decide +kernel

def t7 : TruthTable := ⟨7,120,#[0x514514514514514514514514514514,0x514514514514514514514514514514,0x410410410410410410410410410410,0x514514514514514514514514514514,0x410410410410410410410410410410,0x514514514514514514514514514514,0x0]⟩
#time theorem t7Ready : tableReady t7=true := by decide +kernel

def t13 : TruthTable := ⟨13,120,#[0x514514514514514514514514514514,0x514514514514514514514514514514,0x504504504504504504504504504504,0x514514514514514514514514514514,0x410410410410410410410410410410,0x404404404404404404404404404404,0x510510510510510510510510510510,0x414414414414414414414414414414,0x110110110110110110110110110110,0x514514514514514514514514514514,0x410410410410410410410410410410,0x114114114114114114114114114114,0x514514514514514514514514514514]⟩
#time theorem t13Ready : tableReady t13=true := by decide +kernel

def t37 : TruthTable := ⟨37,360,#[0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x400400400400400400400400400400,0x514514514514514514514514514514,0x410410410410410410410410410410,0x104104104104104104104104104104,0x514514514514514514514514514514,0x514514514514514514514514514514,0x504504504504504504504504504504,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x504504504504504504504504504504,0x114114114114114114114114114114,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x114114114114114114114114114114,0x514514514514514514514514514514,0x514514514514514514514514514514,0x410410410410410410410410410410,0x514514514514514514514514514514,0x514514514514514514514514514514,0x10010010010010010010010010010,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x0]⟩
#time theorem t37Ready : tableReady t37=true := by decide +kernel

def pairPacket : JoinPacket := ⟨65,[t5,t13],[2,23]⟩
#time theorem pairPacketReady : packetReady pairPacket=true := by decide +kernel

def triplePacket : JoinPacket := ⟨2405,[t5,t13,t37],[7,23,67,88,118,132,142,153,157,179,183,197,202,218,243,262,283,303,327,342,348,368,392,413,457,478,488,512,522,543,587,608,652,673,697,717,738,782,803,847,858,868,872,882,912,933,969,977,993,998,1002,1028,1042,1043,1057,1063,1067,1082,1107,1128,1172,1187,1188,1193,1213,1237,1252,1258,1302,1323,1353,1367,1413,1432,1437,1453,1474,1478,1497,1518,1538,1562,1583,1598,1622,1627,1632,1648,1692,1713,1757,1783,1797,1807,1822,1834,1843,1887,1908,1927,1952,1968,1973,1992,2019,2038,2082,2103,2147,2153,2163,2168,2212,2233,2264,2277,2298,2323,2338,2342,2362,2363]⟩
#time theorem triplePacketReady : packetReady triplePacket=true := by decide +kernel

def quadPacket : JoinPacket := ⟨16835,[t5,t7,t13,t37],[7,18,23,67,77,88,118,132,137,142,153,179,202,243,303,327,342,343,348,354,368,392,413,457,462,473,478,488,522,543,553,564,587,592,608,613,658,697,782,798,803,847,858,868,872,882,912,917,928,933,977,993,998,1028,1042,1043,1047,1057,1063,1082,1187,1188,1213,1237,1252,1253,1258,1302,1323,1353,1367,1372,1383,1413,1432,1437,1453,1474,1497,1502,1518,1538,1598,1622,1649,1663,1692,1708,1713,1757,1768,1783,1797,1822,1827,1834,1838,1843,1848,1887,1908,1927,1952,1953,1957,1973,1992,2093,2147,2153,2163,2167,2168,2212,2233,2277,2282,2293,2298,2323,2338,2342,2352,2363,2377,2412,2428,2482,2547,2562,2588,2602,2618,2623,2648,2667,2688,2708,2732,2737,2748,2753,2797,2818,2862,2867,2883,2893,2917,2958,3057,3063,3078,3122,3129,3143,3187,3192,3203,3208,3248,3252,3273,3287,3317,3322,3338,3374,3388,3407,3448,3462,3472,3512,3528,3533,3577,3593,3598,3618,3642,3647,3658,3663,3707,3728,3758,3772,3777,3842,3857,3883,3943,3962,3967,3983,3988,4003,4027,4032,4037,4053,4097,4102,4113,4118,4162,4188,4202,4212,4227,4232,4239,4248,4253,4284,4332,4358,4373,4424,4438,4443,4487,4498,4508,4552,4557,4568,4573,4617,4638,4669,4682,4683,4687,4703,4743,4757,4767,4877,4893,4898,4928,4942,4963,4967,4989,4993,5007,5012,5023,5028,5053,5072,5093,5137,5142,5152,5158,5178,5257,5298,5322,5332,5348,5353,5397,5418,5462,5467,5483,5507,5527,5534,5548,5579,5592,5597,5613,5653,5668,5682,5719,5733,5779,5787,5793,5803,5808,5812,5838,5852,5873,5877,5892,5917,5933,5938,5978,5982,5997,5998,6003,6047,6052,6062,6068,6223,6237,6242,6258,6262,6263,6284,6288,6307,6328,6348,6367,6372,6377,6388,6393,6432,6437,6442,6447,6458,6502,6507,6523,6552,6593,6607,6617,6689,6697,6713,6718,6762,6778,6783,6802,6829,6832,6843,6848,6892,6913,6957,6962,6963,6978,7014,7028,7074,7088,7133,7152,7168,7172,7173,7222,7238,7282,7287,7298,7303,7329,7333,7347,7357,7368,7394,7398,7412,7417,7433,7518,7532,7557,7583,7607,7623,7628,7662,7672,7693,7727,7737,7742,7753,7758,7802,7823,7847,7867,7872,7888,7912,7984,8062,8073,8078,8083,8087,8097,8124,8127,8138,8148,8192,8197,8208,8213,8217,8243,8257,8258,8272,8278,8297,8309,8322,8323,8343,8383,8402,8428,8467,8517,8533,8538,8568,8582,8624,8628,8642,8647,8652,8663,8668,8689,8693,8712,8733,8777,8782,8798,8813,8827,8847,8852,8957,8972,8988,9022,9037,9049,9058,9102,9107,9118,9123,9142,9167,9183,9188,9207,9237,9253,9368,9378,9419,9427,9433,9443,9448,9492,9513,9538,9553,9557,9562,9573,9578,9604,9618,9627,9643,9687,9692,9708,9723,9734,9762,9777,9799,9863,9882,9903,9923,9937,9947,9968,9988,10012,10017,10028,10033,10077,10098,10108,10122,10142,10147,10163,10252,10317,10332,10337,10353,10358,10402,10423,10437,10467,10472,10478,10483,10488,10492,10502,10532,10553,10589,10597,10602,10618,10654,10663,10677,10687,10702,10714,10728,10792,10807,10808,10813,10833,10857,10878,10899,10922,10927,10938,10943,10973,10987,11018,11029,11052,11057,11073,11094,11158,11218,11232,11242,11247,11263,11268,11312,11333,11377,11382,11393,11403,11417,11442,11454,11463,11507,11512,11528,11547,11612,11627,11639,11702,11718,11723,11767,11773,11783,11788,11832,11837,11848,11853,11884,11897,11918,11949,11958,11962,11967,11982,11983,12009,12023,12032,12128,12143,12157,12173,12178,12182,12194,12208,12222,12227,12243,12268,12287,12292,12308,12313,12352,12367,12373,12417,12422,12438,12453,12513,12527,12537,12612,12628,12633,12677,12698,12712,12737,12742,12758,12763,12807,12828,12842,12872,12877,12893,12907,12922,12994,13018,13027,13053,13059,13067,13068,13082,13083,13088,13092,13132,13153,13197,13202,13213,13218,13262,13277,13283,13304,13327,13332,13348,13423,13438,13489,13503,13522,13538,13543,13563,13587,13608,13647,13652,13657,13668,13673,13699,13717,13738,13748,13782,13787,13808,13822,13832,13859,13977,13993,13998,14032,14044,14063,14107,14112,14123,14128,14172,14188,14193,14217,14237,14242,14258,14289,14322,14348,14354,14363,14387,14448,14453,14497,14518,14548,14562,14567,14572,14578,14583,14587,14599,14609,14613,14627,14632,14648,14692,14697,14713,14718,14733,14772,14784,14798,14858,14887,14903,14908,14942,14952,14973,14994,15017,15022,15033,15038,15043,15082,15103,15117,15127,15147,15168,15288,15302,15327,15342,15358,15363,15399,15407,15423,15428,15432,15458,15472,15477,15488,15493,15497,15512,15537,15558,15602,15607,15617,15623,15643,15682,15783,15797,15813,15843,15862,15867,15883,15894,15904,15908,15927,15932,15943,15948,15992,16013,16028,16057,16062,16078,16079,16093,16104,16153,16198,16237,16252,16268,16273,16317,16338,16357,16382,16387,16398,16403,16422,16449,16468,16512,16517,16533,16583,16597,16622,16694,16707,16723,16727,16728,16753,16772,16792,16793,16807]⟩
#time theorem quadPacketReady : packetReady quadPacket=true := by decide +kernel

theorem pair_tables_ready : pairPacket.tables.all tableReady=true := by
  change (tableReady t5 && (tableReady t13 && true))=true
  rw [t5Ready,t13Ready]
  rfl
theorem triple_tables_ready : triplePacket.tables.all tableReady=true := by
  change (tableReady t5 && (tableReady t13 && (tableReady t37 && true)))=true
  rw [t5Ready,t13Ready,t37Ready]
  rfl
theorem quad_tables_ready : quadPacket.tables.all tableReady=true := by
  change (tableReady t5 && (tableReady t7 && (tableReady t13 && (tableReady t37 && true))))=true
  rw [t5Ready,t7Ready,t13Ready,t37Ready]
  rfl

theorem pair_fixed_classes : pairPacket.killed=[2,23] := by decide

theorem reachable_at_checked_period {r D p q m : Nat} (hr : 1<r)
    (hp : (q%r)^D%r=1) (H : p^3+q=q^m+p) :
    reachable r (q%r) (m%D)=true := by
  have P : q^m%r=(q%r)^(m%D)%r := by
    rw [Nat.pow_mod q m r]
    exact period_reduction_checked hr hp m
  unfold reachable
  apply List.any_eq_true.mpr
  refine ⟨p%r,List.mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
  apply decide_eq_true
  rw [←P]
  calc
    ((p%r)^3+q%r)%r = (p^3+q)%r := by
      rw [Nat.add_mod_mod,←Nat.mod_add_mod ((p%r)^3) r q,←Nat.pow_mod p 3 r,Nat.mod_add_mod]
    _ = (q^m+p)%r := congrArg (fun v : Nat=>v%r) H
    _ = (q^m%r+p%r)%r := Nat.add_mod _ _ _

/-- The small pair's two classes require incompatible phases modulo 4.
    It excludes every even exponent, even without importing m mod 6. -/
theorem pair65_no_even {p q m : Nat} (hq : q%65=8∨q%65=57)
    (he : m%2=0) : p^3+q≠q^m+p := by
  intro H
  have E : m%4=0∨m%4=2 := by omega
  have Q5 := Nat.mod_mod_of_dvd q (by decide : 5∣65)
  have Q13 := Nat.mod_mod_of_dvd q (by decide : 13∣65)
  rcases hq with Q|Q
  · rw [Q] at Q5 Q13
    have h5 : q%5=3 := Q5.symm
    have h13 : q%13=8 := Q13.symm
    rcases E with A|A
    · have T := reachable_at_checked_period (r:=5) (D:=4) (by decide)
        (by rw [h5]) H
      rw [h5,A] at T
      exact (by decide : reachable 5 3 0≠true) T
    · have T := reachable_at_checked_period (r:=13) (D:=4) (by decide)
        (by rw [h13]) H
      rw [h13,A] at T
      exact (by decide : reachable 13 8 2≠true) T
  · rw [Q] at Q5 Q13
    have h5 : q%5=2 := Q5.symm
    have h13 : q%13=5 := Q13.symm
    rcases E with A|A
    · have T := reachable_at_checked_period (r:=13) (D:=4) (by decide)
        (by rw [h13]) H
      rw [h13,A] at T
      exact (by decide : reachable 13 5 0≠true) T
    · have T := reachable_at_checked_period (r:=5) (D:=4) (by decide)
        (by rw [h5]) H
      rw [h5,A] at T
      exact (by decide : reachable 5 2 2≠true) T

theorem pair_packet_direct (p m j : Nat) (h : j%65∈pairPacket.killed)
    (hm : m%6=2∨m%6=4) : p^3+(25+24*j)≠(25+24*j)^m+p := by
  have E := grid_mod_period 25 24 0 j 65
  simp only [Nat.zero_add] at E
  apply pair65_no_even
  · rw [E]
    rw [pair_fixed_classes] at h
    rcases List.mem_cons.mp h with H |H
    · left
      rw [H]
    · right
      rw [List.mem_singleton.mp H]
  · rcases hm with X|X <;> omega

#print axioms localWord_keeps
#print axioms readTable_exact
#print axioms joint_good_bit
#print axioms joint_periodic
#print axioms joint_transfer_sound
#print axioms t5Ready
#print axioms t7Ready
#print axioms t13Ready
#print axioms t37Ready
#print axioms pairPacketReady
#print axioms triplePacketReady
#print axioms quadPacketReady
#print axioms pair_tables_ready
#print axioms triple_tables_ready
#print axioms quad_tables_ready
#print axioms pair_fixed_classes
#print axioms reachable_at_checked_period
#print axioms pair65_no_even
#print axioms pair_packet_direct
end CubicJointPhaseWheel

namespace CubicJointPhaseWheel
def excludesZeroRows (P : JoinPacket) : Bool :=
  P.killed.all (fun j =>
    P.tables.all (fun t => !((25+24*j)%t.ell==0)))
#time theorem no_aux_modulus_equals_marked_q :
    excludesZeroRows pairPacket=true ∧ excludesZeroRows triplePacket=true ∧
      excludesZeroRows quadPacket=true := by decide +kernel

def inputAfterCertifiedQOnlyOld : List (List Nat) :=
  [[193,241,313,337,457,673,1153,1201,1321,1657,1753,1873,2017,2137,2377,2473,2521,2713,2857,3001],
   [3313,3361,3673,4057,4177,4201,4561,4993,5233,5857,5953,6121],
   [6217,6361,6553,6577,6841,6961,7057,7393,7417,7537,7681,7753,7873,8017,8353,8713,8761,9241,9433,9721,9817,10273,10321,10657,10753,10993,11113,11257,11497,11833,12073,12097,12241],
   [12433,12577,12721,12841,13177,13513]]
def addsAgainstPacket (P : JoinPacket) (l : List Nat) : Nat :=
  (l.filter (fun q => decide (((q-25)/24)%P.modulus∈P.killed))).length
theorem net_old_surviving_batch :
    ((inputAfterCertifiedQOnlyOld.map (addsAgainstPacket pairPacket)),
     (inputAfterCertifiedQOnlyOld.map (addsAgainstPacket triplePacket)),
     (inputAfterCertifiedQOnlyOld.map (addsAgainstPacket quadPacket))) =
       ([1,0,4,0],[3,1,4,0],[5,2,5,0]) := by decide +kernel

#time theorem jointQuad_word_0_128 : transfer quadPacket 0 128 1=0x400000010020080000000000840080 := by decide +kernel
#time theorem jointQuad_word_128_128 : transfer quadPacket 128 128 1=0x80000000004000008000002004210 := by decide +kernel
#time theorem jointQuad_word_256_256 : transfer quadPacket 256 256 1=0x1004200420000000000200001000001000410c000800000800000000000 := by decide +kernel
#time theorem jointQuad_word_512_64 : transfer quadPacket 512 64 1=0x10020080000400 := by decide +kernel
#print axioms no_aux_modulus_equals_marked_q
#print axioms net_old_surviving_batch
#print axioms jointQuad_word_0_128
#print axioms jointQuad_word_128_128
#print axioms jointQuad_word_256_256
#print axioms jointQuad_word_512_64
end CubicJointPhaseWheel
