import Init

namespace Cubic645DiscreteRow

def finiteSum (n : Nat) (f : Nat→Int) : Int :=
  ((List.range n).map f).sum

theorem finiteSum_succ (n : Nat) (f : Nat→Int) :
    finiteSum (n+1) f=finiteSum n f+f n := by
  simp only [finiteSum,List.range_succ,List.map_append,List.sum_append_int,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]

theorem finiteSum_add (a b : Nat) (f : Nat→Int) :
    finiteSum (a+b) f=finiteSum a f+finiteSum b (fun j=>f (a+j)) := by
  simp only [finiteSum,List.range_add,List.map_append,List.sum_append_int,List.map_map,Function.comp_def]

theorem finiteSum_const (n : Nat) (c : Int) :
    finiteSum n (fun _=>c)=(n:Int)*c := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ,ih,Int.natCast_succ]
    grind only

theorem finiteSum_scale (n : Nat) (f : Nat→Int) (c : Int) :
    finiteSum n (fun i=>c*f i)=c*finiteSum n f := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n (fun i=>c*f i),finiteSum_succ n f,ih,Int.mul_add]

theorem finiteSum_mono (n : Nat) (f g : Nat→Int) (h : ∀ j<n, f j≤g j) :
    finiteSum n f≤finiteSum n g := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n f,finiteSum_succ n g]
    exact Int.add_le_add (ih (fun j hj=> h j (by omega))) (h n (by omega))

theorem finiteSum_blocks (k w : Nat) (f : Nat→Int) :
    finiteSum (k*w) f=finiteSum k (fun i=>finiteSum w (fun j=>f (i*w+j))) := by
  induction k with
  | zero => simp [finiteSum]
  | succ k ih =>
    change finiteSum ((k+1)*w) f=finiteSum (k+1) (fun i=>finiteSum w (fun j=>f (i*w+j)))
    rw [Nat.add_mul,Nat.one_mul,finiteSum_add,finiteSum_succ,ih]

theorem finiteSum_shift (k : Nat) (f : Nat→Int) :
    finiteSum k f+f k=f 0+finiteSum k (fun i=>f (i+1)) := by
  induction k with
  | zero => simp [finiteSum]
  | succ k ih =>
    rw [finiteSum_succ k f,finiteSum_succ k (fun i=>f (i+1))]
    omega

/-- Compare a decreasing sequence's left grid sum to its midpoint refined
    sum, without integrals or divisions and with the exact endpoint debt. -/
theorem midpoint_domination (k w : Nat) (f : Nat→Int)
    (anti : ∀ i j, i≤j → f j≤f i) :
    (w:Int)*finiteSum k (fun i=>f (i*(2*w))) ≤
      finiteSum (k*w) (fun j=>f (2*j+1)) +
        (w:Int)*(f 0-f (k*(2*w))) := by
  let left := fun i : Nat=>f (i*(2*w))
  let right := fun i : Nat=>f ((i+1)*(2*w))
  let mid := fun j : Nat=>f (2*j+1)
  have per (i : Nat) : (w:Int)*right i≤finiteSum w (fun j=>mid (i*w+j)) := by
    rw [←finiteSum_const w (right i)]
    apply finiteSum_mono
    intro j hj
    change f ((i+1)*(2*w))≤f (2*(i*w+j)+1)
    apply anti
    have e : (i+1)*(2*w)=2*(i*w)+2*w := by grind only
    rw [e]
    omega
  have whole := finiteSum_mono k _ _ (fun i _=>per i)
  have lower : (w:Int)*finiteSum k right≤finiteSum (k*w) mid := by
    rw [←finiteSum_scale,finiteSum_blocks]
    exact whole
  have tt : finiteSum k left+f (k*(2*w))=f 0+finiteSum k right := by
    simpa only [left,right,Nat.zero_mul] using finiteSum_shift k left
  have debt := congrArg (fun x : Int => (w:Int)*x) tt
  simp only [Int.mul_add] at debt
  change (w:Int)*finiteSum k left≤finiteSum (k*w) mid+(w:Int)*(f 0-f (k*(2*w)))
  rw [Int.mul_sub]
  omega

#print axioms finiteSum_add
#print axioms finiteSum_blocks
#print axioms finiteSum_shift
#print axioms midpoint_domination

def lerp (w : Nat) (B : Nat→Int) (x : Nat) : Int :=
  ((w:Int)-(↑(x%w : Nat):Int))*B (x/w)+(↑(x%w : Nat):Int)*B (x/w+1)

theorem lerp_block (w : Nat) (hw : 0<w) (B : Nat→Int) (j t : Nat) (ht : t<w) :
    lerp w B (w*j+t)=((w:Int)-(t:Int))*B j+(t:Int)*B (j+1) := by
  unfold lerp
  rw [Nat.mul_add_div hw,Nat.mul_add_mod,Nat.div_eq_of_lt ht,Nat.mod_eq_of_lt ht,Nat.add_zero]

private theorem lerp_bounds (w : Nat) (hw : 0<w) (B : Nat→Int)
    (anti : ∀ a b, a≤b→B b≤B a) (x : Nat) :
    (w:Int)*B (x/w+1)≤lerp w B x ∧ lerp w B x≤(w:Int)*B (x/w) := by
  let R : Int := ↑(x%w)
  let H := B (x/w)
  let L := B (x/w+1)
  have u : x%w<w := Nat.mod_lt x hw
  have hL : L≤H := anti _ _ (by omega)
  have R0 : 0≤R := by dsimp only [R]; omega
  have Rw : 0≤(w:Int)-R := by dsimp only [R]; omega
  have u1 := Int.mul_nonneg R0 (show 0≤H-L by omega)
  have u2 := Int.mul_nonneg Rw (show 0≤H-L by omega)
  change (w:Int)*L≤((w:Int)-R)*H+R*L ∧ ((w:Int)-R)*H+R*L≤(w:Int)*H
  have e1 : ((w:Int)-R)*H+R*L=(w:Int)*L+((w:Int)-R)*(H-L) := by grind only
  have e2 : ((w:Int)-R)*H+R*L=(w:Int)*H-R*(H-L) := by grind only
  constructor <;> omega

theorem lerp_antitone (w : Nat) (hw : 0<w) (B : Nat→Int)
    (anti : ∀ a b, a≤b→B b≤B a) : ∀ x y, x≤y→lerp w B y≤lerp w B x := by
  intro x y xy
  have d := Nat.div_le_div_right (c:=w) xy
  by_cases h : x/w=y/w
  · have hx := Nat.div_add_mod x w
    have hy := Nat.div_add_mod y w
    rw [h] at hx
    have v : (↑(x%w : Nat):Int)≤(↑(y%w : Nat):Int) := by omega
    let H := B (y/w)
    let L := B (y/w+1)
    have hh : L≤H := anti _ _ (by omega)
    have diff : 0≤H-L := by omega
    have u := Int.mul_nonneg (show 0≤(↑(y%w : Nat):Int)-(↑(x%w : Nat):Int) by omega) diff
    unfold lerp
    rw [h]
    change ((w:Int)-(↑(y%w : Nat):Int))*H+(↑(y%w : Nat):Int)*L≤
      ((w:Int)-(↑(x%w : Nat):Int))*H+(↑(x%w : Nat):Int)*L
    have e :
        ((w:Int)-(↑(x%w : Nat):Int))*H+(↑(x%w : Nat):Int)*L =
        ((w:Int)-(↑(y%w : Nat):Int))*H+(↑(y%w : Nat):Int)*L+
        ((↑(y%w : Nat):Int)-(↑(x%w : Nat):Int))*(H-L) := by grind only
    omega
  · have hs : x/w+1≤y/w := by omega
    have bits := Int.mul_le_mul_of_nonneg_left (anti _ _ hs) (show (0:Int)≤w by omega)
    exact Int.le_trans (lerp_bounds w hw B anti y).2 (Int.le_trans bits (lerp_bounds w hw B anti x).1)

theorem finiteSum_congr (n : Nat) (f g : Nat→Int) (h : ∀ j<n, f j=g j) :
    finiteSum n f=finiteSum n g := by
  apply Int.le_antisymm
  · exact finiteSum_mono n f g (fun i hi=>(by have eq := h i hi; omega))
  · exact finiteSum_mono n g f (fun i hi=>(by have eq := h i hi; omega))

theorem finiteSum_affine (n : Nat) (f : Nat→Int) (a b : Int) :
    finiteSum n (fun j=>a+b*f j)=(n:Int)*a+b*finiteSum n f := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n (fun j=>a+b*f j),ih,finiteSum_succ n f,Int.natCast_succ]
    grind only

theorem finiteSum_odd (n : Nat) :
    finiteSum n (fun j=>2*(j:Int)+1)=(n:Int)*(n:Int) := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n (fun j=>2*(j:Int)+1),ih,Int.natCast_succ]
    grind only

theorem lerp_midpoint_block (k : Nat) (hk : 0<k) (B : Nat→Int) (i : Nat) :
    finiteSum k (fun j=>lerp (2*k) B (2*(i*k+j)+1)) =
      (k:Int)*(k:Int)*(B i+B (i+1)) := by
  let A := (2*(k:Int))*B i
  let D := B (i+1)-B i
  have Hk : 0<2*k := by omega
  have c2 : ((2:Nat):Int)=2 := by decide
  have atj (j : Nat) (hj : j<k) :
      lerp (2*k) B (2*(i*k+j)+1)=A+D*(2*(j:Int)+1) := by
    have e : 2*(i*k+j)+1=(2*k)*i+(2*j+1) := by grind only
    rw [e,lerp_block (2*k) Hk B i (2*j+1) (by omega)]
    simp only [Int.natCast_mul,Int.natCast_add_one,c2]
    unfold A D
    grind only
  rw [finiteSum_congr _ _ _ atj,finiteSum_affine,finiteSum_odd]
  unfold A D
  grind only

theorem lerp_midpoint_mass (k count : Nat) (hk : 0<k) (B : Nat→Int) :
    finiteSum (count*k) (fun j=>lerp (2*k) B (2*j+1)) =
      (k:Int)*(k:Int)*finiteSum count (fun i=>B i+B (i+1)) := by
  rw [finiteSum_blocks,←finiteSum_scale]
  apply finiteSum_congr
  intro i hi
  exact lerp_midpoint_block k hk B i

theorem lerp_row_budget (k count : Nat) (hk : 0<k) (B : Nat→Int)
    (anti : ∀ a b, a≤b→B b≤B a) :
    (count:Int)*finiteSum k (fun i=>lerp (2*k) B (i*(2*count))) ≤
      (k:Int)*(k:Int)*finiteSum count (fun i=>B i+B (i+1))+
        (count:Int)*((2*(k:Int))*B 0-(2*(k:Int))*B count) := by
  let f := lerp (2*k) B
  have ww : 0<2*k := by omega
  have bridge := midpoint_domination k count f (lerp_antitone (2*k) ww B anti)
  have e1 : k*(2*count)=(2*k)*count+0 := by grind only
  have e0 : (0:Nat)=(2*k)*0+0 := by simp
  have head : f 0=(2*(k:Int))*B 0 := by
    change lerp (2*k) B 0=_
    conv => lhs; rw [e0,lerp_block (2*k) ww B 0 0 ww]
    have c2 : ((2:Nat):Int)=2 := by decide
    simp [Int.natCast_mul,c2]
  have tail : f (k*(2*count))=(2*(k:Int))*B count := by
    change lerp (2*k) B (k*(2*count))=_
    rw [e1,lerp_block (2*k) ww B count 0 ww]
    have c2 : ((2:Nat):Int)=2 := by decide
    simp [Int.natCast_mul,c2]
  have bb : finiteSum (k*count) (fun j=>f (2*j+1))=
      (k:Int)*(k:Int)*finiteSum count (fun i=>B i+B (i+1)) := by
    rw [Nat.mul_comm k count]
    exact lerp_midpoint_mass k count hk B
  rwa [bb,head,tail] at bridge

#print axioms lerp_block
#print axioms lerp_antitone
#print axioms finiteSum_odd
#print axioms lerp_midpoint_block
#print axioms lerp_midpoint_mass
#print axioms lerp_row_budget

end Cubic645DiscreteRow

namespace Cubic645TangentTable

open Cubic645DiscreteRow

def rowData (r : Fin 3) : List Int :=
  if r.val=0 then [111705,-225433,-504057,-749287,-970637,-1173182,-1360285,-1534197,-1696576,-1848751,-1991685]
  else if r.val=1 then [1005340,843204,696584,562667,439606,326078,220956,123422,32894,-51320,-129523]
  else [2792609,2727030,2667924,2614688,2566921,2524165,2486188,2452606,2423227,2397839,2376174]

def node (r : Fin 3) (i : Fin 11) : Int := (rowData r).getD i.val 0

def table (r : Fin 3) (i : Nat) : Int :=
  node r ⟨min i 10, by have z := Nat.min_le_right i 10; omega⟩

theorem node_antitone : ∀ (r : Fin 3) (i j : Fin 11), i.val≤j.val→node r j≤node r i := by
  decide +kernel

theorem table_antitone (r : Fin 3) : ∀ i j, i≤j→table r j≤table r i := by
  intro i j h
  unfold table
  apply node_antitone
  exact Nat.le_min_of_le_of_le
    (Nat.le_trans (Nat.min_le_left i 10) h) (Nat.min_le_right i 10)

def trapezoidNum (r : Fin 3) : Int :=
  finiteSum 10 (fun i=>table r i+table r (i+1))

def endpointDelta (r : Fin 3) : Int := table r 0-table r 10

def rowTotal (r : Fin 3) (k : Nat) : Int :=
  finiteSum k (fun i=>lerp (2*k) (table r) (20*i))

theorem table_totals :
    trapezoidNum 0+trapezoidNum 1+trapezoidNum 2=36149168 ∧
    endpointDelta 0+endpointDelta 1+endpointDelta 2=3654688 := by
  decide +kernel

theorem per_row_budget (r : Fin 3) (k : Nat) (hk : 0<k) :
    10*rowTotal r k ≤ (k:Int)*(k:Int)*trapezoidNum r+20*(k:Int)*endpointDelta r := by
  have h := lerp_row_budget k 10 hk (table r) (table_antitone r)
  have e : (10:Nat)=(10:Nat) := rfl
  have ten : ((10:Nat):Int)=10 := by decide
  simp only [ten] at h
  have sEq : finiteSum k (fun i=>lerp (2*k) (table r) (i*(2*10)))=rowTotal r k := by
    apply finiteSum_congr
    intro i hi
    congr 1
    omega
  rw [sEq] at h
  have num : finiteSum 10 (fun i=>table r i+table r (i+1))=trapezoidNum r := rfl
  rw [num] at h
  have debt : (10:Int)*((2*(k:Int))*table r 0-(2*(k:Int))*table r 10)=
    20*(k:Int)*endpointDelta r := by
    unfold endpointDelta
    grind only
  rwa [debt] at h

theorem certified_645_row_budget (k : Nat) (hk : 9851<k) :
    rowTotal 0 k+rowTotal 1 k+rowTotal 2 k <3615660*(k:Int)*(k:Int) := by
  let K : Int := k
  let a := rowTotal 0 k
  let b := rowTotal 1 k
  let c := rowTotal 2 k
  have positive : 0<K := by dsimp only [K]; omega
  have a0 := per_row_budget 0 k (by omega)
  have a1 := per_row_budget 1 k (by omega)
  have a2 := per_row_budget 2 k (by omega)
  have total := Int.add_le_add (Int.add_le_add a0 a1) a2
  have lhs : 10*a+10*b+10*c=10*(a+b+c) := by grind only
  have rhs :
      (K*K*trapezoidNum 0+20*K*endpointDelta 0)+
        (K*K*trapezoidNum 1+20*K*endpointDelta 1)+
        (K*K*trapezoidNum 2+20*K*endpointDelta 2)=
      K*K*(trapezoidNum 0+trapezoidNum 1+trapezoidNum 2)+
        20*K*(endpointDelta 0+endpointDelta 1+endpointDelta 2) := by grind only
  change 10*a+10*b+10*c ≤
      (K*K*trapezoidNum 0+20*K*endpointDelta 0)+
        (K*K*trapezoidNum 1+20*K*endpointDelta 1)+
        (K*K*trapezoidNum 2+20*K*endpointDelta 2) at total
  rw [lhs,rhs,table_totals.1,table_totals.2] at total
  have steep : 0<7432*K-20*3654688 := by dsimp only [K]; omega
  have extra := Int.mul_pos positive steep
  have comp :
      K*K*36149168+20*K*3654688+K*(7432*K-20*3654688)=10*(3615660*K*K) := by grind only
  change a+b+c<3615660*K*K
  omega

#print axioms node_antitone
#print axioms table_antitone
#print axioms table_totals
#print axioms per_row_budget
#print axioms certified_645_row_budget

end Cubic645TangentTable

namespace Cubic645TangentNumerics

open Cubic645TangentTable

def vData (r : Fin 3) : List Nat :=
  if r.val=0 then [135,218,269,309,344,374,402,428,452,475,496]
  else if r.val=1 then [406,446,480,511,539,564,588,611,632,653,672]
  else [676,702,725,748,769,790,809,828,846,863,880]

def aData (r : Fin 3) : List Nat :=
  if r.val=0 then [2002480500,1523260216,1313043899,1174414002,1067113621,983499481,911303190,848632083,794073099,744440474,701179352]
  else if r.val=1 then [901402119,807436326,733969175,671385688,618039708,572701027,531028331,492658319,458865884,426178149,397496938]
  else [391562202,353821874,321583624,290352301,262664309,235722333,211956361,188742124,167235919,147340587,127833371]

def vNum (r : Fin 3) (j : Fin 11) : Nat := (vData r).getD j.val 0

def aNum (r : Fin 3) (j : Fin 11) : Nat := (aData r).getD j.val 0

def fact : Nat→Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def tDen : Nat := 8000000000

def expDen : Nat := tDen^14*(fact 14*14)

def expNum (a : Nat) : Nat :=
  ((List.range 14).map (fun i=>a^i*tDen^(14-i)*(fact 14*14/fact i))).sum + 15*a^14

theorem factorial_clears_term : ∀ i : Fin 14,
    fact i.val*(fact 14*14/fact i.val)=fact 14*14 := by
  decide +kernel

theorem node_positive : ∀ (r : Fin 3) (j : Fin 11),
    0<aNum r j ∧ aNum r j<tDen ∧ 0<vNum r j ∧ vNum r j≤1000 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
theorem node_exp_caps : ∀ (r : Fin 3) (j : Fin 11),
    vNum r j * expNum (aNum r j)^8 < 1000*expDen^8 := by
  decide +kernel

def tangentShift (r : Fin 3) (j : Fin 11) : Nat :=
  1579*(2*r.val+1)*vNum r j + 200000*j.val

def tangentNumeratorLeft (r : Fin 3) (j : Fin 11) : Int :=
  -(j.val:Int)*((aNum r j:Int)+1000000000)*558*1000000*(vNum r j:Int)^2+
    25*(tangentShift r j:Int)^2*5000000000

def tangentNumeratorRight (r : Fin 3) (j : Fin 11) : Int :=
  node r j * 5000000000*558*(vNum r j:Int)^2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2200000 in
theorem node_tangent_caps : ∀ (r : Fin 3) (j : Fin 11),
  tangentNumeratorLeft r j<tangentNumeratorRight r j := by
  decide +kernel

#print axioms factorial_clears_term
#print axioms node_positive
#print axioms node_exp_caps
#print axioms node_tangent_caps

end Cubic645TangentNumerics

namespace Cubic645EndpointNumerics

open Cubic645TangentNumerics

def rNum : Nat := 53*6469+8*1000
def rDen : Nat := 8*6469
def sNum : Nat := 573*12045+6*5000
def sDen : Nat := 5000*12045
def wNum : Nat := 53*sDen*6469+8*sNum*1000
def wDen : Nat := 8*sDen*6469
def shapeNum : Nat := rNum*sNum*7909
def shapeDen : Nat := rDen*sDen*1000*6

theorem exact_645_root_and_shape_constants :
    3*645^2*200 < 601*(645^2-645-1) ∧
    12045*601*5 < 645*(9*6469-2101) ∧
    9851*7909 ≤ 12045*6469 ∧
    42*8000 < 53*6469 ∧
    6*8*5000*1000 < 53*573*7909 ∧
    rNum < 7*rDen ∧ sNum<sDen ∧
    6*7909*1000 < (7909-6000)*12045*6469 ∧
    shapeDen<shapeNum ∧ 2304*shapeNum<2375*shapeDen := by
  decide +kernel

theorem exact_645_joint_and_error_constants :
    129*601*7909*wNum*500 < 1579*10*200*1000*wDen*645 ∧
    35*247<20*500 ∧
    103*6*255728*500 < 3951*200*100000 ∧
    67*7909 < 7*10*12045 ∧
    5451*50 < 79*6469 := by
  decide +kernel

theorem exact_645_log_lower_certs :
    expNum 6469000000^8 < 645*expDen^8 ∧
    10*expNum 2557000000^8 < 129*expDen^8 :=
  by decide +kernel

def expLowerDen (d n : Nat) : Nat := d^n*fact n

def expLowerNum (a d n : Nat) : Nat :=
  ((List.range (n+1)).map (fun i=>a^i*d^(n-i)*(fact n/fact i))).sum

theorem lower_factorial_clears : ∀ i : Fin 26,
    fact i.val*(fact 25/fact i.val)=fact 25 :=
  by decide +kernel

theorem exact_645_log_upper_certs :
    2*expLowerDen 10 25 < expLowerNum 7 10 25 ∧
    10370*expLowerDen 100 25 < expLowerNum 925 100 25 ∧
    62220*expLowerDen 100 25 < expLowerNum 1105 100 25 ∧
    12045*expLowerDen 50000 25 < expLowerNum 498113 50000 25 ∧
    6469*expLowerDen 1 25 < 1000*expLowerNum 2 1 25 ∧
    20*expLowerDen 1 25 < expLowerNum 3 1 25 ∧
    129*expLowerDen 100000 25 < 10*expLowerNum 255728 100000 25 ∧
    7909*wNum*expLowerDen 1000 25 < 2000*wDen*expLowerNum 3269 1000 25 :=
  by decide +kernel

theorem exact_645_endpoint_budget :
    279*shapeNum*22*1000000 < 2004278*50*shapeDen*63 ∧
    8*247*7909*sNum*1000000 < 3597550*500*1000*sDen ∧
    975*1000000 < 990*100*9851 ∧
    (221*3*9851+10)*1000000 < 2244*30*9851^2 ∧
    602610+2004278+3597550+4769990+2244 < 10976700 ∧
    10976700*40 < 439223561 ∧
    439223561-10976700*40 = 155561 :=
  by decide +kernel

#print axioms exact_645_root_and_shape_constants
#print axioms exact_645_joint_and_error_constants
#print axioms exact_645_log_lower_certs
#print axioms lower_factorial_clears
#print axioms exact_645_log_upper_certs
#print axioms exact_645_endpoint_budget

end Cubic645EndpointNumerics


namespace Cubic645ActualRowBudget

open Cubic645DiscreteRow Cubic645TangentTable

def phaseClass (j : Nat) : Fin 3 :=
  if j=0∨j=5 then 2 else if j=1∨j=4 then 1 else 0

theorem phase_magnitude_exact :
    ∀ j : Fin 6, (2*(j.val:Int)-5).natAbs=2*(phaseClass j.val).val+1 := by
  decide +kernel

private theorem fin_range_values (n : Nat) :
    (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map,List.getElem_finRange,List.getElem_range] <;> rfl

private theorem fsum_add (n : Nat) (f g : Nat→Int) :
    finiteSum n (fun i=>f i+g i)=finiteSum n f+finiteSum n g := by
  induction n with
  | zero => simp [finiteSum]
  | succ n ih =>
    rw [finiteSum_succ n (fun i=>f i+g i),finiteSum_succ n f,finiteSum_succ n g,ih]
    omega

private def term (K k j : Nat) : Int :=
  lerp (2*K) (table (phaseClass j)) (20*k)

private theorem one_block (K n : Nat) :
    finiteSum 6 (fun j=>term K ((n*6+j)/6) ((n*6+j)%6)) =
      2*(term K n 2+term K n 1+term K n 0) := by
  have e := finiteSum_congr 6 (fun j=>term K ((n*6+j)/6) ((n*6+j)%6)) (term K n)
    (by intro j hj
        have d : (n*6+j)/6=n := by omega
        have m : (n*6+j)%6=j := by omega
        rw [d,m])
  rw [e,finiteSum,show List.range 6=[0,1,2,3,4,5] by decide]
  simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
  have p0 : phaseClass 0=2 := by decide
  have p1 : phaseClass 1=1 := by decide
  have p2 : phaseClass 2=0 := by decide
  have p3 : phaseClass 3=0 := by decide
  have p4 : phaseClass 4=1 := by decide
  have p5 : phaseClass 5=2 := by decide
  simp only [term,p0,p1,p2,p3,p4,p5]
  omega

theorem actual_row_total_identity (K : Nat) :
    ((List.finRange (K*6)).map (fun i=>
      lerp (2*K) (table (phaseClass (i.val%6))) (20*(i.val/6)))).sum =
      2*(rowTotal 0 K+rowTotal 1 K+rowTotal 2 K) := by
  have h := congrArg (fun xs : List Nat=>(xs.map (fun x=>term K (x/6) (x%6))).sum)
    (fin_range_values (K*6))
  simp only [List.map_map,Function.comp_def] at h
  change ((List.finRange (K*6)).map (fun i=>term K (i.val/6) (i.val%6))).sum=
    finiteSum (K*6) (fun x=>term K (x/6) (x%6)) at h
  rw [finiteSum_blocks] at h
  have sub := finiteSum_congr K _ _ (fun n _=>one_block K n)
  rw [sub,finiteSum_scale,fsum_add,fsum_add] at h
  change _=2*(rowTotal 0 K+rowTotal 1 K+rowTotal 2 K) at h
  exact h

theorem actual_row_total_strict (K : Nat) (hK : 9851<K) :
    ((List.finRange (K*6)).map (fun i=>
      lerp (2*K) (table (phaseClass (i.val%6))) (20*(i.val/6)))).sum <
      7231320*(K:Int)*(K:Int) := by
  rw [actual_row_total_identity]
  have h := certified_645_row_budget K hK
  have e : (7231320:Int)*(K:Int)*(K:Int)=2*(3615660*(K:Int)*(K:Int)) := by grind only
  rw [e]
  omega

#print axioms phase_magnitude_exact
#print axioms actual_row_total_identity
#print axioms actual_row_total_strict

end Cubic645ActualRowBudget
