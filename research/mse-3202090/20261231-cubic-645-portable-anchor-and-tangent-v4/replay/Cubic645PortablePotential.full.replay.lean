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


namespace Cubic645SymbolicTangent

open Lean.Grind Std Cubic645TangentNumerics Cubic645TangentTable
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

def tangentHeight (r : Fin 3) (j : Fin 11) : E :=
  (-(j.val:E)*((aNum r j:E)+1000000000))*(5000000000:E)⁻¹+
    (25*(tangentShift r j:E)^2)*((558:E)*1000000*(vNum r j:E)^2)⁻¹

private theorem positive_nat {n : Nat} (h : 0<n) : (0:E)<(n:E) := by
  simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=E) 0 n h

private theorem cast_strict (a b : Int) (h : a<b) : (a:E)<(b:E) := by
  have p : 0<(b-a).toNat := by omega
  have e := positive_nat (E:=E) p
  rw [←Ring.intCast_natCast,Int.toNat_of_nonneg (by omega),Ring.intCast_sub] at e
  grind only

private theorem clear_two (x y a b : E) (a0 : a≠0) (b0 : b≠0) :
    (x*a⁻¹+y*b⁻¹)*(a*b)=x*b+y*a := by
  have ai := Field.inv_mul_cancel a0
  have bi := Field.inv_mul_cancel b0
  calc
    _ = x*b*(a⁻¹*a)+y*a*(b⁻¹*b) := by grind only
    _ = _ := by rw [ai,bi,Semiring.mul_one,Semiring.mul_one]

theorem tangent_height_certified (r : Fin 3) (j : Fin 11) :
    tangentHeight (E:=E) r j<(node r j:E)*(1000000:E)⁻¹ := by
  let A : E := 5000000000
  let B : E := 558*((vNum r j:E)^2)
  let H : E := 1000000
  let X : E := -(j.val:E)*((aNum r j:E)+1000000000)
  let Y : E := 25*(tangentShift r j:E)^2
  let Z : E := (node r j:E)
  have a0 : 0<A := by dsimp only [A]; grind only
  have h0 : 0<H := by dsimp only [H]; grind only
  have vp : (0:E)<(vNum r j:E) := positive_nat (node_positive r j).2.2.1
  have B0 : 0<B := by
    have p := OrderedRing.mul_pos vp vp
    have q := OrderedRing.mul_pos (show (0:E)<558 by grind only) p
    dsimp only [B]
    simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using q
  have HB0 := OrderedRing.mul_pos h0 B0
  have den : 0<A*(H*B) := OrderedRing.mul_pos a0 HB0
  have Hcancel := Field.inv_mul_cancel (Preorder.ne_of_gt h0)
  have hh : tangentHeight (E:=E) r j=X*A⁻¹+Y*(H*B)⁻¹ := by
    unfold tangentHeight
    have q : (558:E)*1000000*(vNum r j:E)^2=H*B := by dsimp only [H,B]; grind only
    rw [q]
  have lhs : tangentHeight (E:=E) r j*(A*(H*B))=(tangentNumeratorLeft r j:E) := by
    rw [hh,clear_two _ _ _ _ (Preorder.ne_of_gt a0) (Preorder.ne_of_gt HB0)]
    unfold tangentNumeratorLeft
    dsimp only [A,H,B,X,Y]
    simp only [Ring.intCast_add,Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_neg,Ring.intCast_ofNat,
      Semiring.natCast_eq_ofNat]
    grind only
  have rhs : (Z*H⁻¹)*(A*(H*B))=(tangentNumeratorRight r j:E) := by
    have q : (Z*H⁻¹)*(A*(H*B))=Z*A*B*(H⁻¹*H) := by grind only
    rw [q,Hcancel,Semiring.mul_one]
    unfold tangentNumeratorRight
    dsimp only [Z,A,B]
    simp only [Ring.intCast_mul,Ring.intCast_pow,Ring.intCast_ofNat,Semiring.natCast_eq_ofNat]
    grind only
  change tangentHeight (E:=E) r j<Z*H⁻¹
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right den).mp
  rw [lhs,rhs]
  exact cast_strict _ _ (node_tangent_caps r j)

#print axioms tangent_height_certified

end Cubic645SymbolicTangent


namespace Cubic645Barycentric

open Lean.Grind Std

attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

private theorem pos_nat {n : Nat} (h : 0<n) : (0:F)<(n:F) := by
  simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R:=F) 0 n h

def blockIndex (K k : Nat) : Nat := (20*k)/(2*K)
def blockRemain (K k : Nat) : Nat := (20*k)%(2*K)
def weight (K k : Nat) : F := (blockRemain K k:F)*((2*K:Nat):F)⁻¹
def scaledLerp (B : Nat→Int) (K k : Nat) : Int :=
  ((2*K:Nat):Int)*B (blockIndex K k) -
    (blockRemain K k:Int)*B (blockIndex K k) +
      (blockRemain K k:Int)*B (blockIndex K k+1)

theorem canonical_interp_indices (K k : Nat) (hk : k<K) :
    blockIndex K k<10 ∧ blockRemain K k<2*K := by
  have w0 : 0<2*K := by omega
  exact ⟨(Nat.div_lt_iff_lt_mul w0).mpr (by omega),Nat.mod_lt _ w0⟩

theorem canonical_interp_weight (K k : Nat) (hk : k<K) :
    (0:F)≤weight K k ∧ (weight K k:F)≤1 := by
  have w : (0:F)<((2*K:Nat):F) := pos_nat (by omega)
  have h := (canonical_interp_indices K k hk).2
  have b : (blockRemain K k:F)≤((2*K:Nat):F) :=
    OrderedRing.natCast_le_natCast_of_le (R:=F) _ _ (by omega)
  constructor
  · exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg
      (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr w))
  · unfold weight
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right w).mp
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt w),Semiring.mul_one,Semiring.one_mul]
    exact b

theorem grade_is_barycentric (K k : Nat) (hk : k<K) :
    (k:F)*(K:F)⁻¹=
      (1-weight K k)*((blockIndex K k:F)*(10:F)⁻¹) +
        weight K k*((((blockIndex K k+1:Nat):F))*(10:F)⁻¹) := by
  let W : F := ((2*K:Nat):F)
  let Q : F := (blockRemain K k:F)
  let J : F := (blockIndex K k:F)
  let Kf : F := (K:F)
  let kf : F := (k:F)
  let T : F := 10
  have K0p : (0:F)<Kf := pos_nat (by omega)
  have Wp : 0<W := pos_nat (by omega)
  have Tp : 0<T := by dsimp only [T]; grind only
  have Dp := OrderedRing.mul_pos Wp Tp
  have invK := Field.inv_mul_cancel (Preorder.ne_of_gt K0p)
  have invW := Field.inv_mul_cancel (Preorder.ne_of_gt Wp)
  have invT := Field.inv_mul_cancel (Preorder.ne_of_gt Tp)
  have hw : W=(2:F)*Kf := by
    change ((2*K:Nat):F)=(2:F)*(K:F)
    rw [Semiring.natCast_mul]
    simp only [Semiring.natCast_eq_ofNat]
  have D : Q+W*J=20*kf := by
    have h := congrArg (fun i : Nat=>(i:F)) (Nat.mod_add_div (20*k) (2*K))
    change (((blockRemain K k)+(2*K)*(blockIndex K k):Nat):F)=((20*k:Nat):F) at h
    dsimp only [Q,W,J,kf]
    rw [Semiring.natCast_mul]
    simp only [Semiring.natCast_add,Semiring.natCast_mul] at h
    simpa only [Semiring.natCast_eq_ofNat] using h
  have J1 : (((blockIndex K k+1:Nat):F))=J+1 := by
    simp only [Semiring.natCast_add,Semiring.natCast_one,J]
  rw [J1]
  change kf*Kf⁻¹=(1-Q*W⁻¹)*(J*T⁻¹)+(Q*W⁻¹)*((J+1)*T⁻¹)
  let L := kf*Kf⁻¹
  let R := (1-Q*W⁻¹)*(J*T⁻¹)+(Q*W⁻¹)*((J+1)*T⁻¹)
  change L=R
  have lhs : L*(W*T)=20*kf := by
    rw [hw]
    calc
      _ = ((2:F)*T)*kf*(Kf⁻¹*Kf) := by unfold L; grind only
      _ = _ := by rw [invK,Semiring.mul_one]; dsimp only [T]; grind only
  have rhs : R*(W*T)=20*kf := by
    calc
      _ = (W*J+Q*(W⁻¹*W))*(T⁻¹*T) := by unfold R; grind only
      _ = _ := by rw [invW,invT,Semiring.mul_one,Semiring.mul_one,Semiring.add_comm (W*J) Q,D]
  have M := lhs.trans rhs.symm
  exact IsPartialOrder.le_antisymm _ _
    ((Field.IsOrdered.mul_le_mul_iff_of_pos_right Dp).mp (by rw [M]; exact IsPreorder.le_refl _))
    ((Field.IsOrdered.mul_le_mul_iff_of_pos_right Dp).mp (by rw [M]; exact IsPreorder.le_refl _))

theorem scaled_lerp_barycentric (B : Nat→Int) (K k : Nat) (hk : k<K) :
    (scaledLerp B K k:F)*((2*K:Nat):F)⁻¹=
      (1-weight K k)*(B (blockIndex K k):F) +
        weight K k*(B (blockIndex K k+1):F) := by
  let W : F := ((2*K:Nat):F)
  let Q : F := (blockRemain K k:F)
  let b : F := (B (blockIndex K k):F)
  let c : F := (B (blockIndex K k+1):F)
  have Wp : 0<W := pos_nat (by omega)
  have i := Field.mul_inv_cancel (Preorder.ne_of_gt Wp)
  have h : (scaledLerp B K k:F)=W*b-Q*b+Q*c := by
    simp only [scaledLerp,Ring.intCast_add,Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_natCast,W,Q,b,c]
  rw [h]
  change (W*b-Q*b+Q*c)*W⁻¹=(1-Q*W⁻¹)*b+(Q*W⁻¹)*c
  calc
    _ = b*(W*W⁻¹)-Q*b*W⁻¹+Q*c*W⁻¹ := by grind only
    _ = _ := by rw [i,Semiring.mul_one]; grind only

theorem affine_monotone {θ a b A B : F}
    (θ0 : 0≤θ) (θ1 : θ≤1) (ha : a≤A) (hb : b≤B) :
    (1-θ)*a+θ*b≤(1-θ)*A+θ*B := by
  have o : 0≤1-θ := by grind only
  exact OrderedAdd.add_le_add (OrderedRing.mul_le_mul_of_nonneg_left ha o)
    (OrderedRing.mul_le_mul_of_nonneg_left hb θ0)

#print axioms canonical_interp_indices
#print axioms canonical_interp_weight
#print axioms grade_is_barycentric
#print axioms scaled_lerp_barycentric
#print axioms affine_monotone

end Cubic645Barycentric


namespace Cubic645PortablePotential

open Lean.Grind Std
open Cubic645TangentNumerics Cubic645TangentTable
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

variable {E : Type} [Field E] [LE E] [LT E] [LawfulOrderLT E] [IsLinearOrder E] [OrderedRing E]

structure LogLaws (ln : E→E) : Prop where
  multiply : ∀ a b,0<a→0<b→ln (a*b)=ln a+ln b
  sub_one_upper : ∀ a,0<a→ln a≤a-1

def phase (r : Fin 3) : E := (2*(r.val:E)+1)*(2:E)⁻¹
def dpoint (j : Fin 11) : E := (j.val:E)*(10:E)⁻¹
def vpoint (r : Fin 3) (j : Fin 11) : E := (vNum r j:E)*(1000:E)⁻¹
def Aco : E := (1579:E)*(500:E)⁻¹
def Cco : E := (279:E)*(50:E)⁻¹

def potential (ln : E→E) (d τ v : E) : E := 2*d*ln v+Aco*τ*v-Cco*v^2

private theorem pos_nat {n : Nat} (h : 0<n) : (0:E)<(n:E) := by
  simpa only [Semiring.natCast_zero] using
    OrderedRing.natCast_lt_natCast_of_lt (R:=E) 0 n h

private theorem nonneg_rat (n : Nat) (d : E) (hd : 0<d) :
    0≤(n:E)*d⁻¹ := OrderedRing.mul_nonneg OrderedRing.natCast_nonneg
      (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hd))

theorem node_anchor_positive (r : Fin 3) (j : Fin 11) : (0:E)<vpoint r j := by
  exact OrderedRing.mul_pos (pos_nat (node_positive r j).2.2.1)
    (Field.IsOrdered.inv_pos_iff.mpr (by grind only : (0:E)<1000))

theorem log_tangent (ln : E→E) (h : LogLaws ln) (u v : E) (up : 0<u) (vp : 0<v) :
    ln v≤ln u+v*u⁻¹-1 := by
  have zpos := OrderedRing.mul_pos vp (Field.IsOrdered.inv_pos_iff.mpr up)
  have m := h.multiply (v*u⁻¹) u zpos up
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt up),Semiring.mul_one] at m
  have b := h.sub_one_upper _ zpos
  grind only

theorem quadratic_vertex (B C v : E) (cp : 0<C) :
    B*v-C*v^2≤B^2*((4*C)⁻¹) := by
  let t := B-2*C*v
  let den := 4*C
  have denp : 0<den := OrderedRing.mul_pos (by grind only : (0:E)<4) cp
  have ic := Field.inv_mul_cancel (Preorder.ne_of_gt denp)
  have nonneg : 0≤t*t := by
    by_cases h : 0≤t
    · exact OrderedRing.mul_nonneg h h
    · have e : t<0 := by grind only
      exact Preorder.le_of_lt (OrderedRing.mul_pos_of_neg_of_neg e e)
  have h : B^2-(B*v-C*v^2)*den=t*t := by dsimp only [den,t]; grind only
  change B*v-C*v^2≤B^2*den⁻¹
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right denp).mp
  rw [Semiring.mul_assoc,ic,Semiring.mul_one]
  grind only

private theorem two_degree (j : Fin 11) : (2:E)*dpoint j=(j.val:E)*(5:E)⁻¹ := by
  have z := Field.mul_inv_cancel (by grind only : (2:E)≠0)
  have h : (10:E)=2*5 := by grind only
  unfold dpoint
  rw [h,Field.inv_mul]
  grind only

private theorem log_anchor_scaled (r : Fin 3) (j : Fin 11) :
    (2:E)*dpoint j*(-(aNum r j:E)*(1000000000:E)⁻¹-1)=
      (-(j.val:E)*((aNum r j:E)+1000000000))*(5000000000:E)⁻¹ := by
  have a := Field.mul_inv_cancel (by grind only : (1000000000:E)≠0)
  have h : -(aNum r j:E)*(1000000000:E)⁻¹-1=
      (-((aNum r j:E)+1000000000))*(1000000000:E)⁻¹ := by grind only
  rw [two_degree, h]
  have e : (5000000000:E)=(5:E)*1000000000 := by grind only
  rw [e,Field.inv_mul]
  grind only

private theorem slope_phase (r : Fin 3) : (Aco:E)*phase r=
    ((1579:E)*(2*(r.val:E)+1))*(1000:E)⁻¹ := by
  unfold Aco phase
  rw [show (1000:E)=(500:E)*2 by grind only,Field.inv_mul]
  grind only

private theorem slope_degree (r : Fin 3) (j : Fin 11) :
    (2:E)*dpoint j*(vpoint r j)⁻¹=(200*(j.val:E))*(vNum r j:E)⁻¹ := by
  rw [two_degree]
  unfold vpoint
  rw [Field.inv_mul,Field.inv_inv]
  have a := Field.inv_mul_cancel (by grind only : (5:E)≠0)
  have e : (1000:E)=(5:E)*200 := by grind only
  have k : (5:E)⁻¹*1000=200 := by
    rw [e,←Semiring.mul_assoc,a,Semiring.one_mul]
  grind only

private theorem slope_combined (r : Fin 3) (j : Fin 11) :
    (Aco:E)*phase r+2*dpoint j*(vpoint r j)⁻¹=
      (tangentShift r j:E)*(1000:E)⁻¹*(vNum r j:E)⁻¹ := by
  let R : E := r.val
  let J : E := j.val
  let V : E := vNum r j
  have vp : 0<V := pos_nat (node_positive r j).2.2.1
  have u := Field.mul_inv_cancel (Preorder.ne_of_gt vp)
  have a := Field.mul_inv_cancel (by grind only : (1000:E)≠0)
  have k : (200000:E)*(1000:E)⁻¹=200 := by grind only
  have S :
      (tangentShift r j:E)=(1579*(2*R+1))*V+200000*J := by
    unfold tangentShift
    simp only [Semiring.natCast_add,Semiring.natCast_mul,R,J,V]
    simp only [Semiring.natCast_eq_ofNat]
  rw [slope_phase,slope_degree,S]
  change ((1579:E)*(2*R+1))*(1000:E)⁻¹+(200*J)*V⁻¹=_
  grind only

private theorem double_quadratic_inverse : ((4:E)*Cco)⁻¹=(25:E)*(558:E)⁻¹ := by
  have a := Field.mul_inv_cancel (by grind only : (2:E)≠0)
  have h : (4:E)*Cco=(558:E)*(25:E)⁻¹ := by
    unfold Cco
    rw [show (50:E)=(2:E)*25 by grind only,Field.inv_mul]
    grind only
  rw [h,Field.inv_mul,Field.inv_inv,CommSemiring.mul_comm]

private theorem slope_square_scaled (r : Fin 3) (j : Fin 11) :
    ((Aco:E)*phase r+2*dpoint j*(vpoint r j)⁻¹)^2*((4:E)*Cco)⁻¹ =
      (25*(tangentShift r j:E)^2)*((558:E)*1000000*(vNum r j:E)^2)⁻¹ := by
  rw [slope_combined,double_quadratic_inverse]
  have h : (1000000:E)=(1000:E)*(1000:E) := by grind only
  rw [h,Field.inv_mul,Field.inv_mul,Field.inv_mul]
  simp only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,Field.inv_mul]
  grind only

theorem potential_at_node (ln : E→E) (h : LogLaws ln) (r : Fin 3) (j : Fin 11)
    (hl : ln (vpoint r j)≤ -(aNum r j:E)*(1000000000:E)⁻¹) (v : E) (vp : 0<v) :
    potential ln (dpoint j) (phase r) v≤(node r j:E)*(1000000:E)⁻¹ := by
  let d := dpoint (E:=E) j
  let τ := phase (E:=E) r
  let u := vpoint (E:=E) r j
  let w : E := -(aNum r j:E)*(1000000000:E)⁻¹
  let B : E := Aco*τ+2*d*u⁻¹
  have up := node_anchor_positive (E:=E) r j
  have dp : 0≤d := nonneg_rat _ _ (by grind only : (0:E)<10)
  have cpos : (0:E)<Cco := OrderedRing.mul_pos (by grind only)
    (Field.IsOrdered.inv_pos_iff.mpr (by grind only : (0:E)<50))
  have logb := log_tangent ln h u v up vp
  have lc : ln v≤w+v*u⁻¹-1 := by
    change ln u≤w at hl
    grind only
  have sc := OrderedRing.mul_le_mul_of_nonneg_left lc
    (OrderedRing.mul_nonneg (by grind only : (0:E)≤2) dp)
  have ma : 2*d*(w+v*u⁻¹-1)+(Aco:E)*τ*v-Cco*v^2=
      2*d*(w-1)+(B*v-Cco*v^2) := by dsimp only [B]; grind only
  have lt1 : potential ln d τ v≤2*d*(w-1)+(B*v-Cco*v^2) := by
    rw [←ma]
    unfold potential
    grind only
  refine le_of_lt ?_
  refine Preorder.lt_of_le_of_lt lt1 ?_
  refine Preorder.lt_of_le_of_lt
    (OrderedAdd.add_le_add (IsPreorder.le_refl _) (quadratic_vertex B Cco v cpos)) ?_
  have b :
      2*d*(w-1)+B^2*((4:E)*Cco)⁻¹=Cubic645SymbolicTangent.tangentHeight (E:=E) r j := by
    dsimp only [d,w,B,τ,u]
    rw [log_anchor_scaled,slope_square_scaled]
    rfl
  rw [b]
  exact Cubic645SymbolicTangent.tangent_height_certified r j

#print axioms log_tangent
#print axioms quadratic_vertex
#print axioms potential_at_node

end Cubic645PortablePotential
