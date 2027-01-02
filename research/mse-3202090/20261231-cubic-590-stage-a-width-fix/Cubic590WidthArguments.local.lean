import Init
namespace Cubic645TangentNumerics
def fact : Nat→Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def tDen : Nat := 8000000000

def expDen : Nat := tDen^14*(fact 14*14)

def expNum (a : Nat) : Nat :=
  ((List.range 14).map (fun i=>a^i*tDen^(14-i)*(fact 14*14/fact i))).sum + 15*a^14


end Cubic645TangentNumerics
namespace Cubic645EndpointNumerics
open Cubic645TangentNumerics
def expLowerDen (d n : Nat) : Nat := d^n*fact n

def expLowerNum (a d n : Nat) : Nat :=
  ((List.range (n+1)).map (fun i=>a^i*d^(n-i)*(fact n/fact i))).sum


end Cubic645EndpointNumerics

namespace Cubic590Numeric

open Cubic645TangentNumerics Cubic645EndpointNumerics

def seedData (r : Fin 3) : List Nat :=
 if r.val=0 then [1,2810,5463,7983,10387,12691,14906,17041,19105,21104,23044,24930,26767,28557,30305,32012,33683,35319,36922,38494,40037]
 else if r.val=1 then [1,9467,15509,20330,24463,28137,31479,34566,37447,40160,42730,45178,47521,49770,51936,54028,56052,58015,59922,61778,63586]
 else [53580,58044,61945,65454,68671,71657,74457,77101,79613,82011,84309,86518,88649,90709,92704,94641,96524,98357,100000,100000,100000]
def negLogData (r : Fin 3) : List Nat :=
 if r.val=0 then [0,3571985694,2907172088,2527855897,2264615153,2064277097,1903406361,1769547972,1655220097,1555707582,1467764746,1389098280,1318000392,1253268088,1193857462,1139059345,1088176918,1040749115,996362598,954667792,915366151]
 else if r.val=1 then [0,2357358110,1863749677,1593072550,1408008406,1268084741,1155849521,1062299638,982243578,912298702,850268928,794559935,743998459,697757785,655157986,615667747,578890346,544468580,512126461,481622863,452776857]
 else [623994313,543968834,478923283,423822572,375843193,333279331,294948400,260053927,227992781,198316793,170681557,144817693,120485425,97513597,75758556,55079392,35378495,16566461,0,0,0]
def upperData (r : Fin 3) : List Int :=
 if r.val=0 then [1,-455666,-775666,-1046068,-1285019,-1501061,-1699182,-1882643,-2053742,-2214181,-2365269,-2508042,-2643340,-2771855,-2894171,-3010782,-3122112,-3228532,-3330364,-3427895,-3521379]
 else if r.val=1 then [1,-318439,-526322,-698149,-847715,-981236,-1102246,-1213023,-1315154,-1409808,-1497879,-1580072,-1656961,-1729016,-1796634,-1860151,-1919859,-1976009,-2028822,-2078495,-2125202]
 else [554075,495833,444787,399719,359787,324370,292990,265266,240885,219588,201153,185392,172139,161250,152596,146062,141547,138957,138201,138201,138201]

def seed (r : Fin 3) (j : Fin 21) : Nat := (seedData r).getD j.val 0
def negLog (r : Fin 3) (j : Fin 21) : Nat := (negLogData r).getD j.val 0
def upper (r : Fin 3) (j : Fin 21) : Int := (upperData r).getD j.val 0

def A : Rat := 27591/10000
def ca : Rat := 69/20
def cb : Rat := 193/100
def seedQ (r : Fin 3) (j : Fin 21) : Rat := (seed r j:Rat)/100000
def dNode (j : Fin 21) : Rat := (j.val:Rat)/20
def logU (r : Fin 3) (j : Fin 21) : Rat := -(negLog r j:Rat)/1000000000
def nodeU (r : Fin 3) (j : Fin 21) : Rat := (upper r j:Rat)/1000000
def beta (r : Fin 3) (j : Fin 21) : Rat :=
  A*(r.val:Rat)-ca+2*dNode j/seedQ r j
def parabolicCap (B : Rat) : Rat :=
  if B≤0 then 0 else if B≤2*cb then B^2/(4*cb) else B-cb
def tangentCap (r : Fin 3) (j : Fin 21) : Rat :=
  2*dNode j*(logU r j-1)+parabolicCap (beta r j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem exact_exp_node_upper :
    ∀ (r : Fin 3) (j : Fin 21),
      0<seed r j ∧ seed r j≤100000 ∧ negLog r j≤tDen ∧
      seed r j * expNum (negLog r j)^8 ≤ 100000 * expDen^8 := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
theorem exact_all_tangent_caps :
    ∀ (r : Fin 3) (j : Fin 21), tangentCap r j≤nodeU r j := by
  decide +kernel

theorem exact_nodes_antitone :
    ∀ (r : Fin 3) (j : Fin 20), nodeU r j.succ ≤ nodeU r j.castSucc := by
  decide +kernel

def T : Rat := 590
def x0 : Rat := 159503/25000
def m0 : Rat := 10856
def K0 : Rat := 9546
def MR : Rat := 35
def c0 : Rat := 1451/200
def r0 : Rat := 53301/10000
def s0 : Rat := 1297/10000
def rho : Rat := 279/20
def mu : Rat := 11/20
def aStar : Rat := 906/125
def ell : Rat := 1503/500
def gp : Rat := 407/1000
def sigma : Rat := 719/800
def rPlus : Rat := r0+1/x0
def sPlus : Rat := s0+5/m0
def Q0 : Rat := rPlus*sPlus*c0/5
def wHalf : Rat := c0*(r0+sPlus/x0)/2
def D0 : Rat := (MR+1)/(3*(MR-1))
def E0 : Rat := MR/(2*(MR-1))+sPlus/(2*(MR-1))

theorem exact_root_shape_and_log_link :
    3/(1-1/T-1/T^2)<ell ∧
    1+1/(3*T^2)<1001/1000 ∧
    (1001/1000:Rat)/T^13<1/100 ∧
    T*(9*x0-2101/1000)/ell>m0 ∧
    r0*x0>MR-1 ∧ m0*x0/c0>K0 ∧ 5<r0*s0*c0 ∧
    5/c0+5/(m0*x0)<1 ∧ rPlus<6 ∧ sPlus<1 ∧
    1<Q0 ∧ Q0<200/193 ∧ 3/5-1/(5*Q0)<gp ∧
    sigma=1-(1-mu)^2/2 ∧ 1/3≤mu ∧ mu≤1 ∧
    rho*ell*c0*(r0+sPlus/x0)/T<A ∧
    5*gp*6<13 ∧ sPlus/(MR-1)<1/2 ∧
    mu*5*(263549/100000)<aStar ∧
    (1-aStar/c0)*m0>67/10 ∧ 4647/500<3*x0/2 ∧
    aStar+3+(2+3/2-67/10)*x0<0 := by
  decide +kernel

-- The already verified generic exp-upper proof instantiates these two comparisons.
theorem exact_log_lower_certs :
    expNum 6380120000 ^8 < 590*expDen^8 ∧
    20*expNum 2635470000 ^8 < 279*expDen^8 := by
  decide +kernel

-- Then the generic exp-lower proof instantiates these power-sum comparisons.
theorem exact_log_upper_certs :
    279*expLowerDen 100000 25 < 20*expLowerNum 263549 100000 25 ∧
    9546*expLowerDen 1000 25 < expLowerNum 9165 1000 25 ∧
    47730*expLowerDen 1000 25 < expLowerNum 10775 1000 25 ∧
    10856*expLowerDen 500 25 < expLowerNum 4647 500 25 ∧
    4*expLowerDen 1 25 < expLowerNum 2 1 25 ∧
    13*expLowerDen 1 25 < expLowerNum 3 1 25 := by
  decide +kernel

-- Exact reduced numerator/denominator of W/(2K) upper enclosure.
def wNum : Nat := 16803918336917821
def wDen : Nat := 865782284000000
theorem exact_log_w_upper_cert :
    wHalf=(wNum:Rat)/(wDen:Rat) ∧
    wNum*expLowerDen 5000 25 < wDen*expLowerNum 14829 5000 25 := by
  decide +kernel

def trapNum (r : Fin 3) : Int :=
  (upper r 0)+(upper r 20)+2*((((upperData r).drop 1).take 19).sum)
def rowUpper (r : Fin 3) : Rat :=
  (trapNum r:Rat)/40000000+((upper r 0:Rat)-(upper r 20:Rat))/(1000000*K0)
def mixedJ : Rat :=
  (rowUpper 0+2*rowUpper 1+2*rowUpper 2)/5+Q0*(ca*E0+cb*D0)
def budgetRhs : Rat :=
  2*(431/40)/K0+2/(5*K0^2)+14829/5000+3/2+(1833/200+1/2)/K0+
    mixedJ+8*gp*c0*sPlus
def budgetLhs : Rat := (sigma*5-1)*(263547/100000)

theorem exact_terminal_budget :
    budgetRhs<1841/200 ∧ 1841/200<(23019/2500:Rat) ∧ 23019/2500<budgetLhs := by
  decide +kernel









end Cubic590Numeric


namespace Cubic590WidthFixed
open Cubic645EndpointNumerics Cubic590Numeric
theorem exact_width_arguments (h : Nat→Nat→Nat→Nat→Prop)
    (transport : ∀ (a d num den : Nat),
      0<d→0<num→0<den→
      num*expLowerDen d 25 < den*expLowerNum a d 25→h a d num den) :
    h 14829 5000 Cubic590Numeric.wNum Cubic590Numeric.wDen := by
  have wp : 0<Cubic590Numeric.wNum := by decide +kernel
  have dp : 0<Cubic590Numeric.wDen := by decide +kernel
  exact transport 14829 5000 Cubic590Numeric.wNum Cubic590Numeric.wDen
    (by decide) wp dp Cubic590Numeric.exact_log_w_upper_cert.2
#print axioms exact_width_arguments
end Cubic590WidthFixed
