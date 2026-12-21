import Std

namespace SevenTriangleFree

def L := List.range 7
def sublistsOf : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, a::l => (sublistsOf k l).map (fun xs => a::xs) ++ sublistsOf (k+1) l
def pairs := (sublistsOf 2 L).map fun p => (p.headD 0, p.getLastD 0)
def eps (i j : Nat) : Nat :=
  let a:= min i j
  let b:= max i j
  -- number of lexicographic pairs with first entry below a
  a*(13-a)/2 + b-a-1
def on (m i j : Nat) : Bool := (m &&& (2^eps i j)) != 0
def nt (b : Bool) : Nat := if b then 1 else 0
def pairOn (m : Nat) : List (Nat × Nat) := pairs.filter fun (i,j) => on m i j
def dis (a b : Nat × Nat) : Bool :=
  !(a.1==b.1 || a.1==b.2 || a.2==b.1 || a.2==b.2)
def other (s : List Nat) : List Nat := L.filter fun i => !s.contains i
def edgesInside (es : List (Nat × Nat)) (s : List Nat) : Nat :=
  (es.filter (fun (i,j) => s.contains i && s.contains j)).length
def insideDegree (es : List (Nat × Nat)) (s : List Nat) (v : Nat) : Nat :=
  (es.filter (fun (i,j) => (i==v && s.contains j) || (j==v && s.contains i))).length
def precedes (a b : Nat × Nat) : Bool := eps a.1 a.2 < eps b.1 b.2
def m2 (es : List (Nat × Nat)) : Nat :=
  ((es.flatMap fun a => es.filter fun b => precedes a b && dis a b)).length
def m3 (es : List (Nat × Nat)) : Nat :=
  (es.flatMap fun a => es.flatMap fun b =>
    if precedes a b && dis a b then es.filter fun c => precedes b c && dis a c && dis b c else []).length
def clear (es : List (Nat × Nat)) (k : Nat) : Nat :=
  ((sublistsOf k L).filter fun s => es.all fun (i,j) => s.contains i || s.contains j).length
def triples (es : List (Nat × Nat)) := (sublistsOf 3 L).filter fun s => edgesInside es s == 2
def g4w (es : List (Nat × Nat)) (s : List Nat) : Nat :=
  let e:=edgesInside es s
  if e==3 then 1 else if e==4 then 3 else 0
def pairFlag (es : List (Nat × Nat)) : Int :=
  (es.map fun (u,v) =>
    let a := insideDegree es (other [u,v]) u
    let b := insideDegree es (other [u,v]) v
    (2*a*(a-1) : Nat) + (2*b*(b-1) : Nat) - (a : Int) - (b : Int)).sum
def outsideFlag (es : List (Nat × Nat)) : Int :=
  ((sublistsOf 5 L).map fun s =>
    if edgesInside es s==3 && s.all (fun v => 0<insideDegree es s v)
    then 4*(edgesInside es (other s) : Int)-2 else 0).sum
def check (m : Nat) : Bool :=
  let es:=pairOn m
  let ts:=triples es
  let qs:=sublistsOf 4 L
  let B:=(ts.map fun s => ((s.filter fun v => insideDegree es s v==1).map
    fun v => insideDegree es (other s) v).sum).sum
  let R5:=(ts.map fun s => edgesInside es (other s)).sum
  let G4:=(qs.map (g4w es)).sum
  let J24:=(qs.map fun s => g4w es s * edgesInside es (other s)).sum
  let score:Int:=8*(clear es 1 : Int)-(clear es 2 : Int)
  let cert : Int:=688800-590400*(es.length : Int)+413280*(m2 es : Int)-
    157440*(m3 es : Int)+376134*(ts.length : Int)-28224*(G4 : Int)+10752*(J24 : Int)-
    227272*(R5 : Int)-88616*(B : Int)-11993*pairFlag es-6074*outsideFlag es
  decide (19680*score≥cert)

def representatives : List Nat := [0,1,3,7,15,31,63,68,69,76,77,92,93,124,125,198,202,206,216,217,218,222,248,249,250,254,462,470,478,498,502,510,990,1006,1022,2046,2320,2321,2323,2352,2353,2355,2380,2388,2389,2396,2416,2417,2420,2421,2428,2840,2842,2856,2858,2872,2874,2906,2908,2922,2924,2936,2938,2940,3896,3898,3962,3964,6576,6577,6579,6808,6812,6820,6824,6825,6828,6840,6844,7068,7084,7088,7090,7092,7100,7740,7804,7860,7864,7868,8124,15260,15276,15292,15796,15804,16316,32700,42096,42100,42218,42232,44336,44340,44404,44856,61112]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem finiteCertificate : representatives.length=107 ∧ representatives.all check=true :=
  by decide +kernel

def c : Rat := 9171/820
def alpha : Rat := 31/80-c/32
def beta : Rat := 25/96-c/128
def gamma : Rat := c/256
def a2 : Rat := 101/640-beta
def a3 : Rat := 13/3840-1/32+gamma

theorem pLowerFormula (U D p : Rat)
    (h : p ≥ ((11/10)*(7-U/2)^2-(28-4*U+D))/2) :
    p-14 ≥ -21/20-(37/20)*U+(11/80)*U^2-D/2 := by grind

theorem deficitAssembly (u D H dp : Rat) :
    (30/8)*u-15*((9*u/4-u^2/8+D/2-H/2)/16) -
      8*((-u*dp/2+(19/2)*u-(5/4)*u^2+u^3/24-(5/3)*D)/64)
      -c*(2*u-D/2)/64 =
      (29/64-c/32)*u+(35/128)*u^2-(25/96-c/128)*D+
      (15/32)*H+u*dp/16-u^3/192 := by unfold c; grind

theorem positiveDiscriminant : 0 < 4*alpha*a3-a2^2 ∧ 0 < a3 :=
  by decide +kernel

theorem slopeSign : 0 ≤ beta-(14/9)*(2*gamma-1/32) ∧ 0 ≤ 2*gamma-1/32 :=
  by decide +kernel

theorem reductionIdentity (u r : Rat) :
    (alpha*u+(101/640)*u^2-beta*r*u^2+
      u^3*(13/3840-r/32+gamma*r^2))-
      u*(alpha+a2*u+a3*u^2) =
    (1-r)*u^2*(beta+u*(1/32-gamma*(1+r))) := by
  unfold a2 a3
  grind

theorem layerBound (s u : Rat) (h : s=2-u) :
    (3/2)*s-s^2/4=2-u/2-u^2/4 := by grind

#print axioms finiteCertificate
#print axioms pLowerFormula
#print axioms deficitAssembly
#print axioms positiveDiscriminant
#print axioms slopeSign
#print axioms reductionIdentity
#print axioms layerBound

end SevenTriangleFree
