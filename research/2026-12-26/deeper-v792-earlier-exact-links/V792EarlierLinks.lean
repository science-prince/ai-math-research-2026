import V788Real
import V789Domain
import V790EarlierStructure
import V790EarlierRaw
import V790EarlierLog
import V790EarlierAcute
import V790EarlierZero
import V790EarlierFlat

namespace A023393EarlierJoin
open A023393FinalLiteralCertificates A023393UnifiedArcDispatch A023393LiteralCover
open A023393LiteralChartOrders

def baseBox (n : Nat) : RadiusBox :=
  (A023393EarlierStructure.boxes[n]?).getD (fromArrays #[] #[])
def earlyLo (n i : Nat) : Nat :=
  if h : i<7 then (baseBox n).lo ⟨i,h⟩ else 5013
def earlyHi (n i : Nat) : Nat :=
  if h : i<7 then (baseBox n).hi ⟨i,h⟩ else 5013
def earlyLeaf (n : Nat) : Option LiteralLeaf := A023393EarlierStructure.table[n]?
def earlyX (k : Nat) : Bool := decide (k=2 ∨ k=3 ∨ k=4)

def flatDesc (a : A023393EarlierFlat.Arc) : Descriptor :=
  ⟨a.cell,min a.src a.dst,max a.src a.dst,a.a,a.b,a.c,a.d,a.u,a.v,a.w,a.den⟩

def earlyLookup (r : Ref) : Option Descriptor :=
  match r.kind with
  | 0 => (atGroup A023393EarlierRaw.groups r.block r.row).map rawDesc
  | 1 => (atGroup A023393EarlierLog.groups r.block r.row).map logDesc
  | 2 => (atGroup A023393EarlierAcute.groups r.block r.row).map acuteDesc
  | 3 => (atGroup A023393EarlierZero.groups r.block r.row).map zeroDesc
  | 4 => (atGroup A023393EarlierFlat.groups r.block r.row).map flatDesc
  | _ => none

def earlyRadii (n k : Nat) (d : Descriptor) : Prop :=
  d.x0=powEndpoint (earlyX k) (earlyLo n d.src) ∧
  d.x1=powEndpoint (earlyX k) (earlyHi n d.src) ∧
  d.y0=powEndpoint (yPow k) (earlyLo n d.dst) ∧
  d.y1=powEndpoint (yPow k) (earlyHi n d.dst)

instance (n k : Nat) (d : Descriptor) : Decidable (earlyRadii n k d) := by
  unfold earlyRadii; infer_instance

def descOK (n k : Nat) (D : Int) (e : LiteralStep) (d : Descriptor) : Bool :=
  decide (d.cell=n ∧ proper d ∧ earlyRadii n k d ∧ rowMatch D d e ∧ kindsMatch k d) &&
  ((List.range 7).all (fun j=>decide (entry e.row j=coordCoeff d j)) &&
      decide ((7≤d.src→d.u=0) ∧ (7≤d.dst→d.v=0)))

def linkOK (n : Nat) (D : Int) (e : LiteralStep) (r : Ref) : Bool :=
  match earlyLookup r with
  | none => false
  | some d => descOK n r.kind D e d

def earlyCellOK (n : Nat) (C : LiteralLeaf) (hs : List (List Ref)) : Bool :=
  pairOK (fun w r=>pairOK (linkOK n C.geometry.divisor) w.steps r) C.arcs hs

theorem earlyLink {n : Nat} {C : LiteralLeaf} {hs : List (List Ref)}
    (H : earlyCellOK n C hs=true) {w : LiteralWalk} (hw : w∈C.arcs)
    {e : LiteralStep} (he : e∈w.steps) :
    ∃ r d, earlyLookup r=some d ∧ descOK n r.kind C.geometry.divisor e d=true := by
  obtain ⟨bs,_,hbs⟩ := pairOK_sound
    (fun (w : LiteralWalk) (r : List Ref)=>pairOK (linkOK n C.geometry.divisor) w.steps r)
    (as:=C.arcs) (bs:=hs) H hw
  obtain ⟨b,_,hb⟩ := pairOK_sound (linkOK n C.geometry.divisor) hbs he
  change (match earlyLookup b with | none => false | some d => descOK n b.kind C.geometry.divisor e d)=true at hb
  cases hm : earlyLookup b with
  | none => simp [hm] at hb
  | some d => exact ⟨b,d,hm,by simpa [hm] using hb⟩

def earlyRowOf (n : Nat) : RowTag→DomainRow
  | .upper i => ⟨i.val,0,1,0,powEndpoint (decide (i.val<2)) (earlyHi n i.val)⟩
  | .lower i => ⟨i.val,0,-1,0,-powEndpoint (decide (i.val<2)) (earlyLo n i.val)⟩
  | .cap => ⟨4,5,1,1,6390⟩
  | t => rowOf n t

def earlyDomainOK (n : Nat) (t : WeightedRow) (a : RowTag) : Bool :=
  let d := earlyRowOf n a
  decide (d.bound=t.upper) &&
  (List.range 7).all (fun i => decide (entry t.coefficients i=coordCoeff (rowDesc d) i))

end A023393EarlierJoin
namespace A023393EarlierJoin
open A023393FinalLiteralCertificates A023393UnifiedArcDispatch A023393LiteralChartOrders
def charts : Array ChartPair := #[⟨[6,2,3,0,4,5,1],[6,7,2,8,9,3,10,4,11,12,5,13]⟩,⟨[6,2,4,0,3,5,1],[6,7,2,8,9,4,10,3,11,12,5,13]⟩,⟨[6,1,3,2,0,4,5],[6,7,3,8,9,2,10,4,11,12,5,13]⟩,⟨[6,3,2,0,4,5,1],[6,7,3,8,9,2,10,4,11,12,5,13]⟩,⟨[6,1,3,4,0,2,5],[6,7,3,8,9,4,10,2,11,12,5,13]⟩,⟨[6,3,4,0,2,5,1],[6,7,3,8,9,4,10,2,11,12,5,13]⟩,⟨[6,1,4,2,0,3,5],[6,7,4,8,9,2,10,3,11,12,5,13]⟩,⟨[6,4,2,0,3,5,1],[6,7,4,8,9,2,10,3,11,12,5,13]⟩,⟨[6,1,4,3,0,2,5],[6,7,4,8,9,3,10,2,11,12,5,13]⟩,⟨[6,4,3,0,2,5,1],[6,7,4,8,9,3,10,2,11,12,5,13]⟩,⟨[6,2,4,0,3,5,1],[6,7,2,8,4,9,10,3,11,12,5,13]⟩,⟨[6,2,4,0,5,3,1],[6,7,2,8,4,9,10,5,11,12,3,13]⟩,⟨[6,1,2,3,0,4,5],[6,7,2,8,9,3,10,4,11,12,5,13]⟩,⟨[6,1,2,4,0,3,5],[6,7,2,8,9,4,10,3,11,12,5,13]⟩]

def chartAtEarly (n : Nat) : ChartPair :=
  charts[(A023393EarlierStructure.chartKey[n]?).getD 0]?.getD ⟨[],[]⟩

def ancillaries (n : Nat) (C : LiteralLeaf) : Bool :=
  (C.arcs.all (fun w=>w.steps.all (orderOK (chartAtEarly n)))) &&
  (C.geometry.terms.all (fun t=>rowTags.any (earlyDomainOK n t)) && decide (earlyHi n 4+earlyHi n 5≤6390))

def mappedCell (n : Nat) (C : LiteralLeaf) (h : List (List Ref)) : Bool :=
  earlyCellOK n C h && ancillaries n C

def hints0 : List (List (List Ref)) := [[[⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨1,0,1⟩],[⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,3⟩,⟨0,0,4⟩,⟨0,0,5⟩,⟨1,0,1⟩]],
[[⟨1,0,2⟩,⟨0,0,6⟩,⟨0,0,7⟩,⟨0,0,8⟩,⟨1,0,3⟩],[⟨1,0,2⟩,⟨0,0,6⟩,⟨0,0,7⟩,⟨0,0,9⟩,⟨0,0,10⟩,⟨0,0,11⟩,⟨1,0,3⟩]],
[[⟨1,0,4⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,2⟩,⟨1,0,6⟩],[⟨2,0,0⟩,⟨1,0,4⟩,⟨0,1,0⟩,⟨1,0,5⟩],[⟨1,0,4⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,3⟩,⟨0,1,4⟩,⟨0,1,5⟩,⟨1,0,6⟩]],
[[⟨1,0,7⟩,⟨0,1,6⟩,⟨0,1,7⟩,⟨0,1,8⟩,⟨1,1,0⟩],[⟨2,0,1⟩,⟨1,0,7⟩,⟨0,1,6⟩,⟨1,0,8⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block0_checked :
    (List.range' 0 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints0[n-0]?).getD []))=true := by decide +kernel
def hints1 : List (List (List Ref)) := [[[⟨1,1,1⟩,⟨0,1,9⟩,⟨0,2,0⟩,⟨0,1,10⟩,⟨1,1,2⟩],[⟨0,1,11⟩,⟨0,2,6⟩,⟨0,2,7⟩,⟨0,2,1⟩,⟨0,2,8⟩,⟨0,2,2⟩,⟨0,2,3⟩,⟨0,2,4⟩,⟨0,2,5⟩,⟨0,2,0⟩],[⟨0,1,10⟩,⟨0,2,1⟩,⟨0,2,8⟩,⟨0,2,2⟩,⟨0,2,3⟩,⟨0,2,4⟩,⟨0,2,5⟩,⟨0,2,0⟩]],
[[⟨1,1,3⟩,⟨0,2,9⟩,⟨0,3,0⟩,⟨0,2,10⟩,⟨1,1,4⟩],[⟨0,2,11⟩,⟨0,3,6⟩,⟨0,3,7⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨0,3,0⟩],[⟨0,2,10⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨0,3,0⟩]],
[[⟨0,3,9⟩,⟨1,1,7⟩,⟨1,1,6⟩,⟨0,3,8⟩,⟨0,3,10⟩],[⟨1,1,5⟩,⟨0,3,9⟩,⟨1,1,7⟩,⟨2,0,2⟩],[⟨0,3,9⟩,⟨0,3,11⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨0,4,2⟩,⟨0,4,3⟩,⟨0,3,10⟩]],
[[⟨1,1,8⟩,⟨0,4,4⟩,⟨0,4,6⟩,⟨0,4,5⟩,⟨1,2,1⟩],[⟨2,0,3⟩,⟨1,1,8⟩,⟨0,4,4⟩,⟨1,2,0⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block1_checked :
    (List.range' 4 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints1[n-4]?).getD []))=true := by decide +kernel
def hints2 : List (List (List Ref)) := [[[⟨1,2,2⟩,⟨0,4,8⟩,⟨0,4,7⟩,⟨0,4,10⟩,⟨0,4,11⟩,⟨0,5,0⟩,⟨1,2,4⟩],[⟨2,0,4⟩,⟨1,2,2⟩,⟨0,4,8⟩,⟨1,2,3⟩],[⟨1,2,2⟩,⟨0,4,8⟩,⟨0,4,7⟩,⟨0,4,9⟩,⟨1,2,4⟩]],
[[⟨1,2,5⟩,⟨0,5,2⟩,⟨0,5,1⟩,⟨0,5,4⟩,⟨0,5,5⟩,⟨0,5,6⟩,⟨1,2,7⟩],[⟨2,0,5⟩,⟨1,2,5⟩,⟨0,5,2⟩,⟨1,2,6⟩],[⟨1,2,5⟩,⟨0,5,2⟩,⟨0,5,1⟩,⟨0,5,3⟩,⟨1,2,7⟩]],
[[⟨1,2,8⟩,⟨0,5,8⟩,⟨0,5,7⟩,⟨0,5,9⟩,⟨1,3,1⟩],[⟨2,1,0⟩,⟨1,2,8⟩,⟨0,5,8⟩,⟨1,3,0⟩],[⟨1,2,8⟩,⟨0,5,8⟩,⟨0,5,7⟩,⟨0,5,10⟩,⟨0,5,11⟩,⟨0,6,0⟩,⟨1,3,1⟩]],
[[⟨1,3,2⟩,⟨0,6,2⟩,⟨0,6,1⟩,⟨0,6,3⟩,⟨1,3,4⟩],[⟨2,1,1⟩,⟨1,3,2⟩,⟨0,6,2⟩,⟨1,3,3⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block2_checked :
    (List.range' 8 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints2[n-8]?).getD []))=true := by decide +kernel
def hints3 : List (List (List Ref)) := [[[⟨1,3,5⟩,⟨0,6,5⟩,⟨0,6,4⟩,⟨0,6,7⟩,⟨0,6,8⟩,⟨0,6,9⟩,⟨1,3,7⟩],[⟨2,1,2⟩,⟨1,3,5⟩,⟨0,6,5⟩,⟨1,3,6⟩],[⟨1,3,5⟩,⟨0,6,5⟩,⟨0,6,4⟩,⟨0,6,6⟩,⟨1,3,7⟩]],
[[⟨1,3,8⟩,⟨0,6,11⟩,⟨0,6,10⟩,⟨0,7,1⟩,⟨0,7,2⟩,⟨0,7,3⟩,⟨1,4,1⟩],[⟨2,1,3⟩,⟨1,3,8⟩,⟨0,6,11⟩,⟨1,4,0⟩],[⟨1,3,8⟩,⟨0,6,11⟩,⟨0,6,10⟩,⟨0,7,0⟩,⟨1,4,1⟩]],
[[⟨1,4,2⟩,⟨0,7,5⟩,⟨0,7,4⟩,⟨0,7,6⟩,⟨1,4,4⟩],[⟨2,1,4⟩,⟨1,4,2⟩,⟨0,7,5⟩,⟨1,4,3⟩],[⟨1,4,2⟩,⟨0,7,5⟩,⟨0,7,4⟩,⟨0,7,7⟩,⟨0,7,8⟩,⟨0,7,9⟩,⟨1,4,4⟩]],
[[⟨1,4,5⟩,⟨0,7,11⟩,⟨0,7,10⟩,⟨0,8,0⟩,⟨1,4,7⟩],[⟨2,1,5⟩,⟨1,4,5⟩,⟨0,7,11⟩,⟨1,4,6⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block3_checked :
    (List.range' 12 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints3[n-12]?).getD []))=true := by decide +kernel
def hints4 : List (List (List Ref)) := [[[⟨0,8,1⟩,⟨0,8,4⟩,⟨3,0,0⟩,⟨1,5,0⟩,⟨0,8,2⟩,⟨0,8,3⟩],[⟨0,8,1⟩,⟨0,8,5⟩,⟨0,8,10⟩,⟨3,0,0⟩,⟨1,5,0⟩,⟨0,8,2⟩,⟨0,8,3⟩],[⟨0,8,1⟩,⟨0,8,5⟩,⟨0,8,10⟩,⟨0,8,6⟩,⟨0,8,7⟩,⟨0,8,8⟩,⟨0,8,9⟩,⟨0,8,3⟩],[⟨1,4,8⟩,⟨0,8,1⟩,⟨1,5,1⟩,⟨2,2,0⟩],[⟨1,5,0⟩,⟨0,8,2⟩,⟨0,8,3⟩,⟨0,8,1⟩,⟨1,5,1⟩]],
[[⟨1,5,2⟩,⟨0,9,0⟩,⟨0,9,1⟩,⟨0,8,11⟩,⟨1,5,4⟩],[⟨2,2,1⟩,⟨1,5,2⟩,⟨0,9,0⟩,⟨1,5,3⟩]],
[[⟨0,9,2⟩,⟨1,5,7⟩,⟨1,5,6⟩,⟨0,9,3⟩,⟨0,9,4⟩],[⟨1,5,5⟩,⟨0,9,2⟩,⟨1,5,7⟩,⟨2,2,2⟩],[⟨0,9,2⟩,⟨0,9,5⟩,⟨0,9,6⟩,⟨0,9,7⟩,⟨0,9,8⟩,⟨0,9,9⟩,⟨0,9,4⟩]],
[[⟨1,5,8⟩,⟨0,9,11⟩,⟨0,10,0⟩,⟨0,9,10⟩,⟨1,6,1⟩],[⟨2,2,3⟩,⟨1,5,8⟩,⟨0,9,11⟩,⟨1,6,0⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block4_checked :
    (List.range' 16 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints4[n-16]?).getD []))=true := by decide +kernel
def hints5 : List (List (List Ref)) := [[[⟨1,6,2⟩,⟨0,10,3⟩,⟨0,10,1⟩,⟨0,10,2⟩,⟨1,6,4⟩],[⟨2,2,4⟩,⟨1,6,2⟩,⟨0,10,3⟩,⟨1,6,3⟩]],
[[⟨1,6,5⟩,⟨0,10,6⟩,⟨0,10,4⟩,⟨0,10,5⟩,⟨1,6,7⟩],[⟨2,2,5⟩,⟨1,6,5⟩,⟨0,10,6⟩,⟨1,6,6⟩]],
[[⟨1,6,8⟩,⟨0,10,9⟩,⟨0,10,8⟩,⟨0,10,7⟩,⟨1,7,1⟩],[⟨2,3,0⟩,⟨1,6,8⟩,⟨0,10,9⟩,⟨1,7,0⟩]],
[[⟨1,7,2⟩,⟨0,11,0⟩,⟨0,10,11⟩,⟨0,10,10⟩,⟨1,7,4⟩],[⟨2,3,1⟩,⟨1,7,2⟩,⟨0,11,0⟩,⟨1,7,3⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block5_checked :
    (List.range' 20 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints5[n-20]?).getD []))=true := by decide +kernel
def hints6 : List (List (List Ref)) := [[[⟨0,11,7⟩,⟨0,11,8⟩,⟨1,7,8⟩,⟨1,7,6⟩,⟨0,11,1⟩,⟨0,11,4⟩,⟨0,11,5⟩,⟨0,11,6⟩],[⟨1,7,5⟩,⟨0,11,3⟩,⟨0,11,7⟩,⟨0,11,8⟩,⟨1,7,8⟩,⟨1,7,6⟩,⟨0,11,1⟩,⟨1,7,7⟩],[⟨1,7,5⟩,⟨0,11,2⟩,⟨1,7,8⟩,⟨1,7,6⟩,⟨0,11,1⟩,⟨1,7,7⟩]],
[[⟨4,0,0⟩,⟨0,11,9⟩,⟨0,11,10⟩,⟨0,11,11⟩,⟨0,12,0⟩,⟨0,12,1⟩,⟨0,12,2⟩,⟨1,8,1⟩],[⟨2,3,2⟩,⟨4,0,0⟩,⟨0,11,9⟩,⟨1,8,0⟩]],
[[⟨1,8,4⟩,⟨4,0,1⟩,⟨0,12,3⟩,⟨0,12,5⟩,⟨0,12,6⟩,⟨0,12,7⟩,⟨0,12,8⟩,⟨0,12,9⟩],[⟨1,8,2⟩,⟨0,12,4⟩,⟨1,8,4⟩,⟨4,0,1⟩,⟨0,12,3⟩,⟨1,8,3⟩]],
[[⟨2,3,3⟩,⟨4,0,2⟩,⟨0,12,10⟩,⟨1,8,5⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block6_checked :
    (List.range' 24 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints6[n-24]?).getD []))=true := by decide +kernel
def hints7 : List (List (List Ref)) := [[[⟨1,8,6⟩,⟨0,13,0⟩,⟨0,13,6⟩,⟨0,13,7⟩,⟨0,13,1⟩,⟨0,13,2⟩,⟨0,13,3⟩,⟨0,13,4⟩,⟨0,13,5⟩,⟨1,8,7⟩],[⟨1,8,6⟩,⟨0,13,0⟩,⟨0,13,6⟩,⟨0,13,8⟩,⟨0,13,9⟩,⟨0,13,2⟩,⟨0,13,3⟩,⟨0,13,4⟩,⟨0,13,5⟩,⟨1,8,7⟩],[⟨1,8,6⟩,⟨0,12,11⟩,⟨0,13,1⟩,⟨0,13,2⟩,⟨0,13,3⟩,⟨0,13,4⟩,⟨0,13,5⟩,⟨1,8,7⟩]],
[[⟨1,8,8⟩,⟨0,13,11⟩,⟨0,14,5⟩,⟨0,14,6⟩,⟨0,14,0⟩,⟨0,14,1⟩,⟨0,14,2⟩,⟨0,14,3⟩,⟨0,14,4⟩,⟨1,9,0⟩],[⟨1,8,8⟩,⟨0,13,11⟩,⟨0,14,5⟩,⟨0,14,7⟩,⟨0,14,8⟩,⟨0,14,1⟩,⟨0,14,2⟩,⟨0,14,3⟩,⟨0,14,4⟩,⟨1,9,0⟩],[⟨1,8,8⟩,⟨0,13,10⟩,⟨0,14,0⟩,⟨0,14,1⟩,⟨0,14,2⟩,⟨0,14,3⟩,⟨0,14,4⟩,⟨1,9,0⟩]],
[[⟨1,9,1⟩,⟨0,14,9⟩,⟨0,14,10⟩,⟨0,14,11⟩,⟨0,15,0⟩,⟨0,15,1⟩,⟨0,15,2⟩,⟨1,9,2⟩]],
[[⟨2,3,4⟩,⟨4,0,3⟩,⟨0,15,3⟩,⟨1,9,3⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block7_checked :
    (List.range' 28 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints7[n-28]?).getD []))=true := by decide +kernel
def hints8 : List (List (List Ref)) := [[[⟨0,15,4⟩,⟨0,15,5⟩,⟨0,15,7⟩,⟨0,15,8⟩,⟨0,15,9⟩,⟨0,15,10⟩,⟨0,15,11⟩,⟨0,15,6⟩],[⟨2,3,5⟩,⟨1,9,4⟩,⟨0,15,4⟩,⟨1,9,5⟩]],
[[⟨4,0,4⟩,⟨0,16,0⟩,⟨0,16,1⟩,⟨0,16,4⟩,⟨0,16,6⟩,⟨0,16,7⟩,⟨0,16,8⟩,⟨1,9,7⟩],[⟨2,4,0⟩,⟨4,0,4⟩,⟨0,16,0⟩,⟨1,9,8⟩],[⟨0,16,2⟩,⟨1,9,7⟩,⟨4,0,4⟩,⟨0,16,0⟩,⟨0,16,1⟩,⟨0,16,4⟩,⟨0,16,5⟩],[⟨0,16,0⟩,⟨0,16,1⟩,⟨0,16,4⟩,⟨0,16,6⟩,⟨0,16,7⟩,⟨0,16,9⟩,⟨0,16,10⟩,⟨0,16,3⟩],[⟨1,9,6⟩,⟨0,16,2⟩,⟨1,9,7⟩,⟨4,0,4⟩,⟨0,16,0⟩,⟨1,9,8⟩]],
[[⟨4,0,5⟩,⟨0,16,11⟩,⟨0,17,0⟩,⟨0,17,2⟩,⟨0,17,3⟩,⟨0,17,1⟩,⟨1,10,1⟩],[⟨2,4,1⟩,⟨4,0,5⟩,⟨0,16,11⟩,⟨1,10,2⟩],[⟨1,10,0⟩,⟨0,17,1⟩,⟨1,10,1⟩,⟨4,0,5⟩,⟨0,16,11⟩,⟨1,10,2⟩]],
[[⟨2,4,2⟩,⟨4,1,0⟩,⟨0,17,4⟩,⟨1,10,3⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block8_checked :
    (List.range' 32 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints8[n-32]?).getD []))=true := by decide +kernel
def hints9 : List (List (List Ref)) := [[[⟨1,10,4⟩,⟨0,17,5⟩,⟨0,17,6⟩,⟨0,17,7⟩,⟨0,17,8⟩,⟨0,17,10⟩,⟨0,17,11⟩,⟨3,0,1⟩],[⟨2,4,3⟩,⟨1,10,4⟩,⟨0,17,5⟩,⟨1,10,5⟩],[⟨1,10,4⟩,⟨0,17,5⟩,⟨0,17,6⟩,⟨0,17,7⟩,⟨0,17,8⟩,⟨0,17,9⟩,⟨1,10,6⟩]],
[[⟨4,1,1⟩,⟨0,18,0⟩,⟨0,18,1⟩,⟨0,18,2⟩,⟨0,18,3⟩,⟨0,18,4⟩,⟨1,10,8⟩],[⟨2,4,4⟩,⟨4,1,1⟩,⟨0,18,0⟩,⟨1,10,7⟩]],
[[⟨2,4,5⟩,⟨4,1,2⟩,⟨0,18,5⟩,⟨1,11,0⟩]],
[[⟨1,11,1⟩,⟨0,18,7⟩,⟨1,11,3⟩,⟨4,1,3⟩,⟨0,18,6⟩,⟨1,11,2⟩],[⟨2,5,0⟩,⟨4,1,3⟩,⟨0,18,6⟩,⟨1,11,2⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block9_checked :
    (List.range' 36 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints9[n-36]?).getD []))=true := by decide +kernel
def hints10 : List (List (List Ref)) := [[[⟨1,11,4⟩,⟨0,18,8⟩,⟨0,18,9⟩,⟨0,18,10⟩,⟨0,19,3⟩,⟨0,19,4⟩,⟨1,11,6⟩],[⟨2,5,1⟩,⟨1,11,4⟩,⟨0,18,8⟩,⟨1,11,5⟩],[⟨0,18,9⟩,⟨0,18,10⟩,⟨0,19,3⟩,⟨0,19,5⟩,⟨0,19,6⟩,⟨0,18,11⟩,⟨0,19,0⟩,⟨0,19,1⟩,⟨0,19,2⟩]],
[[⟨4,1,4⟩,⟨0,19,7⟩,⟨0,19,8⟩,⟨0,19,9⟩,⟨0,19,10⟩,⟨0,19,11⟩,⟨1,11,8⟩],[⟨2,5,2⟩,⟨4,1,4⟩,⟨0,19,7⟩,⟨1,11,7⟩]],
[[⟨2,5,3⟩,⟨4,1,5⟩,⟨0,20,0⟩,⟨1,12,0⟩]],
[[⟨1,12,1⟩,⟨0,20,2⟩,⟨1,12,3⟩,⟨4,2,0⟩,⟨0,20,1⟩,⟨1,12,2⟩],[⟨2,5,4⟩,⟨4,2,0⟩,⟨0,20,1⟩,⟨1,12,2⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block10_checked :
    (List.range' 40 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints10[n-40]?).getD []))=true := by decide +kernel
def hints11 : List (List (List Ref)) := [[[⟨0,20,4⟩,⟨0,20,7⟩,⟨3,0,2⟩,⟨1,12,5⟩,⟨0,20,3⟩,⟨0,20,6⟩],[⟨1,12,4⟩,⟨0,20,5⟩,⟨0,21,1⟩,⟨0,21,2⟩,⟨0,21,3⟩,⟨3,0,2⟩,⟨2,5,5⟩],[⟨0,20,4⟩,⟨0,20,8⟩,⟨0,21,3⟩,⟨0,20,9⟩,⟨0,20,10⟩,⟨0,20,11⟩,⟨0,21,0⟩,⟨0,20,6⟩],[⟨0,20,4⟩,⟨1,12,6⟩,⟨1,12,5⟩,⟨0,20,3⟩,⟨0,20,6⟩],[⟨0,20,5⟩,⟨0,21,1⟩,⟨0,21,2⟩,⟨0,21,3⟩,⟨3,0,2⟩,⟨1,12,5⟩,⟨0,20,3⟩,⟨0,20,6⟩]],
[[⟨0,21,5⟩,⟨0,21,8⟩,⟨3,0,3⟩,⟨4,2,1⟩,⟨0,21,4⟩,⟨0,21,7⟩],[⟨0,21,5⟩,⟨0,21,9⟩,⟨0,22,4⟩,⟨3,0,3⟩,⟨4,2,1⟩,⟨0,21,4⟩,⟨0,21,7⟩],[⟨0,21,5⟩,⟨1,12,8⟩,⟨4,2,1⟩,⟨0,21,4⟩,⟨0,21,7⟩],[⟨0,21,6⟩,⟨0,22,2⟩,⟨0,22,3⟩,⟨0,22,4⟩,⟨0,21,10⟩,⟨0,21,11⟩,⟨0,22,0⟩,⟨0,22,1⟩,⟨0,21,7⟩],[⟨1,12,7⟩,⟨0,21,5⟩,⟨1,12,8⟩,⟨2,6,0⟩]],
[[⟨0,22,6⟩,⟨1,13,1⟩,⟨4,2,2⟩,⟨0,22,5⟩,⟨0,22,7⟩],[⟨1,13,0⟩,⟨0,22,6⟩,⟨1,13,1⟩,⟨2,6,1⟩],[⟨0,22,6⟩,⟨0,22,8⟩,⟨0,22,9⟩,⟨0,22,10⟩,⟨0,22,11⟩,⟨0,23,0⟩,⟨0,22,7⟩]],
[[⟨1,13,2⟩,⟨0,23,2⟩,⟨1,13,4⟩,⟨4,2,3⟩,⟨0,23,1⟩,⟨1,13,3⟩],[⟨2,6,2⟩,⟨4,2,3⟩,⟨0,23,1⟩,⟨1,13,3⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block11_checked :
    (List.range' 44 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints11[n-44]?).getD []))=true := by decide +kernel
def hints12 : List (List (List Ref)) := [[[⟨1,13,5⟩,⟨0,23,4⟩,⟨1,13,7⟩,⟨4,2,4⟩,⟨0,23,3⟩,⟨1,13,6⟩],[⟨2,6,3⟩,⟨4,2,4⟩,⟨0,23,3⟩,⟨1,13,6⟩]],
[[⟨2,6,4⟩,⟨1,13,8⟩,⟨0,23,6⟩,⟨1,14,0⟩],[⟨1,13,8⟩,⟨0,23,6⟩,⟨0,23,5⟩,⟨0,23,7⟩,⟨0,23,8⟩,⟨0,23,9⟩,⟨1,14,1⟩]],
[[⟨2,6,5⟩,⟨1,14,2⟩,⟨0,23,10⟩,⟨1,14,3⟩]],
[[⟨2,7,0⟩,⟨1,14,4⟩,⟨0,23,11⟩,⟨1,14,5⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block12_checked :
    (List.range' 48 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints12[n-48]?).getD []))=true := by decide +kernel
def hints13 : List (List (List Ref)) := [[[⟨2,7,1⟩,⟨1,14,7⟩,⟨0,24,0⟩,⟨1,14,8⟩],[⟨1,14,6⟩,⟨0,24,1⟩,⟨1,15,0⟩,⟨1,14,7⟩,⟨0,24,0⟩,⟨1,14,8⟩]],
[[⟨1,15,1⟩,⟨0,24,2⟩,⟨1,15,3⟩,⟨2,7,2⟩],[⟨0,24,2⟩,⟨1,15,3⟩,⟨1,15,2⟩,⟨0,24,3⟩,⟨0,24,4⟩],[⟨0,24,2⟩,⟨0,24,5⟩,⟨0,24,6⟩,⟨0,24,7⟩,⟨0,24,8⟩,⟨0,24,9⟩,⟨0,24,4⟩]],
[[⟨2,7,3⟩,⟨1,15,5⟩,⟨0,24,11⟩,⟨1,15,6⟩],[⟨1,15,4⟩,⟨0,24,10⟩,⟨1,15,7⟩,⟨1,15,5⟩,⟨0,24,11⟩,⟨1,15,6⟩]],
[[⟨0,25,1⟩,⟨1,16,0⟩,⟨4,2,5⟩,⟨0,25,0⟩,⟨0,25,2⟩],[⟨1,15,8⟩,⟨0,25,1⟩,⟨1,16,0⟩,⟨2,7,4⟩],[⟨0,25,1⟩,⟨0,25,3⟩,⟨0,25,4⟩,⟨0,25,5⟩,⟨0,25,6⟩,⟨0,25,7⟩,⟨0,25,2⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block13_checked :
    (List.range' 52 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints13[n-52]?).getD []))=true := by decide +kernel
def hints14 : List (List (List Ref)) := [[[⟨1,16,1⟩,⟨0,25,8⟩,⟨1,16,4⟩,⟨2,7,5⟩],[⟨0,25,8⟩,⟨1,16,4⟩,⟨1,16,2⟩,⟨0,25,9⟩,⟨0,25,11⟩],[⟨0,25,8⟩,⟨1,16,4⟩,⟨1,16,2⟩,⟨0,25,10⟩,⟨0,26,0⟩,⟨0,26,1⟩,⟨0,25,11⟩],[⟨1,16,1⟩,⟨0,25,8⟩,⟨1,16,4⟩,⟨1,16,2⟩,⟨0,25,10⟩,⟨0,26,0⟩,⟨0,26,1⟩,⟨1,16,3⟩]],
[[⟨1,16,5⟩,⟨0,26,4⟩,⟨0,26,11⟩,⟨0,27,0⟩,⟨1,16,7⟩,⟨2,8,0⟩],[⟨0,26,3⟩,⟨1,16,7⟩,⟨1,16,6⟩,⟨0,26,2⟩,⟨0,26,5⟩],[⟨0,26,3⟩,⟨0,26,6⟩,⟨0,26,7⟩,⟨0,26,8⟩,⟨0,26,9⟩,⟨0,26,10⟩,⟨0,26,5⟩]],
[[⟨0,27,2⟩,⟨1,17,0⟩,⟨4,3,0⟩,⟨0,27,1⟩,⟨0,27,4⟩],[⟨1,16,8⟩,⟨0,27,3⟩,⟨0,27,10⟩,⟨0,27,11⟩,⟨1,17,0⟩,⟨2,8,1⟩],[⟨0,27,2⟩,⟨0,27,5⟩,⟨0,27,6⟩,⟨0,27,7⟩,⟨0,27,8⟩,⟨0,27,9⟩,⟨0,27,4⟩]],
[[⟨1,17,1⟩,⟨0,28,0⟩,⟨1,17,3⟩,⟨2,8,2⟩],[⟨0,28,1⟩,⟨0,28,7⟩,⟨0,28,8⟩,⟨1,17,3⟩,⟨1,17,2⟩,⟨0,28,2⟩,⟨0,28,4⟩],[⟨0,28,0⟩,⟨1,17,3⟩,⟨1,17,2⟩,⟨0,28,3⟩,⟨0,28,5⟩,⟨0,28,6⟩,⟨0,28,4⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block14_checked :
    (List.range' 56 4).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints14[n-56]?).getD []))=true := by decide +kernel
def hints15 : List (List (List Ref)) := [[[⟨0,28,9⟩,⟨0,29,0⟩,⟨3,0,4⟩,⟨1,17,5⟩,⟨0,28,10⟩,⟨0,28,11⟩],[⟨0,28,9⟩,⟨0,29,1⟩,⟨0,29,6⟩,⟨0,29,2⟩,⟨0,29,3⟩,⟨0,29,4⟩,⟨0,29,5⟩,⟨0,28,11⟩],[⟨0,28,9⟩,⟨0,29,0⟩,⟨0,29,2⟩,⟨0,29,3⟩,⟨0,29,4⟩,⟨0,29,5⟩,⟨0,28,11⟩],[⟨1,17,4⟩,⟨0,28,9⟩,⟨1,17,6⟩,⟨2,8,3⟩],[⟨1,17,5⟩,⟨0,28,10⟩,⟨0,28,11⟩,⟨0,28,9⟩,⟨1,17,6⟩]],
[[⟨0,29,7⟩,⟨1,18,0⟩,⟨1,17,8⟩,⟨0,29,8⟩,⟨0,29,9⟩],[⟨0,29,7⟩,⟨0,29,10⟩,⟨0,30,3⟩,⟨0,29,11⟩,⟨0,30,0⟩,⟨0,30,1⟩,⟨0,30,2⟩,⟨0,29,9⟩],[⟨1,17,7⟩,⟨0,29,7⟩,⟨1,18,0⟩,⟨2,8,4⟩]]]
set_option maxRecDepth 22000 in
set_option maxHeartbeats 4500000 in
private theorem block15_checked :
    (List.range' 60 2).all (fun n => match earlyLeaf n with
      | none=>false
      | some C=>mappedCell n C ((hints15[n-60]?).getD []))=true := by decide +kernel
def hintsAt (n : Nat) : List (List Ref) :=
  if n<4 then (hints0[n-0]?).getD [] else
  if n<8 then (hints1[n-4]?).getD [] else
  if n<12 then (hints2[n-8]?).getD [] else
  if n<16 then (hints3[n-12]?).getD [] else
  if n<20 then (hints4[n-16]?).getD [] else
  if n<24 then (hints5[n-20]?).getD [] else
  if n<28 then (hints6[n-24]?).getD [] else
  if n<32 then (hints7[n-28]?).getD [] else
  if n<36 then (hints8[n-32]?).getD [] else
  if n<40 then (hints9[n-36]?).getD [] else
  if n<44 then (hints10[n-40]?).getD [] else
  if n<48 then (hints11[n-44]?).getD [] else
  if n<52 then (hints12[n-48]?).getD [] else
  if n<56 then (hints13[n-52]?).getD [] else
  if n<60 then (hints14[n-56]?).getD [] else
  if n<64 then (hints15[n-60]?).getD [] else
  []

def allData (n : Nat) : Bool :=
  match earlyLeaf n with
  | none=>false
  | some C=>mappedCell n C (hintsAt n)

theorem exact_all_data (n : Nat) (h : n<62) : allData n=true := by
  by_cases hb0 : n<4
  · have hn : n∈List.range' 0 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_pos hb0] using List.all_eq_true.mp block0_checked n hn
  by_cases hb1 : n<8
  · have hn : n∈List.range' 4 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_pos hb1] using List.all_eq_true.mp block1_checked n hn
  by_cases hb2 : n<12
  · have hn : n∈List.range' 8 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_pos hb2] using List.all_eq_true.mp block2_checked n hn
  by_cases hb3 : n<16
  · have hn : n∈List.range' 12 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_pos hb3] using List.all_eq_true.mp block3_checked n hn
  by_cases hb4 : n<20
  · have hn : n∈List.range' 16 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_pos hb4] using List.all_eq_true.mp block4_checked n hn
  by_cases hb5 : n<24
  · have hn : n∈List.range' 20 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_pos hb5] using List.all_eq_true.mp block5_checked n hn
  by_cases hb6 : n<28
  · have hn : n∈List.range' 24 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_pos hb6] using List.all_eq_true.mp block6_checked n hn
  by_cases hb7 : n<32
  · have hn : n∈List.range' 28 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_neg hb6,if_pos hb7] using List.all_eq_true.mp block7_checked n hn
  by_cases hb8 : n<36
  · have hn : n∈List.range' 32 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_neg hb6,if_neg hb7,if_pos hb8] using List.all_eq_true.mp block8_checked n hn
  by_cases hb9 : n<40
  · have hn : n∈List.range' 36 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_neg hb6,if_neg hb7,if_neg hb8,if_pos hb9] using List.all_eq_true.mp block9_checked n hn
  by_cases hb10 : n<44
  · have hn : n∈List.range' 40 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_neg hb6,if_neg hb7,if_neg hb8,if_neg hb9,if_pos hb10] using List.all_eq_true.mp block10_checked n hn
  by_cases hb11 : n<48
  · have hn : n∈List.range' 44 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_neg hb6,if_neg hb7,if_neg hb8,if_neg hb9,if_neg hb10,if_pos hb11] using List.all_eq_true.mp block11_checked n hn
  by_cases hb12 : n<52
  · have hn : n∈List.range' 48 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_neg hb6,if_neg hb7,if_neg hb8,if_neg hb9,if_neg hb10,if_neg hb11,if_pos hb12] using List.all_eq_true.mp block12_checked n hn
  by_cases hb13 : n<56
  · have hn : n∈List.range' 52 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_neg hb6,if_neg hb7,if_neg hb8,if_neg hb9,if_neg hb10,if_neg hb11,if_neg hb12,if_pos hb13] using List.all_eq_true.mp block13_checked n hn
  by_cases hb14 : n<60
  · have hn : n∈List.range' 56 4 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_neg hb6,if_neg hb7,if_neg hb8,if_neg hb9,if_neg hb10,if_neg hb11,if_neg hb12,if_neg hb13,if_pos hb14] using List.all_eq_true.mp block14_checked n hn
  have hn : n∈List.range' 60 2 := List.mem_range'_1.2 ⟨by omega,by omega⟩
  have hb15 : n<64 := by omega
  simpa only [allData,hintsAt,if_neg hb0,if_neg hb1,if_neg hb2,if_neg hb3,if_neg hb4,if_neg hb5,if_neg hb6,if_neg hb7,if_neg hb8,if_neg hb9,if_neg hb10,if_neg hb11,if_neg hb12,if_neg hb13,if_neg hb14,if_pos hb15] using List.all_eq_true.mp block15_checked n hn


theorem specific_data {n : Nat} (h : n<62) {C : LiteralLeaf} (hc : earlyLeaf n=some C) :
    earlyCellOK n C (hintsAt n)=true ∧
    (C.arcs.all (fun w=>w.steps.all (orderOK (chartAtEarly n))))=true ∧
    (C.geometry.terms.all (fun t=>rowTags.any (earlyDomainOK n t)))=true ∧
    earlyHi n 4+earlyHi n 5≤6390 := by
  have H := exact_all_data n h
  unfold allData at H
  rw [hc] at H
  have X := Bool.and_eq_true_iff.mp H
  have Y := Bool.and_eq_true_iff.mp X.2
  have Z := Bool.and_eq_true_iff.mp Y.2
  exact ⟨X.1,Y.1,Z.1,of_decide_eq_true Z.2⟩

theorem each_early_step {n : Nat} (h : n<62) {C : LiteralLeaf} (hc : earlyLeaf n=some C)
    {w : LiteralWalk} (hw : w∈C.arcs) {e : LiteralStep} (he : e∈w.steps) :
    ∃ r d, earlyLookup r=some d ∧ descOK n r.kind C.geometry.divisor e d=true :=
  earlyLink (specific_data h hc).1 hw he

end A023393EarlierJoin
#print axioms A023393EarlierJoin.exact_all_data
#print axioms A023393EarlierJoin.specific_data
#print axioms A023393EarlierJoin.each_early_step

