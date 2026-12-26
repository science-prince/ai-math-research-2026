import V788GeometryB
import V788Structure

namespace A023393UnifiedArcDispatch
open A023393FinalLiteralCertificates

structure Ref where
  kind : Nat
  block : Nat
  row : Nat

structure Descriptor where
  cell : Nat
  src : Nat
  dst : Nat
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
  u : Int
  v : Int
  w : Int
  den : Int

def rawDesc (a : A023393RawArcInstantiation.RawArc) : Descriptor :=
  ⟨a.cell,min a.src a.dst,max a.src a.dst,a.x0,a.x1,a.y0,a.y1,a.u,a.v,a.w,a.den⟩
def logDesc (a : A023393LiteralSquareLog.Arc) : Descriptor :=
  ⟨a.cell,min a.src a.dst,max a.src a.dst,a.x0,a.x1,a.y0,a.y1,a.u,a.v,a.w,a.den⟩
def acuteDesc (a : A023393LiteralAcute.Arc) : Descriptor :=
  ⟨a.cell,min a.src a.dst,max a.src a.dst,a.a,a.b,a.c,a.d,a.u,a.v,a.w,a.den⟩
def zeroDesc (a : A023393LiteralAcute.ZeroArc) : Descriptor :=
  ⟨a.cell,min a.src a.dst,max a.src a.dst,a.a,a.b,a.c,a.d,a.u,a.v,a.w,a.den⟩

def atGroup (gs : List (List α)) (b k : Nat) : Option α :=
  (gs[b]?).bind (fun g => g[k]?)

theorem atGroup_mem {gs : List (List α)} {b k : Nat} {a : α}
    (H : atGroup gs b k=some a) : a∈gs.flatten := by
  unfold atGroup at H
  cases h : gs[b]? with
  | none => simp [h] at H
  | some g =>
    simp [h] at H
    exact List.mem_flatten.mpr ⟨g,List.mem_of_getElem? h,List.mem_of_getElem? H⟩

def lookup (r : Ref) : Option Descriptor :=
  match r.kind with
  | 0 => (atGroup A023393RawArcInstantiation.groups r.block r.row).map rawDesc
  | 1 => (atGroup A023393LiteralSquareLog.groups r.block r.row).map logDesc
  | 2 => (atGroup A023393LiteralAcute.groups r.block r.row).map acuteDesc
  | 3 => (A023393LiteralAcute.zeroTable[r.row]?).map zeroDesc
  | _ => none

def radiiLo (n i : Nat) : Nat :=
  if h : i<7 then (A023393LiteralCover.bases n).lo ⟨i,h⟩ else 5013
def radiiHi (n i : Nat) : Nat :=
  if h : i<7 then (A023393LiteralCover.bases n).hi ⟨i,h⟩ else 5013
def xPow (a : Nat) : Bool := decide (a=2 ∨ a=3)
def yPow (a : Nat) : Bool := decide (a=2)
def powEndpoint (sq : Bool) (t : Nat) : Int := if sq then (t:Int)^2 else (t:Int)

def proper (d : Descriptor) : Prop := d.src<d.dst ∧ d.dst<14
def radiiMatch (n k : Nat) (d : Descriptor) : Prop :=
  d.x0=powEndpoint (xPow k) (radiiLo n d.src) ∧
  d.x1=powEndpoint (xPow k) (radiiHi n d.src) ∧
  d.y0=powEndpoint (yPow k) (radiiLo n d.dst) ∧
  d.y1=powEndpoint (yPow k) (radiiHi n d.dst)
def rowMatch (D : Int) (d : Descriptor) (e : LiteralStep) : Prop :=
  ((e.src=d.src ∧ e.dst=d.dst) ∨ (e.src=d.dst ∧ e.dst=d.src)) ∧
  d.den=D ∧ d.w=e.constant
def kindsMatch (k : Nat) (d : Descriptor) : Prop :=
  (k≠0 ↔ d.src<2) ∧ (yPow k=true ↔ d.dst<2)
def coordCoeff (d : Descriptor) (k : Nat) : Int :=
  (if k=d.src then d.u else 0)+(if k=d.dst then d.v else 0)

instance (d : Descriptor) : Decidable (proper d) := by unfold proper; infer_instance
instance (n k : Nat) (d : Descriptor) : Decidable (radiiMatch n k d) := by unfold radiiMatch; infer_instance
instance (D : Int) (d : Descriptor) (e : LiteralStep) : Decidable (rowMatch D d e) := by unfold rowMatch; infer_instance
instance (k : Nat) (d : Descriptor) : Decidable (kindsMatch k d) := by unfold kindsMatch; infer_instance

def descriptorOK (n k : Nat) (D : Int) (e : LiteralStep) (d : Descriptor) : Bool :=
  decide (proper d ∧ radiiMatch n k d ∧ rowMatch D d e ∧ kindsMatch k d) &&
  ((List.range 7).all (fun j=>decide (entry e.row j=coordCoeff d j)) &&
    decide ((7≤d.src→d.u=0) ∧ (7≤d.dst→d.v=0)))

def arcOK (n : Nat) (D : Int) (e : LiteralStep) (r : Ref) : Bool :=
  match lookup r with
  | none => false
  | some d => descriptorOK n r.kind D e d

def pairOK (check : α→β→Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => check a b && pairOK check as bs
  | _,_ => false

theorem pairOK_sound (check : α→β→Bool) {as : List α} {bs : List β}
    (H : pairOK check as bs=true) {a : α} (M : a∈as) : ∃ b∈bs, check a b=true := by
  induction as generalizing bs with
  | nil => simp at M
  | cons a₀ as ih =>
    cases bs with
    | nil => simp [pairOK] at H
    | cons b₀ bs =>
      have G := Bool.and_eq_true_iff.mp H
      rcases List.mem_cons.mp M with rfl | M
      · exact ⟨b₀,List.mem_cons_self,G.1⟩
      · obtain ⟨b,mb,hb⟩ := ih G.2 M
        exact ⟨b,List.mem_cons_of_mem _ mb,hb⟩

def cellOK (n : Nat) (C : LiteralLeaf) (hs : List (List Ref)) : Bool :=
  pairOK (fun w r=>pairOK (arcOK n C.geometry.divisor) w.steps r) C.arcs hs

theorem one_arc_link {n : Nat} {C : LiteralLeaf} {hs : List (List Ref)}
    (H : cellOK n C hs=true) {w : LiteralWalk} (hw : w∈C.arcs) {e : LiteralStep} (he : e∈w.steps) :
    ∃ r d, lookup r=some d ∧ descriptorOK n r.kind C.geometry.divisor e d=true := by
  obtain ⟨bs,_,hbs⟩ := pairOK_sound
    (fun (w : LiteralWalk) (r : List Ref)=>pairOK (arcOK n C.geometry.divisor) w.steps r)
    (as:=C.arcs) (bs:=hs) H hw
  obtain ⟨b,_,hb⟩ := pairOK_sound (arcOK n C.geometry.divisor) hbs he
  change (match lookup b with | none => false | some d => descriptorOK n b.kind C.geometry.divisor e d)=true at hb
  cases hm : lookup b with
  | none => simp [hm] at hb
  | some d => exact ⟨b,d,hm,by simpa [hm] using hb⟩

end A023393UnifiedArcDispatch
namespace A023393UnifiedArcDispatch
open A023393FinalLiteralCertificates
def hints0 : List (List (List Ref)) := [[[⟨0,0,1⟩,⟨0,0,5⟩,⟨3,0,0⟩,⟨1,0,1⟩,⟨0,0,3⟩,⟨0,0,0⟩],[⟨0,0,1⟩,⟨0,0,6⟩,⟨0,0,8⟩,⟨0,0,7⟩,⟨0,0,9⟩,⟨0,0,10⟩,⟨0,0,4⟩,⟨0,0,0⟩],[⟨1,0,0⟩,⟨0,0,1⟩,⟨1,0,2⟩,⟨2,0,0⟩],[⟨0,0,0⟩,⟨0,0,2⟩,⟨0,0,11⟩,⟨0,1,0⟩,⟨0,0,8⟩,⟨0,0,7⟩,⟨0,0,9⟩,⟨0,0,10⟩,⟨0,0,4⟩]],
[[⟨0,1,2⟩,⟨1,0,5⟩,⟨1,0,4⟩,⟨0,1,4⟩,⟨0,1,1⟩],[⟨0,1,2⟩,⟨0,1,7⟩,⟨0,1,9⟩,⟨0,1,8⟩,⟨0,1,10⟩,⟨0,1,11⟩,⟨0,1,5⟩,⟨0,1,1⟩],[⟨1,0,3⟩,⟨0,1,3⟩,⟨0,2,0⟩,⟨0,1,6⟩,⟨1,0,5⟩,⟨2,0,1⟩],[⟨1,0,3⟩,⟨0,1,2⟩,⟨1,0,5⟩,⟨2,0,1⟩]],
[[⟨1,0,7⟩,⟨0,2,2⟩,⟨0,2,1⟩,⟨0,2,3⟩,⟨1,0,8⟩],[⟨1,0,7⟩,⟨0,2,2⟩,⟨0,2,1⟩,⟨0,2,3⟩,⟨0,2,7⟩,⟨0,2,8⟩,⟨3,0,1⟩],[⟨1,0,7⟩,⟨0,2,2⟩,⟨0,2,1⟩,⟨0,2,4⟩,⟨0,2,9⟩,⟨0,2,6⟩,⟨0,2,5⟩,⟨3,0,1⟩],[⟨2,0,2⟩,⟨1,0,7⟩,⟨0,2,2⟩,⟨1,0,6⟩],[⟨1,0,7⟩,⟨0,2,2⟩,⟨0,2,1⟩,⟨0,2,3⟩,⟨0,2,5⟩,⟨3,0,1⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block0_checked :
    (List.range' 0 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints0[n-0]?).getD []))=true := by decide +kernel
def hints1 : List (List (List Ref)) := [[[⟨1,1,0⟩,⟨0,2,10⟩,⟨0,3,0⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,2,11⟩,⟨1,1,1⟩]],
[[⟨1,1,2⟩,⟨0,3,8⟩,⟨0,3,9⟩,⟨0,3,10⟩,⟨0,3,11⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨1,1,3⟩],[⟨1,1,2⟩,⟨0,3,7⟩,⟨0,3,4⟩,⟨0,3,5⟩,⟨1,1,3⟩],[⟨1,1,2⟩,⟨0,3,7⟩,⟨0,3,4⟩,⟨0,3,6⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨1,1,3⟩]],
[[⟨2,0,3⟩,⟨1,1,5⟩,⟨0,4,2⟩,⟨1,1,4⟩],[⟨1,1,5⟩,⟨0,4,3⟩,⟨0,4,5⟩,⟨0,4,6⟩,⟨0,4,7⟩,⟨0,4,8⟩,⟨0,4,4⟩,⟨1,1,6⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block1_checked :
    (List.range' 3 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints1[n-3]?).getD []))=true := by decide +kernel
def hints2 : List (List (List Ref)) := [[[⟨1,1,7⟩,⟨0,5,0⟩,⟨0,5,2⟩,⟨0,5,3⟩,⟨0,5,4⟩,⟨0,5,5⟩,⟨0,5,1⟩,⟨1,1,8⟩],[⟨1,1,7⟩,⟨0,4,10⟩,⟨0,4,9⟩,⟨0,4,11⟩,⟨1,1,8⟩]],
[[⟨1,2,1⟩,⟨0,5,7⟩,⟨1,2,3⟩,⟨1,2,2⟩,⟨0,5,6⟩,⟨1,2,0⟩]],
[[⟨1,2,5⟩,⟨0,5,9⟩,⟨0,5,8⟩,⟨0,5,10⟩,⟨1,2,6⟩],[⟨2,0,4⟩,⟨1,2,5⟩,⟨0,5,9⟩,⟨1,2,4⟩],[⟨1,2,5⟩,⟨0,5,9⟩,⟨0,5,8⟩,⟨0,5,11⟩,⟨0,6,1⟩,⟨0,6,0⟩,⟨1,2,6⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block2_checked :
    (List.range' 6 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints2[n-6]?).getD []))=true := by decide +kernel
def hints3 : List (List (List Ref)) := [[[⟨1,2,7⟩,⟨0,6,2⟩,⟨0,6,4⟩,⟨0,6,5⟩,⟨0,6,6⟩,⟨0,6,7⟩,⟨0,6,3⟩,⟨1,2,8⟩]],
[[⟨2,0,5⟩,⟨1,3,2⟩,⟨0,6,8⟩,⟨1,3,0⟩],[⟨1,3,1⟩,⟨0,6,10⟩,⟨0,7,2⟩,⟨0,7,0⟩,⟨1,3,3⟩,⟨1,3,2⟩,⟨0,6,11⟩,⟨0,7,1⟩,⟨0,6,9⟩,⟨1,3,0⟩]],
[[⟨1,3,4⟩,⟨0,7,7⟩,⟨0,7,9⟩,⟨0,7,10⟩,⟨0,7,11⟩,⟨0,8,0⟩,⟨0,7,8⟩,⟨1,3,5⟩],[⟨1,3,4⟩,⟨0,7,4⟩,⟨0,7,3⟩,⟨0,7,5⟩,⟨1,3,5⟩],[⟨1,3,4⟩,⟨0,7,4⟩,⟨0,7,3⟩,⟨0,7,6⟩,⟨0,8,0⟩,⟨0,7,8⟩,⟨1,3,5⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block3_checked :
    (List.range' 9 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints3[n-9]?).getD []))=true := by decide +kernel
def hints4 : List (List (List Ref)) := [[[⟨1,3,6⟩,⟨0,8,4⟩,⟨0,8,6⟩,⟨0,8,7⟩,⟨0,8,8⟩,⟨0,8,9⟩,⟨0,8,5⟩,⟨1,3,7⟩],[⟨1,3,6⟩,⟨0,8,2⟩,⟨0,8,1⟩,⟨0,8,3⟩,⟨1,3,7⟩]],
[[⟨1,4,0⟩,⟨0,8,11⟩,⟨1,4,2⟩,⟨1,4,1⟩,⟨0,8,10⟩,⟨1,3,8⟩]],
[[⟨1,4,3⟩,⟨0,9,0⟩,⟨0,9,2⟩,⟨0,9,3⟩,⟨0,9,4⟩,⟨0,9,5⟩,⟨0,9,1⟩,⟨1,4,4⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block4_checked :
    (List.range' 12 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints4[n-12]?).getD []))=true := by decide +kernel
def hints5 : List (List (List Ref)) := [[[⟨0,9,7⟩,⟨0,9,10⟩,⟨3,0,2⟩,⟨1,4,6⟩,⟨0,9,8⟩,⟨0,9,6⟩],[⟨0,9,7⟩,⟨0,9,11⟩,⟨0,10,1⟩,⟨3,0,2⟩,⟨1,4,6⟩,⟨0,9,8⟩,⟨0,9,6⟩],[⟨1,4,5⟩,⟨0,9,7⟩,⟨1,4,7⟩,⟨2,1,0⟩],[⟨0,9,6⟩,⟨0,9,7⟩,⟨0,9,11⟩,⟨0,10,1⟩,⟨0,10,0⟩,⟨0,10,2⟩,⟨0,10,3⟩,⟨0,9,9⟩],[⟨1,4,6⟩,⟨0,9,8⟩,⟨0,9,6⟩,⟨0,9,7⟩,⟨1,4,7⟩]],
[[⟨1,4,8⟩,⟨0,10,4⟩,⟨1,5,2⟩,⟨2,1,1⟩],[⟨1,4,8⟩,⟨0,10,4⟩,⟨1,5,2⟩,⟨1,5,1⟩,⟨0,10,6⟩,⟨0,10,7⟩,⟨0,10,5⟩,⟨1,5,0⟩]],
[[⟨1,5,3⟩,⟨0,10,11⟩,⟨0,11,1⟩,⟨0,11,2⟩,⟨0,11,3⟩,⟨0,11,4⟩,⟨0,11,0⟩,⟨1,5,4⟩],[⟨1,5,3⟩,⟨0,10,10⟩,⟨0,10,8⟩,⟨0,10,9⟩,⟨1,5,4⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block5_checked :
    (List.range' 15 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints5[n-15]?).getD []))=true := by decide +kernel
def hints6 : List (List (List Ref)) := [[[⟨1,5,5⟩,⟨0,11,5⟩,⟨1,5,8⟩,⟨1,5,7⟩,⟨0,11,6⟩,⟨1,5,6⟩]],
[[⟨1,6,0⟩,⟨0,11,7⟩,⟨0,11,9⟩,⟨0,11,10⟩,⟨0,11,11⟩,⟨0,12,0⟩,⟨0,11,8⟩,⟨1,6,1⟩]],
[[⟨1,6,2⟩,⟨0,12,2⟩,⟨0,12,5⟩,⟨0,12,7⟩,⟨0,12,8⟩,⟨0,12,9⟩,⟨0,12,4⟩,⟨1,6,3⟩],[⟨1,6,2⟩,⟨0,12,3⟩,⟨0,12,10⟩,⟨0,12,6⟩,⟨1,6,4⟩,⟨3,0,3⟩,⟨0,12,7⟩,⟨0,12,8⟩,⟨0,12,9⟩,⟨0,12,4⟩,⟨1,6,3⟩],[⟨1,6,2⟩,⟨0,12,3⟩,⟨0,12,10⟩,⟨0,12,6⟩,⟨1,6,4⟩,⟨2,1,2⟩],[⟨0,12,3⟩,⟨0,12,10⟩,⟨0,12,6⟩,⟨0,12,5⟩,⟨0,12,7⟩,⟨0,12,8⟩,⟨0,12,9⟩,⟨0,12,4⟩,⟨0,12,1⟩],[⟨1,6,2⟩,⟨0,12,3⟩,⟨0,12,10⟩,⟨0,12,6⟩,⟨0,12,5⟩,⟨0,12,7⟩,⟨0,12,8⟩,⟨0,12,9⟩,⟨0,12,4⟩,⟨1,6,3⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block6_checked :
    (List.range' 18 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints6[n-18]?).getD []))=true := by decide +kernel
def hints7 : List (List (List Ref)) := [[[⟨1,6,5⟩,⟨0,13,1⟩,⟨0,12,11⟩,⟨0,13,0⟩,⟨1,6,6⟩],[⟨1,6,5⟩,⟨0,13,3⟩,⟨0,13,4⟩,⟨0,13,2⟩,⟨0,12,11⟩,⟨0,13,0⟩,⟨1,6,6⟩]],
[[⟨1,6,7⟩,⟨0,13,8⟩,⟨0,13,10⟩,⟨0,13,11⟩,⟨0,14,0⟩,⟨0,14,1⟩,⟨0,13,9⟩,⟨1,6,8⟩],[⟨1,6,7⟩,⟨0,13,7⟩,⟨0,13,5⟩,⟨0,13,6⟩,⟨1,6,8⟩]],
[[⟨1,7,0⟩,⟨0,14,2⟩,⟨1,7,3⟩,⟨1,7,2⟩,⟨0,14,3⟩,⟨1,7,1⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block7_checked :
    (List.range' 21 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints7[n-21]?).getD []))=true := by decide +kernel
def hints8 : List (List (List Ref)) := [[[⟨0,14,4⟩,⟨0,14,8⟩,⟨3,0,4⟩,⟨1,7,5⟩,⟨0,14,7⟩,⟨0,14,6⟩],[⟨0,14,4⟩,⟨0,14,9⟩,⟨0,15,4⟩,⟨3,0,4⟩,⟨1,7,5⟩,⟨0,14,7⟩,⟨0,14,6⟩],[⟨1,7,4⟩,⟨0,14,4⟩,⟨1,7,6⟩,⟨2,1,3⟩],[⟨0,14,6⟩,⟨0,14,5⟩,⟨0,15,2⟩,⟨0,15,3⟩,⟨0,15,4⟩,⟨0,14,10⟩,⟨0,14,11⟩,⟨0,15,0⟩,⟨0,15,1⟩],[⟨1,7,5⟩,⟨0,14,7⟩,⟨0,14,6⟩,⟨0,14,4⟩,⟨1,7,6⟩],[⟨0,14,4⟩,⟨0,14,9⟩,⟨0,15,4⟩,⟨0,14,10⟩,⟨0,14,11⟩,⟨0,15,0⟩,⟨0,15,1⟩,⟨0,14,6⟩]],
[[⟨1,7,7⟩,⟨0,15,8⟩,⟨0,15,7⟩,⟨0,15,5⟩,⟨1,7,8⟩],[⟨1,7,7⟩,⟨0,15,9⟩,⟨0,15,10⟩,⟨0,15,11⟩,⟨0,15,7⟩,⟨0,15,5⟩,⟨1,7,8⟩],[⟨1,7,7⟩,⟨0,15,9⟩,⟨0,15,10⟩,⟨0,15,11⟩,⟨0,15,7⟩,⟨0,15,6⟩,⟨0,16,0⟩,⟨0,16,1⟩,⟨1,7,8⟩]],
[[⟨0,16,2⟩,⟨1,8,2⟩,⟨1,8,1⟩,⟨0,16,5⟩,⟨0,16,4⟩],[⟨1,8,0⟩,⟨0,16,2⟩,⟨1,8,2⟩,⟨2,1,4⟩],[⟨0,16,3⟩,⟨0,16,11⟩,⟨0,17,0⟩,⟨0,16,6⟩,⟨0,17,1⟩,⟨0,16,7⟩,⟨0,16,8⟩,⟨0,16,9⟩,⟨0,16,10⟩,⟨0,16,4⟩],[⟨1,8,0⟩,⟨0,16,3⟩,⟨0,16,11⟩,⟨0,17,0⟩,⟨1,8,2⟩,⟨2,1,4⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block8_checked :
    (List.range' 24 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints8[n-24]?).getD []))=true := by decide +kernel
def hints9 : List (List (List Ref)) := [[[⟨1,8,3⟩,⟨0,17,5⟩,⟨0,17,6⟩,⟨0,17,8⟩,⟨0,17,9⟩,⟨0,17,10⟩,⟨0,17,11⟩,⟨1,8,4⟩],[⟨1,8,3⟩,⟨0,17,4⟩,⟨0,17,3⟩,⟨0,17,2⟩,⟨1,8,4⟩],[⟨1,8,3⟩,⟨0,17,5⟩,⟨0,17,6⟩,⟨0,17,7⟩,⟨0,17,3⟩,⟨0,17,2⟩,⟨1,8,4⟩]],
[[⟨1,8,5⟩,⟨0,18,1⟩,⟨0,18,2⟩,⟨0,18,4⟩,⟨0,18,5⟩,⟨0,18,6⟩,⟨0,18,7⟩,⟨1,8,7⟩],[⟨2,1,5⟩,⟨1,8,5⟩,⟨0,18,0⟩,⟨1,8,6⟩],[⟨2,1,5⟩,⟨1,8,5⟩,⟨0,18,1⟩,⟨0,18,2⟩,⟨0,18,3⟩,⟨1,8,6⟩]],
[[⟨1,8,8⟩,⟨0,18,9⟩,⟨0,18,10⟩,⟨0,19,0⟩,⟨0,19,1⟩,⟨0,19,2⟩,⟨0,19,3⟩,⟨1,9,1⟩],[⟨2,2,0⟩,⟨1,8,8⟩,⟨0,18,9⟩,⟨0,18,10⟩,⟨0,18,11⟩,⟨1,9,0⟩],[⟨2,2,0⟩,⟨1,8,8⟩,⟨0,18,8⟩,⟨1,9,0⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block9_checked :
    (List.range' 27 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints9[n-27]?).getD []))=true := by decide +kernel
def hints10 : List (List (List Ref)) := [[[⟨1,9,2⟩,⟨0,19,7⟩,⟨0,19,4⟩,⟨0,19,5⟩,⟨1,9,4⟩],[⟨2,2,1⟩,⟨1,9,2⟩,⟨0,19,7⟩,⟨1,9,3⟩],[⟨1,9,2⟩,⟨0,19,7⟩,⟨0,19,4⟩,⟨0,19,6⟩,⟨0,19,8⟩,⟨0,19,9⟩,⟨1,9,4⟩]],
[[⟨1,9,5⟩,⟨0,19,11⟩,⟨0,20,0⟩,⟨0,20,1⟩,⟨0,20,2⟩,⟨0,20,3⟩,⟨0,20,4⟩,⟨1,9,7⟩],[⟨2,2,2⟩,⟨1,9,5⟩,⟨0,19,10⟩,⟨1,9,6⟩]],
[[⟨1,9,8⟩,⟨0,20,7⟩,⟨0,20,5⟩,⟨0,20,6⟩,⟨1,10,1⟩],[⟨2,2,3⟩,⟨1,9,8⟩,⟨0,20,7⟩,⟨1,10,0⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block10_checked :
    (List.range' 30 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints10[n-30]?).getD []))=true := by decide +kernel
def hints11 : List (List (List Ref)) := [[[⟨1,10,5⟩,⟨1,10,3⟩,⟨0,20,10⟩,⟨0,20,11⟩,⟨0,21,0⟩,⟨0,21,1⟩,⟨0,21,2⟩,⟨0,21,3⟩],[⟨1,10,2⟩,⟨0,20,8⟩,⟨1,10,5⟩,⟨1,10,3⟩,⟨0,20,9⟩,⟨1,10,4⟩],[⟨2,2,4⟩,⟨1,10,3⟩,⟨0,20,9⟩,⟨1,10,4⟩]],
[[⟨1,10,6⟩,⟨0,21,5⟩,⟨0,21,6⟩,⟨0,21,8⟩,⟨0,21,9⟩,⟨0,21,10⟩,⟨0,21,11⟩,⟨1,10,8⟩],[⟨2,2,5⟩,⟨1,10,6⟩,⟨0,21,4⟩,⟨1,10,7⟩],[⟨2,2,5⟩,⟨1,10,6⟩,⟨0,21,5⟩,⟨0,21,6⟩,⟨0,21,7⟩,⟨1,10,7⟩]],
[[⟨1,11,0⟩,⟨0,22,1⟩,⟨0,22,5⟩,⟨0,22,7⟩,⟨0,22,8⟩,⟨0,22,9⟩,⟨0,22,10⟩,⟨1,11,2⟩],[⟨2,3,0⟩,⟨1,11,0⟩,⟨0,22,1⟩,⟨0,22,5⟩,⟨0,22,6⟩,⟨1,11,1⟩],[⟨2,3,0⟩,⟨1,11,0⟩,⟨0,22,0⟩,⟨1,11,1⟩],[⟨0,22,3⟩,⟨0,22,4⟩,⟨0,22,1⟩,⟨0,22,5⟩,⟨0,22,7⟩,⟨0,22,8⟩,⟨0,22,9⟩,⟨0,22,10⟩,⟨0,22,2⟩],[⟨2,3,0⟩,⟨3,0,5⟩,⟨0,22,3⟩,⟨0,22,4⟩,⟨0,22,0⟩,⟨1,11,1⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block11_checked :
    (List.range' 33 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints11[n-33]?).getD []))=true := by decide +kernel
def hints12 : List (List (List Ref)) := [[[⟨2,3,1⟩,⟨1,11,3⟩,⟨0,22,11⟩,⟨1,11,4⟩]],
[[⟨1,11,5⟩,⟨0,23,3⟩,⟨0,23,0⟩,⟨0,23,1⟩,⟨1,11,7⟩],[⟨2,3,2⟩,⟨1,11,5⟩,⟨0,23,3⟩,⟨1,11,6⟩],[⟨1,11,5⟩,⟨0,23,3⟩,⟨0,23,0⟩,⟨0,23,2⟩,⟨0,23,4⟩,⟨0,23,5⟩,⟨1,11,7⟩]],
[[⟨1,11,8⟩,⟨0,23,7⟩,⟨0,23,8⟩,⟨0,23,9⟩,⟨0,23,10⟩,⟨0,23,11⟩,⟨0,24,0⟩,⟨1,12,1⟩],[⟨2,3,3⟩,⟨1,11,8⟩,⟨0,23,6⟩,⟨1,12,0⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block12_checked :
    (List.range' 36 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints12[n-36]?).getD []))=true := by decide +kernel
def hints13 : List (List (List Ref)) := [[[⟨1,12,2⟩,⟨0,24,3⟩,⟨0,24,1⟩,⟨0,24,2⟩,⟨1,12,4⟩],[⟨2,3,4⟩,⟨1,12,2⟩,⟨0,24,3⟩,⟨1,12,3⟩]],
[[⟨1,12,8⟩,⟨1,12,6⟩,⟨0,24,6⟩,⟨0,24,7⟩,⟨0,24,8⟩,⟨0,24,9⟩,⟨0,24,10⟩,⟨0,24,11⟩],[⟨1,12,5⟩,⟨0,24,4⟩,⟨1,12,8⟩,⟨1,12,6⟩,⟨0,24,5⟩,⟨1,12,7⟩],[⟨2,3,5⟩,⟨1,12,6⟩,⟨0,24,5⟩,⟨1,12,7⟩]],
[[⟨1,13,2⟩,⟨1,13,1⟩,⟨0,25,2⟩,⟨0,25,5⟩,⟨0,25,6⟩,⟨0,25,7⟩,⟨0,25,8⟩,⟨0,25,9⟩],[⟨1,13,0⟩,⟨0,25,0⟩,⟨1,13,2⟩,⟨2,4,0⟩],[⟨1,13,0⟩,⟨0,25,0⟩,⟨0,25,4⟩,⟨0,25,10⟩,⟨3,0,6⟩,⟨2,4,0⟩],[⟨1,13,0⟩,⟨0,25,1⟩,⟨0,25,8⟩,⟨0,25,9⟩,⟨0,25,3⟩,⟨3,0,6⟩,⟨2,4,0⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block13_checked :
    (List.range' 39 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints13[n-39]?).getD []))=true := by decide +kernel
def hints14 : List (List (List Ref)) := [[[⟨0,26,4⟩,⟨0,26,5⟩,⟨1,13,5⟩,⟨1,13,4⟩,⟨0,26,0⟩,⟨0,26,1⟩,⟨0,26,2⟩,⟨0,26,3⟩],[⟨1,13,3⟩,⟨0,25,11⟩,⟨0,26,4⟩,⟨0,26,5⟩,⟨1,13,5⟩,⟨2,4,1⟩]],
[[⟨1,13,6⟩,⟨0,26,9⟩,⟨0,26,10⟩,⟨0,26,11⟩,⟨0,27,0⟩,⟨0,27,1⟩,⟨0,27,2⟩,⟨1,13,7⟩],[⟨1,13,6⟩,⟨0,26,8⟩,⟨0,26,7⟩,⟨0,26,6⟩,⟨1,13,7⟩]],
[[⟨1,14,1⟩,⟨1,14,0⟩,⟨0,27,6⟩,⟨0,27,9⟩,⟨0,27,11⟩,⟨0,28,0⟩,⟨0,28,1⟩,⟨0,28,2⟩],[⟨1,13,8⟩,⟨0,27,3⟩,⟨0,27,8⟩,⟨0,28,3⟩,⟨3,0,7⟩,⟨2,4,2⟩],[⟨0,27,3⟩,⟨0,27,7⟩,⟨3,0,7⟩,⟨1,14,0⟩,⟨0,27,5⟩,⟨0,27,4⟩],[⟨1,13,8⟩,⟨0,27,3⟩,⟨1,14,1⟩,⟨2,4,2⟩],[⟨1,14,0⟩,⟨0,27,6⟩,⟨0,27,9⟩,⟨0,27,10⟩,⟨0,27,4⟩,⟨0,27,3⟩,⟨1,14,1⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block14_checked :
    (List.range' 42 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints14[n-42]?).getD []))=true := by decide +kernel
def hints15 : List (List (List Ref)) := [[[⟨1,14,2⟩,⟨0,28,4⟩,⟨0,28,5⟩,⟨0,28,6⟩,⟨0,28,7⟩,⟨0,28,8⟩,⟨0,28,9⟩,⟨1,14,3⟩]],
[[⟨1,14,6⟩,⟨1,14,5⟩,⟨0,28,11⟩,⟨0,29,2⟩,⟨0,29,3⟩,⟨0,29,4⟩,⟨0,29,5⟩,⟨0,29,6⟩],[⟨1,14,4⟩,⟨0,28,10⟩,⟨0,29,1⟩,⟨0,29,7⟩,⟨3,0,8⟩,⟨2,4,3⟩],[⟨1,14,4⟩,⟨0,28,10⟩,⟨0,29,0⟩,⟨3,0,8⟩,⟨2,4,3⟩],[⟨1,14,4⟩,⟨0,28,10⟩,⟨1,14,6⟩,⟨2,4,3⟩]],
[[⟨1,14,7⟩,⟨0,29,10⟩,⟨0,29,9⟩,⟨0,29,8⟩,⟨1,15,0⟩],[⟨2,4,4⟩,⟨1,14,7⟩,⟨0,29,10⟩,⟨1,14,8⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block15_checked :
    (List.range' 45 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints15[n-45]?).getD []))=true := by decide +kernel
def hints16 : List (List (List Ref)) := [[[⟨1,15,4⟩,⟨1,15,2⟩,⟨0,30,1⟩,⟨0,30,2⟩,⟨0,30,3⟩,⟨0,30,4⟩,⟨0,30,5⟩,⟨0,30,6⟩],[⟨1,15,1⟩,⟨0,29,11⟩,⟨1,15,4⟩,⟨1,15,2⟩,⟨0,30,0⟩,⟨1,15,3⟩],[⟨2,4,5⟩,⟨1,15,2⟩,⟨0,30,0⟩,⟨1,15,3⟩]],
[[⟨1,15,7⟩,⟨1,15,6⟩,⟨0,30,11⟩,⟨0,31,3⟩,⟨0,31,5⟩,⟨0,31,6⟩,⟨0,31,7⟩,⟨0,31,8⟩],[⟨1,15,5⟩,⟨0,30,7⟩,⟨1,15,7⟩,⟨2,5,0⟩],[⟨0,31,7⟩,⟨0,31,8⟩,⟨0,31,0⟩,⟨0,31,9⟩,⟨0,31,1⟩,⟨0,31,2⟩,⟨0,31,3⟩,⟨0,31,5⟩,⟨0,31,6⟩],[⟨0,30,8⟩,⟨0,31,7⟩,⟨0,31,8⟩,⟨1,15,7⟩,⟨1,15,6⟩,⟨0,30,10⟩,⟨0,30,9⟩],[⟨1,15,5⟩,⟨0,30,8⟩,⟨0,31,7⟩,⟨0,31,8⟩,⟨1,15,7⟩,⟨2,5,0⟩],[⟨0,30,8⟩,⟨0,31,7⟩,⟨0,31,8⟩,⟨0,31,0⟩,⟨0,31,9⟩,⟨0,31,1⟩,⟨0,31,2⟩,⟨0,31,3⟩,⟨0,31,4⟩,⟨0,30,9⟩]],
[[⟨1,16,1⟩,⟨1,16,0⟩,⟨0,32,0⟩,⟨0,32,5⟩,⟨0,32,6⟩,⟨0,32,7⟩,⟨0,32,8⟩,⟨0,32,9⟩],[⟨1,15,8⟩,⟨0,31,10⟩,⟨1,16,1⟩,⟨2,5,1⟩],[⟨1,15,8⟩,⟨0,31,11⟩,⟨0,32,8⟩,⟨0,32,9⟩,⟨1,16,1⟩,⟨2,5,1⟩],[⟨0,32,0⟩,⟨0,32,5⟩,⟨0,32,6⟩,⟨0,32,7⟩,⟨0,32,8⟩,⟨0,32,9⟩,⟨0,32,1⟩,⟨0,32,10⟩,⟨0,32,2⟩],[⟨0,32,1⟩,⟨0,32,10⟩,⟨0,32,3⟩,⟨0,32,4⟩,⟨0,32,5⟩,⟨0,32,6⟩,⟨0,32,7⟩,⟨0,32,8⟩,⟨0,32,9⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block16_checked :
    (List.range' 48 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints16[n-48]?).getD []))=true := by decide +kernel
def hints17 : List (List (List Ref)) := [[[⟨0,33,4⟩,⟨0,33,5⟩,⟨1,16,4⟩,⟨1,16,3⟩,⟨0,33,0⟩,⟨0,33,1⟩,⟨0,33,2⟩,⟨0,33,3⟩],[⟨1,16,2⟩,⟨0,32,11⟩,⟨0,33,4⟩,⟨0,33,5⟩,⟨1,16,4⟩,⟨2,5,2⟩]],
[[⟨1,16,5⟩,⟨0,33,6⟩,⟨1,16,6⟩,⟨2,5,3⟩]],
[[⟨1,16,7⟩,⟨0,33,9⟩,⟨0,33,8⟩,⟨0,33,7⟩,⟨1,17,0⟩],[⟨2,5,4⟩,⟨1,16,7⟩,⟨0,33,9⟩,⟨1,16,8⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block17_checked :
    (List.range' 51 3).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints17[n-51]?).getD []))=true := by decide +kernel
def hints18 : List (List (List Ref)) := [[[⟨1,17,4⟩,⟨1,17,2⟩,⟨0,34,0⟩,⟨0,34,1⟩,⟨0,34,2⟩,⟨0,34,3⟩,⟨0,34,4⟩,⟨0,34,5⟩],[⟨1,17,1⟩,⟨0,33,10⟩,⟨1,17,4⟩,⟨1,17,2⟩,⟨0,33,11⟩,⟨1,17,3⟩],[⟨2,5,5⟩,⟨1,17,2⟩,⟨0,33,11⟩,⟨1,17,3⟩]]]
set_option maxRecDepth 25000 in
set_option maxHeartbeats 3500000 in
private theorem block18_checked :
    (List.range' 54 1).all (fun n => match table[n]? with
      | none=>false
      | some C=>cellOK n C ((hints18[n-54]?).getD []))=true := by decide +kernel
def hints : List (List (List Ref)) := hints0 ++ hints1 ++ hints2 ++ hints3 ++ hints4 ++ hints5 ++ hints6 ++ hints7 ++ hints8 ++ hints9 ++ hints10 ++ hints11 ++ hints12 ++ hints13 ++ hints14 ++ hints15 ++ hints16 ++ hints17 ++ hints18
def hintAt (n : Nat) : List (List Ref) :=
  if n<3 then (hints0[n-0]?).getD [] else
  if n<6 then (hints1[n-3]?).getD [] else
  if n<9 then (hints2[n-6]?).getD [] else
  if n<12 then (hints3[n-9]?).getD [] else
  if n<15 then (hints4[n-12]?).getD [] else
  if n<18 then (hints5[n-15]?).getD [] else
  if n<21 then (hints6[n-18]?).getD [] else
  if n<24 then (hints7[n-21]?).getD [] else
  if n<27 then (hints8[n-24]?).getD [] else
  if n<30 then (hints9[n-27]?).getD [] else
  if n<33 then (hints10[n-30]?).getD [] else
  if n<36 then (hints11[n-33]?).getD [] else
  if n<39 then (hints12[n-36]?).getD [] else
  if n<42 then (hints13[n-39]?).getD [] else
  if n<45 then (hints14[n-42]?).getD [] else
  if n<48 then (hints15[n-45]?).getD [] else
  if n<51 then (hints16[n-48]?).getD [] else
  if n<54 then (hints17[n-51]?).getD [] else
  if n<57 then (hints18[n-54]?).getD [] else
  []

def dispatchOK (n : Nat) : Bool :=
  match table[n]? with
  | none=>false
  | some C=>cellOK n C (hintAt n)

theorem exact_dispatch (n : Nat) (h : n<55) : dispatchOK n=true := by

  by_cases u0 : n<3
  · have hn : n∈List.range' 0 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_pos u0] using List.all_eq_true.mp block0_checked n hn
  by_cases u1 : n<6
  · have hn : n∈List.range' 3 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_pos u1] using List.all_eq_true.mp block1_checked n hn
  by_cases u2 : n<9
  · have hn : n∈List.range' 6 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_pos u2] using List.all_eq_true.mp block2_checked n hn
  by_cases u3 : n<12
  · have hn : n∈List.range' 9 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_pos u3] using List.all_eq_true.mp block3_checked n hn
  by_cases u4 : n<15
  · have hn : n∈List.range' 12 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_pos u4] using List.all_eq_true.mp block4_checked n hn
  by_cases u5 : n<18
  · have hn : n∈List.range' 15 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_pos u5] using List.all_eq_true.mp block5_checked n hn
  by_cases u6 : n<21
  · have hn : n∈List.range' 18 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_pos u6] using List.all_eq_true.mp block6_checked n hn
  by_cases u7 : n<24
  · have hn : n∈List.range' 21 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_pos u7] using List.all_eq_true.mp block7_checked n hn
  by_cases u8 : n<27
  · have hn : n∈List.range' 24 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_pos u8] using List.all_eq_true.mp block8_checked n hn
  by_cases u9 : n<30
  · have hn : n∈List.range' 27 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_pos u9] using List.all_eq_true.mp block9_checked n hn
  by_cases u10 : n<33
  · have hn : n∈List.range' 30 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_neg u9,if_pos u10] using List.all_eq_true.mp block10_checked n hn
  by_cases u11 : n<36
  · have hn : n∈List.range' 33 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_neg u9,if_neg u10,if_pos u11] using List.all_eq_true.mp block11_checked n hn
  by_cases u12 : n<39
  · have hn : n∈List.range' 36 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_neg u9,if_neg u10,if_neg u11,if_pos u12] using List.all_eq_true.mp block12_checked n hn
  by_cases u13 : n<42
  · have hn : n∈List.range' 39 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_neg u9,if_neg u10,if_neg u11,if_neg u12,if_pos u13] using List.all_eq_true.mp block13_checked n hn
  by_cases u14 : n<45
  · have hn : n∈List.range' 42 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_neg u9,if_neg u10,if_neg u11,if_neg u12,if_neg u13,if_pos u14] using List.all_eq_true.mp block14_checked n hn
  by_cases u15 : n<48
  · have hn : n∈List.range' 45 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_neg u9,if_neg u10,if_neg u11,if_neg u12,if_neg u13,if_neg u14,if_pos u15] using List.all_eq_true.mp block15_checked n hn
  by_cases u16 : n<51
  · have hn : n∈List.range' 48 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_neg u9,if_neg u10,if_neg u11,if_neg u12,if_neg u13,if_neg u14,if_neg u15,if_pos u16] using List.all_eq_true.mp block16_checked n hn
  by_cases u17 : n<54
  · have hn : n∈List.range' 51 3 := List.mem_range'_1.2 ⟨by omega,by omega⟩
    simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_neg u9,if_neg u10,if_neg u11,if_neg u12,if_neg u13,if_neg u14,if_neg u15,if_neg u16,if_pos u17] using List.all_eq_true.mp block17_checked n hn
  have hn : n∈List.range' 54 1 := List.mem_range'_1.2 ⟨by omega,by omega⟩
  have u18 : n<57 := by omega
  simpa only [dispatchOK,hintAt,if_neg u0,if_neg u1,if_neg u2,if_neg u3,if_neg u4,if_neg u5,if_neg u6,if_neg u7,if_neg u8,if_neg u9,if_neg u10,if_neg u11,if_neg u12,if_neg u13,if_neg u14,if_neg u15,if_neg u16,if_neg u17,if_pos u18] using List.all_eq_true.mp block18_checked n hn

theorem every_directed_arc {n : Nat} (h : n<55) {C : LiteralLeaf} (hc : table[n]?=some C)
    {w : LiteralWalk} (hw : w∈C.arcs) {e : LiteralStep} (he : e∈w.steps) :
    ∃ r d, lookup r=some d ∧ descriptorOK n r.kind C.geometry.divisor e d=true := by
  have H := exact_dispatch n h
  unfold dispatchOK at H
  rw [hc] at H
  exact one_arc_link H hw he

theorem total_occurrences : (table.flatMap (fun c=>c.arcs.flatMap (·.steps))).length=940 := by decide +kernel

end A023393UnifiedArcDispatch
#print axioms A023393UnifiedArcDispatch.exact_dispatch
#print axioms A023393UnifiedArcDispatch.every_directed_arc
#print axioms A023393UnifiedArcDispatch.total_occurrences

