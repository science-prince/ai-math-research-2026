import V804CoarseInventory

namespace A023393CompactUniform
open Set A023393LiteralCover A023393CoarseCycles A023393CoarseRefinement A023393CoarseInventory
open A023393LiteralChartOrders
noncomputable section

inductive Plan where
  | order (i : Fin 7)
  | radial
  | cycle (start : Nat) (steps : List Nat)
  | split (i : Fin 7) (cut : Nat) (left right : Plan)
  | unresolved

def step (B : RadiusBox) (C : ChartPair) (src dst ticks : Nat) : Step :=
  let i := min src dst
  let j := max src dst
  ⟨⟨src,dst, !(orderOK C ⟨src,dst,false,#[],0⟩)⟩,⟨lo B i,min (hi B i) (hi B j),hi B j,ticks⟩⟩

def decodeWalk (B : RadiusBox) (C : ChartPair) (start : Nat) : List Nat→List Step
  | [] => []
  | e::es => step B C start (e/500001) (e%500001) :: decodeWalk B C (e/500001) es

def execution (B : RadiusBox) (C : ChartPair) (start : Nat) (code : List Nat) : Witness :=
  ⟨B,C,start,decodeWalk B C start code⟩

def checked (C : ChartPair) (input : RadiusBox) : Plan→Bool
  | .order i => let B := normalize input; decide (B.hi i<B.lo i)
  | .radial => let B := normalize input; decide ((B.hi 0)^2+(B.hi 1)^2<4000000)
  | .cycle a es => witnessOK (execution (normalize input) C a es)
  | .split i k l r => let B := normalize input
    checked C (leftBox B i k) l && checked C (rightBox B i k) r
  | .unresolved => false

theorem compact_closed {B C m θ} (P : Pose B C m θ) {r : Plan}
    (H : checked C B r=true) : False := by
  induction r generalizing B with
  | order i =>
    exact bad_coordinate (normalized_pose P)
      (of_decide_eq_true (show decide ((normalize B).hi i<(normalize B).lo i)=true from H))
  | radial =>
    exact radial_root_infeasible (normalized_pose P)
      (of_decide_eq_true
        (show decide (((normalize B).hi 0)^2+((normalize B).hi 1)^2<4000000)=true from H))
  | cycle start es =>
    exact literal_witness_infeasible H (normalized_pose P)
  | split i k l r il ir =>
    have A := Bool.and_eq_true_iff.mp (show
      (checked C (leftBox (normalize B) i k) l && checked C (rightBox (normalize B) i k) r)=true from H)
    rcases closed_pose_split (normalized_pose P) i k with F|F
    · exact il F A.1
    · exact ir F A.2
  | unresolved => contradiction

def almostFull (b : Fin 6) (q : Fin 36) : Bool :=
  decide (b=1 ∧ q.val ∈ ([28,29,34,35]:List Nat))

def middleAt (i : Fin 6) : RadiusBox :=
  let b := rawAt i
  ⟨fun a => if a=6 then 3785 else b.lo a,fun a =>
    if a=2 then 3031 else if a=3 then 3090 else if a=4 ∨ a=5 then 3183
    else if a=6 then 3793 else b.hi a⟩

end
end A023393CompactUniform
#print axioms A023393CompactUniform.compact_closed
