import Mathlib.Tactic

namespace PhaseDecompIsolationSix
def phaseTop {I : Type} (j : Nat) (phase : I→ Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (6-j≤ phase i))

def phaseBottom {I : Type} (j : Nat) (phase : I→ Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (phase i< j))

def phaseDelta {I : Type} (j : Nat) (phase coord : I→ Nat) (xs : List I) : Int :=
  ((phaseTop j phase xs).map coord).sum - (((phaseBottom j phase xs).map coord).sum:Int)

def phaseWeighted {I : Type} (phase coord : I→ Nat) (xs : List I) : Int :=
  (xs.map (fun i=>(2*(phase i:Int)-5)*(coord i:Int))).sum

theorem six_phase_decomp {I : Type} (phase coord : I→ Nat) (xs : List I)
    (lt6 : ∀ i∈ xs, phase i< 6) :
    phaseWeighted phase coord xs =
      2*phaseDelta 1 phase coord xs+2*phaseDelta 2 phase coord xs+phaseDelta 3 phase coord xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := lt6 x (List.mem_cons_self ..)
    have step := ih (fun i hi=>lt6 i (List.mem_cons_of_mem _ hi))
    have split : phase x=0∨ phase x=1∨ phase x=2∨ phase x=3∨ phase x=4∨ phase x=5 := by omega
    rcases split with h0|h0|h0|h0|h0|h0 <;>
      simp only [phaseWeighted,phaseDelta,phaseTop,phaseBottom,List.map_cons,List.sum_cons,
        List.filter_cons,h0,Int.natCast_add] at step ⊢ <;>
      simp at step ⊢ <;> first | omega | linarith only [step]

#print axioms six_phase_decomp
end PhaseDecompIsolationSix

namespace PhaseDecompIsolationFive
def phaseTop {I : Type} (j : Nat) (phase : I→ Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (5-j≤ phase i))

def phaseBottom {I : Type} (j : Nat) (phase : I→ Nat) (xs : List I) : List I :=
  xs.filter (fun i=>decide (phase i< j))

def phaseDelta {I : Type} (j : Nat) (phase coord : I→ Nat) (xs : List I) : Int :=
  ((phaseTop j phase xs).map coord).sum - (((phaseBottom j phase xs).map coord).sum:Int)

def phaseWeighted {I : Type} (phase coord : I→ Nat) (xs : List I) : Int :=
  (xs.map (fun i=>((phase i:Int)-2)*(coord i:Int))).sum

theorem five_phase_decomp {I : Type} (phase coord : I→ Nat) (xs : List I)
    (lt5 : ∀ i∈ xs, phase i< 5) :
    phaseWeighted phase coord xs =
      phaseDelta 1 phase coord xs+phaseDelta 2 phase coord xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := lt5 x (List.mem_cons_self ..)
    have step := ih (fun i hi=>lt5 i (List.mem_cons_of_mem _ hi))
    have split : phase x=0∨ phase x=1∨ phase x=2∨ phase x=3∨ phase x=4 := by omega
    rcases split with h0|h0|h0|h0|h0 <;>
      simp only [phaseWeighted,phaseDelta,phaseTop,phaseBottom,List.map_cons,List.sum_cons,
        List.filter_cons,h0] at step ⊢ <;>
      simp at step ⊢ <;> first | omega | linarith only [step]

#print axioms five_phase_decomp
end PhaseDecompIsolationFive
