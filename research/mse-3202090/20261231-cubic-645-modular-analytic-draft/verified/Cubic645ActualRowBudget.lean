import Cubic645EndpointNumerics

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
