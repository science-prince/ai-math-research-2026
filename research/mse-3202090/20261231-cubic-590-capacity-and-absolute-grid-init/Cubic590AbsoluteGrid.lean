import Init

namespace Cubic590AbsoluteGrid

def absGrid (n j : Nat) : Nat :=
  (2*(j:Int)-((n:Int)-1)).natAbs
def absSum (n : Nat) : Nat :=
  ((List.range n).map (absGrid n)).sum

theorem translated_inner (n j : Nat) : absGrid (n+2) (j+1)=absGrid n j := by
  unfold absGrid
  congr 1
  omega

theorem left_endpoint (n : Nat) : absGrid (n+2) 0=n+1 := by
  change (2*((0:Nat):Int)-(((n+2:Nat):Int)-1)).natAbs=n+1
  rw [show 2*((0:Nat):Int)-(((n+2:Nat):Int)-1)=-((n+1:Nat):Int) by omega,Int.natAbs_neg]
  rfl

theorem right_endpoint (n : Nat) : absGrid (n+2) (n+1)=n+1 := by
  unfold absGrid
  rw [show 2*((n+1:Nat):Int)-(((n+2:Nat):Int)-1)=((n+1:Nat):Int) by omega]
  rfl

theorem absSum_step (n : Nat) : absSum (n+2)=absSum n+2*(n+1) := by
  unfold absSum
  rw [List.range_succ_eq_map (n:=n+1),List.range_succ (n:=n)]
  rw [List.map_cons,List.sum_cons,List.map_map,List.map_append,List.sum_append]
  have eq : (List.range n).map (absGrid (n+2) ∘ Nat.succ) =
            (List.range n).map (absGrid n) :=
    List.map_congr_left (fun j _ => translated_inner n j)
  rw [eq,left_endpoint]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    Function.comp_def,right_endpoint]
  omega

theorem absSum_even (k : Nat) : 2*absSum (2*k)=(2*k)*(2*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,absSum_step]
    grind only

theorem absSum_odd (k : Nat) : 2*absSum (2*k+1)+1=(2*k+1)*(2*k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega,absSum_step]
    grind only

theorem exact_absolute_moment (n : Nat) : 2*absSum n+n%2=n*n := by
  let k := n/2
  have cases : n=2*k∨n=2*k+1 := by dsimp [k]; omega
  rcases cases with H|H
  · rw [H,show (2*k)%2=0 by omega,Nat.add_zero]
    exact absSum_even k
  · rw [H,show (2*k+1)%2=1 by omega]
    exact absSum_odd k

theorem absolute_moment_two_sided (n : Nat) :
    n*(n-1)≤2*absSum n ∧ 2*absSum n≤n*n := by
  have h := exact_absolute_moment n
  have u : 2*absSum n≤n*n := by omega
  refine ⟨?_,u⟩
  cases n with
  | zero => decide
  | succ n =>
    have q := Nat.mul_add (n+1) n 1
    rw [Nat.mul_one] at q
    change (n+1)*n≤2*absSum (n+1)
    omega

private theorem sum_replicate_parts (n a : Nat) : (List.replicate n a).sum=n*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem replicate_factor (xs : List Nat) (times : Nat) :
    (xs.flatMap (List.replicate times)).sum=times*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.sum_append,sum_replicate_parts,ih,
      List.sum_cons,Nat.mul_add]

theorem rectangular_absolute_moment (R S : Nat) :
    let X := (((List.range R).map (absGrid R)).flatMap (List.replicate S)).sum
    S*R*(R-1)≤2*X ∧ 2*X≤S*R*R := by
  dsimp
  rw [replicate_factor]
  change S*R*(R-1)≤2*(S*absSum R) ∧ 2*(S*absSum R)≤S*R*R
  have I := absolute_moment_two_sided R
  have left := Nat.mul_le_mul_left S I.1
  have right := Nat.mul_le_mul_left S I.2
  grind only

theorem mean_bound_numeric (R : Nat) (h : 35≤R) :
    68*R≤70*(R-1) := by omega

#print axioms absSum_step
#print axioms absSum_even
#print axioms absSum_odd
#print axioms exact_absolute_moment
#print axioms absolute_moment_two_sided
#print axioms rectangular_absolute_moment
#print axioms mean_bound_numeric

end Cubic590AbsoluteGrid
