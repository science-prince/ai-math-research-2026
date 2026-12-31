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

end Cubic645DiscreteRow
