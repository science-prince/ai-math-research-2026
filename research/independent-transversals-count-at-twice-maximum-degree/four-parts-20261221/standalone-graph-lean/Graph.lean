import Count
open Dense4 FourFiniteCount

namespace FourFinGraph

abbrev V (m : Nat) := Fin 4 × Fin m
abbrev Adj (m : Nat) := V m → V m → Bool

def fsum (f : Fin m → Nat) : Nat := (List.ofFn f).sum

theorem natSum_restart (n : Nat) (f : Nat → Nat) :
    natSum f (n+1) = f 0 + natSum (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [natSum]
  | succ n ih =>
    rw [natSum, ih, natSum]
    omega

theorem natSum_ofFn (n : Nat) (f : Nat → Nat) :
    natSum f n = fsum (fun i : Fin n => f i.val) := by
  induction n generalizing f with
  | zero => simp [natSum, fsum]
  | succ n ih =>
    rw [natSum_restart, ih]
    unfold fsum
    rw [List.ofFn_succ]
    rfl

def lift (f : Fin m → Fin m → Bool) (x y : Nat) : Bool :=
  if hx : x < m then
    if hy : y < m then f ⟨x,hx⟩ ⟨y,hy⟩ else false
  else false

theorem lift_on {m : Nat} (f : Fin m → Fin m → Bool) (x y : Fin m) :
    lift f x.val y.val = f x y := by simp [lift,x.isLt,y.isLt]

def panel (G : Adj m) : Box where
  a := lift (fun x y => G (0,x) (1,y))
  b := lift (fun x y => G (0,x) (2,y))
  c := lift (fun x y => G (0,x) (3,y))
  d := lift (fun x y => G (1,x) (2,y))
  e := lift (fun x y => G (1,x) (3,y))
  f := lift (fun x y => G (2,x) (3,y))

def blockDegree (G : Adj m) (v : V m) (j : Fin 4) : Nat :=
  fsum (fun y : Fin m => flag (G v (j,y)))

def fullDegree (G : Adj m) (v : V m) : Nat :=
  fsum (fun j : Fin 4 => blockDegree G v j)

theorem fullDegree_four (G : Adj m) (v : V m) :
    fullDegree G v = blockDegree G v 0 + blockDegree G v 1
      + blockDegree G v 2 + blockDegree G v 3 := by
  unfold fullDegree fsum
  simp only [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil]
  have h1 : (Fin.succ (0 : Fin 3) : Fin 4) = 1 := by decide
  have h2 : (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 := by decide
  have h3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 := by decide
  rw [h1, h2, h3]
  omega

theorem row_degree (G : Adj m) (i j : Fin 4) (x : Fin m) :
    rowDegree m (lift (fun a b => G (i,a) (j,b))) x.val =
      blockDegree G (i,x) j := by
  unfold rowDegree blockDegree
  rw [natSum_ofFn]
  simp only [lift_on]

theorem col_degree (G : Adj m) (hs : ∀ v w, G v w = G w v) (i j : Fin 4) (y : Fin m) :
    colDegree m (lift (fun a b => G (i,a) (j,b))) y.val =
      blockDegree G (j,y) i := by
  unfold colDegree blockDegree
  rw [natSum_ofFn]
  simp only [lift_on]
  congr 1
  funext x
  rw [hs (i,x) (j,y)]

def independent (G : Adj m) (x y z w : Fin m) : Bool :=
   !(G (0,x) (1,y) || G (0,x) (2,z) || G (0,x) (3,w) ||
      G (1,y) (2,z) || G (1,y) (3,w) || G (2,z) (3,w))

def orderedIndependentCount (G : Adj m) : Nat :=
   fsum (fun x => fsum (fun y => fsum (fun z => fsum (fun w =>
      flag (independent G x y z w)))))

theorem count_agrees (G : Adj m) :
    independentCount m (panel G) = orderedIndependentCount G := by
  unfold independentCount orderedIndependentCount
  simp only [natSum_ofFn, B, panel, lift_on, independent]

theorem count_four_fin (d : Nat) (hd : 0 < d) (G : Adj (2*d))
    (hs : ∀ v w, G v w = G w v)
    (h : ∀ v, fullDegree G v ≤ d) :
    2*d^4 ≤ orderedIndependentCount G := by
  rw [← count_agrees]
  apply four_count d hd
  · intro x hx
    let i : Fin (2*d) := ⟨x,hx⟩
    change rowDegree (2*d) (lift (fun x y => G (0,x) (1,y))) i.val
      + rowDegree (2*d) (lift (fun x y => G (0,x) (2,y))) i.val
      + rowDegree (2*d) (lift (fun x y => G (0,x) (3,y))) i.val ≤ d
    rw [row_degree,row_degree,row_degree]
    have H := h (0,i)
    rw [fullDegree_four] at H
    omega
  · intro x hx
    let i : Fin (2*d) := ⟨x,hx⟩
    change colDegree (2*d) (lift (fun x y => G (0,x) (1,y))) i.val
      + rowDegree (2*d) (lift (fun x y => G (1,x) (2,y))) i.val
      + rowDegree (2*d) (lift (fun x y => G (1,x) (3,y))) i.val ≤ d
    rw [col_degree G hs,row_degree,row_degree]
    have H := h (1,i)
    rw [fullDegree_four] at H
    omega
  · intro x hx
    let i : Fin (2*d) := ⟨x,hx⟩
    change colDegree (2*d) (lift (fun x y => G (0,x) (2,y))) i.val
      + colDegree (2*d) (lift (fun x y => G (1,x) (2,y))) i.val
      + rowDegree (2*d) (lift (fun x y => G (2,x) (3,y))) i.val ≤ d
    rw [col_degree G hs,col_degree G hs,row_degree]
    have H := h (2,i)
    rw [fullDegree_four] at H
    omega
  · intro x hx
    let i : Fin (2*d) := ⟨x,hx⟩
    change colDegree (2*d) (lift (fun x y => G (0,x) (3,y))) i.val
      + colDegree (2*d) (lift (fun x y => G (1,x) (3,y))) i.val
      + colDegree (2*d) (lift (fun x y => G (2,x) (3,y))) i.val ≤ d
    rw [col_degree G hs,col_degree G hs,col_degree G hs]
    have H := h (3,i)
    rw [fullDegree_four] at H
    omega

end FourFinGraph
#print axioms FourFinGraph.count_four_fin
