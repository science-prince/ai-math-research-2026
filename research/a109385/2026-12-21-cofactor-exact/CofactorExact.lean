import Std

namespace CofactorExact

def eval : List Nat → Nat → Nat
  | [], _ => 0
  | a :: p, t => a + t * eval p t

def coefLe : List Nat → List Nat → Bool
  | [], [] => true
  | a :: p, b :: q => decide (a ≤ b) && coefLe p q
  | _, _ => false

theorem eval_mono {p q : List Nat} (h : coefLe p q = true) (t : Nat) :
    eval p t ≤ eval q t := by
  induction p generalizing q with
  | nil =>
    cases q <;> simp_all [eval, coefLe]
  | cons a p ih =>
    cases q with
    | nil => simp [coefLe] at h
    | cons b q =>
      simp only [coefLe, Bool.and_eq_true, decide_eq_true_eq] at h
      exact Nat.add_le_add h.1 (Nat.mul_le_mul_left t (ih h.2))

def pAdd : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: pAdd p q

theorem eval_add (p q : List Nat) (t : Nat) :
    eval (pAdd p q) t = eval p t + eval q t := by
  induction p generalizing q with
  | nil => simp [pAdd, eval]
  | cons a p ih =>
    cases q <;> simp [pAdd, eval, ih, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm]

theorem eval_scale (p : List Nat) (a t : Nat) :
    eval (p.map (a * ·)) t = a * eval p t := by
  induction p with
  | nil => simp [eval]
  | cons b p ih =>
    simp [eval, ih, Nat.mul_add, Nat.mul_left_comm]

def mulLine (p : List Nat) (a b : Nat) : List Nat :=
  pAdd (p.map (a * ·)) (0 :: p.map (b * ·))

theorem eval_mulLine (p : List Nat) (a b t : Nat) :
    eval (mulLine p a b) t = (a + t*b) * eval p t := by
  simp [mulLine, eval_add, eval_scale, eval, Nat.add_mul, Nat.mul_assoc]

def prodLines : List (Nat × Nat) → List Nat
  | [] => [1]
  | (a,b) :: ps => mulLine (prodLines ps) a b

theorem eval_prodLines (ps : List (Nat × Nat)) (t : Nat) :
    eval (prodLines ps) t = (ps.map (fun (a,b) => a+t*b)).prod := by
  induction ps with
  | nil => simp [eval, prodLines]
  | cons ab ps ih =>
    rcases ab with ⟨a,b⟩
    simp [prodLines, eval_mulLine, ih]

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def balanced (m : Nat) := [m/3,(m+1)/3,(m+2)/3]
def endSplit (m : Nat) :=
  let B := (m+1)/2-1
  [B/2,(B+1)/2,m-B]

def blocks (x d : Nat) : List (Nat × Nat) :=
  (List.range d).map (fun i => (x+i+1,d))

def ratios (m : Nat) :
    List (Nat × Nat) × List (Nat × Nat) :=
  let k := m/3
  ((balanced m).flatMap (fun x => blocks x 4) ++ [(k+5,4),(k+6,4),(k,4)],
    (List.zip (endSplit m) [3,3,6]).flatMap (fun (x,d) => blocks x d)
      ++ [(k+1,4),(k+2,4),(k+4,4)])

-- The base inequality is cross-multiplied, so there is no exact-division burden.
def baseCheck (m : Nat) : Bool :=
  let k := m/3
  decide (8*(k+1)*(k+2)*((balanced m).map fact).prod <
    k*((endSplit m).map fact).prod)

def stepCheck (m : Nat) : Bool :=
  let (p,q) := ratios m
  coefLe (prodLines p) (prodLines q)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem baseTable : ∀ i : Fin 12, baseCheck (90+i.val) = true := by decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem stepTable : ∀ i : Fin 12, stepCheck (90+i.val) = true := by decide

theorem allPolynomialSteps (i : Fin 12) (t : Nat) :
    let (p,q) := ratios (90+i.val)
    (p.map (fun (a,b) => a+t*b)).prod ≤ (q.map (fun (a,b) => a+t*b)).prod := by
  dsimp only
  rw [← eval_prodLines, ← eval_prodLines]
  exact eval_mono (stepTable i) t

theorem nearPower (q : Nat) : 8*(4*(q+1)+1) < 3*4^(q+2) := by
  induction q with
  | zero => decide
  | succ q ih =>
    calc
      8 * (4*(q+1+1)+1) ≤ 4 * (8*(4*(q+1)+1)) := by omega
      _ < 4 * (3*4^(q+2)) := by omega
      _ = 3 * 4^(q+1+2) := by
        have h : 4^(q+1+2) = 4^(q+2)*4 := by
          exact Nat.pow_succ 4 (q+2)
        rw [h]
        simp only [Nat.mul_comm, Nat.mul_left_comm]

#print axioms baseTable
#print axioms stepTable
#print axioms allPolynomialSteps
#print axioms nearPower
end CofactorExact
