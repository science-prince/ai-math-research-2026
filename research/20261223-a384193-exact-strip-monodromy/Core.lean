import Init

namespace StripMonodromy

def rule (a b c e : Bool) : Bool :=
  a ^^ decide (b.toNat + c.toNat + e.toNat = 1)

structure Gate where
  live : Bool
  offset : Bool
  deriving DecidableEq

def Gate.run (g : Gate) (x : Bool) : Bool := (x && g.live) ^^ g.offset

def fromInputs (a c e : Bool) : Gate := ⟨!(c && e), a ^^ c ^^ e⟩

theorem local_affine (a b c e : Bool) :
    (fromInputs a c e).run b = rule a b c e := by
  cases a <;> cases b <;> cases c <;> cases e <;> decide

def identity : Gate := ⟨true,false⟩

def after (g f : Gate) : Gate :=
  ⟨f.live && g.live, (f.offset && g.live) ^^ g.offset⟩

theorem after_run (g f : Gate) (x : Bool) :
    (after g f).run x = g.run (f.run x) := by
  rcases g with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> decide

theorem identity_run (x : Bool) : identity.run x = x := by cases x <;> decide

theorem after_assoc (g f e : Gate) :
    after g (after f e) = after (after g f) e := by
  rcases g with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  rcases e with ⟨h,k⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases h <;> cases k <;> decide

def roll : List Gate → Gate
  | [] => identity
  | g::gs => after (roll gs) g

def unroll (x : Bool) : List Gate → Bool
  | [] => x
  | g::gs => unroll (g.run x) gs

theorem roll_run (gs : List Gate) (x : Bool) :
    (roll gs).run x = unroll x gs := by
  induction gs generalizing x with
  | nil => exact identity_run x
  | cons g gs ih => simp only [roll, after_run, unroll, ih]

theorem live_all (gs : List Gate) :
    (roll gs).live = gs.all (fun g => g.live) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (g.live && (roll gs).live) = (g.live && gs.all (fun g => g.live))
    rw [ih]

theorem all_live_xor (gs : List Gate) (h : gs.all (fun g => g.live) = true) :
    (roll gs).offset = gs.foldr (fun g b => g.offset ^^ b) false := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h' : (g.live && gs.all (fun g => g.live)) = true := h
    obtain ⟨_, hg⟩ := Bool.and_eq_true_iff.mp h'
    change ((g.offset && (roll gs).live) ^^ (roll gs).offset) =
      (g.offset ^^ gs.foldr (fun f b => f.offset ^^ b) false)
    rw [live_all, hg, ih hg]
    simp

theorem constant_of_reset (gs : List Gate)
    (h : gs.all (fun g => g.live) = false) (x y : Bool) :
    unroll x gs = unroll y gs := by
  rw [← roll_run, ← roll_run]
  simp [Gate.run, live_all, h]

theorem after_reset_is_fixed (g : Gate) (x : Bool) (h : g.live = false) :
    g.run (g.run x) = g.run x := by simp [Gate.run,h]

theorem no_reset_id (g : Gate) (x : Bool)
    (h : g.live = true) (k : g.offset = false) :
    g.run x = x := by simp [Gate.run,h,k]

theorem no_reset_flip (g : Gate) (x : Bool)
    (h : g.live = true) (k : g.offset = true) :
    g.run x = !x := by cases x <;> simp [Gate.run,h,k]

theorem repeat_block_period_two (g : Gate) (x : Bool) :
    g.run (g.run (g.run x)) = g.run x := by
  rcases g with ⟨a,b⟩
  cases a <;> cases b <;> cases x <;> decide

theorem unroll_append (gs hs : List Gate) (x : Bool) :
    unroll x (gs ++ hs) = unroll (unroll x gs) hs := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih (g.run x)

theorem roll_block_reset_or_id (gs : List Gate) (h : ¬((roll gs).live = true ∧ (roll gs).offset = true))
    (x : Bool) : unroll (unroll x gs) gs = unroll x gs := by
  rw [← roll_run, ← roll_run]
  cases hl : (roll gs).live with
  | false => exact after_reset_is_fixed _ _ hl
  | true =>
    have ho : (roll gs).offset = false := by
      cases hh : (roll gs).offset with
      | false => rfl
      | true => exact (h ⟨hl, hh⟩).elim
    exact no_reset_id _ _ hl ho

theorem roll_block_flip (gs : List Gate) (hl : (roll gs).live = true)
    (ho : (roll gs).offset = true) (x : Bool) :
    unroll (unroll x gs) gs = x ∧ unroll x gs ≠ x := by
  rw [← roll_run, ← roll_run, no_reset_flip _ (Gate.run (roll gs) x) hl ho,
    no_reset_flip _ x hl ho]
  cases x <;> decide

theorem forward_equal {α : Type} (u : Nat → α) (stepper : Nat → α → α) (T P : Nat)
    (h : ∀ t, u (t+1) = stepper t (u t))
    (per : ∀ t, T ≤ t → stepper (t+P) = stepper t)
    (eq : u (T+P) = u T) :
    ∀ k, u (T+k+P) = u (T+k) := by
  intro k
  induction k with
  | zero => simpa using eq
  | succ k ih =>
    rw [show T+(k+1)+P = T+k+P+1 by omega, show T+(k+1) = T+k+1 by omega,
      h, h, per _ (by omega), ih]

theorem disagreement_forces_transient {α : Type} (u : Nat → α) (P t : Nat)
    (hne : u (t+P) ≠ u t) :
    ∀ T, (∀ k, T ≤ k → u (k+P) = u k) → t < T := by
  intro T h
  by_cases k : T ≤ t
  · exact (hne (h _ k)).elim
  · omega

theorem Lsuffix_spatial_transfer (a : Nat → Nat → Bool) (T p : Nat)
    (h : ∀ t d, T ≤ t → d+p ≤ t → a t (d+p) = a t d)
    (d : Nat) : ∀ t, max T (d+p) ≤ t → a t (d+p) = a t d := by
  intro t ht
  exact h t d (by omega) (by omega)

#print axioms local_affine
#print axioms after_run
#print axioms identity_run
#print axioms after_assoc
#print axioms roll_run
#print axioms live_all
#print axioms all_live_xor
#print axioms constant_of_reset
#print axioms after_reset_is_fixed
#print axioms no_reset_id
#print axioms no_reset_flip
#print axioms repeat_block_period_two
#print axioms unroll_append
#print axioms roll_block_reset_or_id
#print axioms roll_block_flip
#print axioms forward_equal
#print axioms disagreement_forces_transient
#print axioms Lsuffix_spatial_transfer


def evenMask (D : Nat) : Nat :=
  (List.range (D+1)).foldl (fun w k => Nat.lor w (2^(2*k))) 0

def oddMask (D : Nat) : Nat :=
  (List.range D).foldl (fun w k => Nat.lor w (2^(2*k+1))) 0

def packedRow (D t d : Nat) (old : Array Nat) : Nat :=
  if d = 0 then 2^D else
  let a := old.getD (d-1) 0
  let b := old.getD d 0
  let c := if d < 2 then 0 else old.getD (d-2) 0
  let even := (t+1+d+D)%2 = 0
  let lo := if even then evenMask D else oddMask D
  let hi := if even then oddMask D else evenMask D
  let e := Nat.lor (Nat.land (Nat.shiftRight a 1) lo) (Nat.land (Nat.shiftLeft a 1) hi)
  Nat.xor a (Nat.xor (Nat.xor b c) (Nat.xor e (Nat.land (Nat.land b c) e)))

def packedStep (D t : Nat) (old : Array Nat) : Array Nat :=
  Array.ofFn (n := D+1) (fun d => packedRow D t d.val old)

theorem row_phase (D t p d : Nat) (h : p%2=0) (old : Array Nat) :
    packedRow D (t+p) d old = packedRow D t d old := by
  have hp : (t+p+1+d+D)%2 = (t+1+d+D)%2 := by omega
  simp [packedRow,hp]

theorem step_phase (D t p : Nat) (h : p%2=0) :
    packedStep D (t+p) = packedStep D t := by
  funext old
  unfold packedStep
  congr 1
  funext d
  exact row_phase _ _ _ _ h _

def trajectory (D : Nat) : Nat → Array Nat
  | 0 => Array.ofFn (n:=D+1) (fun i => if i.val = 0 then 2^D else 0)
  | t+1 => packedStep D t (trajectory D t)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem depth_eight_equivalence :
    trajectory 8 (17+32) = trajectory 8 17 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem depth_eight_full_min_period :
    trajectory 8 (17+16) ≠ trajectory 8 17 := by decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem depth_eight_last_bad :
    trajectory 8 (16+32) ≠ trajectory 8 16 := by decide

theorem depth_eight_perm (k : Nat) :
    trajectory 8 (17+k+32) = trajectory 8 (17+k) :=
  forward_equal (trajectory 8) (packedStep 8) 17 32
    (fun _ => rfl) (fun t _ => step_phase 8 t 32 (by decide))
    depth_eight_equivalence k

theorem depth_eight_preperiod_ge17 (T : Nat)
    (h : ∀ k, T ≤ k → trajectory 8 (k+32) = trajectory 8 k) :
    17 ≤ T := by
  have hl := disagreement_forces_transient (trajectory 8) 32 16
    depth_eight_last_bad T h
  omega

#print axioms row_phase
#print axioms step_phase
#print axioms depth_eight_equivalence
#print axioms depth_eight_full_min_period
#print axioms depth_eight_last_bad
#print axioms depth_eight_perm
#print axioms depth_eight_preperiod_ge17

end StripMonodromy
