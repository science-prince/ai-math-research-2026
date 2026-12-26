import Init
set_option autoImplicit false

namespace RepeatRoutes
abbrev Frame := List (Option (Nat × Bool))

def alph : List Nat := List.range 10
def entry (q : Frame) (d : Nat) : Option (Nat × Bool) := (q[d]?).getD none

def allowed (q : Frame) (d : Nat) : Bool :=
  decide (d < 10) &&
    (match entry q d with
     | none => true
     | some (a,_) => (a == d+1)) &&
    alph.all (fun c => !(entry q c == some (c+1,true)) || c == d)

def next (q : Frame) (d : Nat) : Frame :=
  alph.map fun c =>
    if c == d then some (1,(entry q c).isNone)
    else match entry q c with
      | none => none
      | some (a,p) => if a<c+1 then some (a+1,p) else none

def step (q : Frame) (d : Nat) : Option Frame :=
  if allowed q d then some (next q d) else none

def run (q : Frame) : List Nat → Option Frame
  | [] => some q
  | d::w => match step q d with
    | none => none
    | some v => run v w

def initial : Frame := List.replicate 10 none
def reset : Frame := some (1,false) :: List.replicate 9 none
def zeroPending : Frame := some (1,true) :: List.replicate 9 none
def tile (b : Bool) : List Nat :=
  if b then [2,0,0,2,0,0,0] else [0,0,0,0,0,0,0]

theorem run_append {u v w : Frame} {x y : List Nat}
    (hx : run u x = some v) (hy : run v y = some w) :
    run u (x++y) = some w := by
  induction x generalizing u with
  | nil =>
    have eq : u=v := Option.some.inj hx
    simpa [eq] using hy
  | cons d x ih =>
    cases hs : step u d with
    | none => simp [run, hs] at hx
    | some q =>
      simp only [List.cons_append, run, hs] at hx ⊢
      exact ih hx

theorem start_zeros : step initial 0 = some zeroPending ∧ step zeroPending 0 = some reset := by decide

theorem zero_cont (d : Nat) (hd : d<10) (hf : step zeroPending d ≠ none) : d=0 := by
  have k : (List.range 10).all (fun d => !(step zeroPending d).isSome || d==0) := by decide
  have hk := List.all_eq_true.1 k d (List.mem_range.2 hd)
  cases he : step zeroPending d <;> simp_all

theorem same_start_nonzero (d : Nat) (hd : d<10) (h : d≠0) :
    step initial d = step reset d := by
  have k : (List.range 10).all (fun d => d==0 || step initial d == step reset d) := by decide
  have hk := List.all_eq_true.1 k d (List.mem_range.2 hd)
  simpa [h] using hk

theorem prescribed_start :
    run initial [1,3,1,0,0,3,0,0,0,0] = some reset := by decide

theorem positive_exit : (step reset 1).isSome := by decide

theorem reset_tile (b : Bool) : run reset (tile b) = some reset := by
  cases b <;> decide

def pad : List Bool → List Nat
  | [] => []
  | b :: bs => tile b ++ pad bs

theorem pad_length (b : List Bool) : (pad b).length = 7*b.length := by
  induction b with
  | nil => decide
  | cons b bs ih =>
    have hl : (tile b).length=7 := by cases b <;> decide
    simp only [pad, List.length_append, hl, ih, List.length_cons]
    omega

theorem pad_digits (b : List Bool) : ∀ d ∈ pad b, d<10 := by
  induction b with
  | nil => simp [pad]
  | cons b bs ih =>
    intro d hd
    rcases List.mem_append.1 hd with h | h
    · cases b <;> simp [tile] at h <;> omega
    · exact ih d h

theorem reset_pad (b : List Bool) : run reset (pad b) = some reset := by
  induction b with
  | nil => rfl
  | cons c b ih => exact run_append (reset_tile c) ih

theorem tile_inj {a b : Bool} (h : tile a = tile b) : a=b := by
  cases a <;> cases b <;> simp_all [tile]

theorem pad_inj {a b : List Bool} (h : pad a = pad b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c b =>
      have hl := congrArg List.length h
      rw [pad_length,pad_length] at hl
      simp at hl
  | cons c a ih =>
    cases b with
    | nil =>
      have hl := congrArg List.length h
      rw [pad_length,pad_length] at hl
      simp at hl
    | cons d b =>
      have e := congrArg (List.take 7) h
      have f := congrArg (List.drop 7) h
      have hc : (tile c).length=7 := by cases c <;> decide
      have hd : (tile d).length=7 := by cases d <;> decide
      simp only [pad, List.take_left' hc, List.take_left' hd] at e
      simp only [pad, List.drop_left' hc, List.drop_left' hd] at f
      rw [tile_inj e, ih f]

def codes : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (codes n).map (false :: ·) ++ (codes n).map (true :: ·)

theorem codes_count (n : Nat) : (codes n).length = 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [codes, List.length_append, List.length_map, ih]
    rw [Nat.pow_succ, Nat.mul_two]

theorem codes_lengths (n : Nat) : ∀ b ∈ codes n, b.length=n := by
  induction n with
  | zero => simp [codes]
  | succ n ih =>
    intro b hb
    rcases List.mem_append.1 hb with h | h <;>
      obtain ⟨z,hz,rfl⟩ := List.mem_map.1 h <;>
      simp [ih z hz]

theorem codes_distinct (n : Nat) : (codes n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply List.nodup_append.2
    refine ⟨?_,?_,?_⟩
    · exact ih.map _ (by simp)
    · exact ih.map _ (by simp)
    · intro a ha b hb h
      obtain ⟨u,_,rfl⟩ := List.mem_map.1 ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.1 hb
      simp at h

/-- One positive route to reset, one approach, literal block, exit, then padding. -/
theorem bounded_route {q a b : Frame} {front approach w back : List Nat}
    {first : Nat} (r : List Bool)
    (hin : run q (first::front) = some reset)
    (ha : run reset approach = some a)
    (hw : run a w = some b)
    (hb : run b back = some reset)
    (len1 : (first::front).length ≤ 26) (len2 : approach.length ≤ 23)
    (len3 : back.length ≤ 25) :
    let word := (first::front) ++ approach ++ w ++ back ++ pad r
    run q word = some reset ∧ word.length ≤ w.length+74+7*r.length := by
  constructor
  · exact run_append (run_append (run_append (run_append hin ha) hw) hb) (reset_pad r)
  · simp only [List.length_append, pad_length]
    omega

end RepeatRoutes
#print axioms RepeatRoutes.run_append
#print axioms RepeatRoutes.start_zeros
#print axioms RepeatRoutes.zero_cont
#print axioms RepeatRoutes.same_start_nonzero
#print axioms RepeatRoutes.positive_exit
#print axioms RepeatRoutes.prescribed_start
#print axioms RepeatRoutes.reset_tile
#print axioms RepeatRoutes.pad_length
#print axioms RepeatRoutes.pad_digits
#print axioms RepeatRoutes.reset_pad
#print axioms RepeatRoutes.tile_inj
#print axioms RepeatRoutes.pad_inj
#print axioms RepeatRoutes.codes_count
#print axioms RepeatRoutes.codes_lengths
#print axioms RepeatRoutes.codes_distinct
#print axioms RepeatRoutes.bounded_route
