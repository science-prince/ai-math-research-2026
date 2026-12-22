import Lean

namespace Johnson63
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

abbrev Turn := List Nat
abbrev CandidateSets := Nat → List Turn
abbrev Rotation := Nat → Turn

def vertices : Array (List Nat) := ((List.range 6).flatMap fun a =>
  (List.range 6).flatMap fun b =>
    if a < b then ((List.range 6).filter fun c => b < c).map (fun c => [a,b,c])
    else []).toArray

def adj (u v : Nat) : Bool :=
  ((vertices[u]!).filter fun a => (vertices[v]!).contains a).length == 2

def nbrs (v : Nat) : List Nat := (List.range 20).filter (adj v)

def continueCycle (first current : Nat) (todo : List Nat) : Nat → List Turn
  | 0 => if todo.isEmpty && adj current first then [[]] else []
  | n+1 => todo.flatMap fun u =>
    if adj current u then ((continueCycle first u (todo.erase u) n).map (u :: ·))
    else []

def cycles (v : Nat) : List Turn :=
  match nbrs v with
  | [] => []
  | first :: rest => (continueCycle first first rest rest.length).map (first :: ·)

def A : Turn := [1,2,3,6,4,5,11,12,10]
def B : Turn := [1,2,3,6,5,11,12,10,4]

def grid : Array (Array Nat) := #[#[10,11,12],#[4,5,6],#[1,2,3]]

def coords (a : Nat) : Nat × Nat :=
  if a ≥ 10 then (0,a-10) else
  if a ≥ 4 then (1,a-4) else (2,a-1)

def perms : List (Array Nat) := [#[0,1,2],#[0,2,1],#[1,0,2],#[1,2,0],#[2,0,1],#[2,1,0]]

def gridPerm (a : Nat) (p q : Array Nat) (t : Bool) : Nat :=
  let (i,j) := coords a
  if t then grid[p[j]!]![q[i]!]! else grid[p[i]!]![q[j]!]!

def normalize (w : Turn) : Turn :=
  let i := w.idxOf 1
  w.drop i ++ w.take i

def orbit (w : Turn) : List Turn :=
  perms.flatMap fun p => perms.flatMap fun q => [false,true].flatMap fun t =>
    let w := w.map fun a => gridPerm a p q t
    [normalize w, normalize w.reverse]

theorem dimensions : vertices.size = 20 ∧
    (List.range 20).all (fun u => (nbrs u).length == 9) = true := by decide
theorem linkCounts : ((List.range 20).all fun v => (cycles v).length == 96) = true := by decide
theorem rootOrbitCover :
    ((cycles 0).all (fun r => (orbit A).contains r || (orbit B).contains r)) = true := by decide

def sig (t : Turn) (v : Nat) : Nat × Nat :=
  let i := t.idxOf v
  (t[(i+t.length-1)%t.length]!,t[(i+1)%t.length]!)

def compatible (u v : Nat) (a b : Turn) : Bool :=
  sig a v == (sig b u).swap

def seed (a : Turn) : CandidateSets := fun u => if u = 0 then [a] else cycles u

def prune (S : CandidateSets) (u v : Nat) : CandidateSets :=
  fun j => if j = u then (S u).filter (fun a => (S v).any (fun b => compatible u v a b))
    else S j

def propagate (S : CandidateSets) (steps : List (Nat × Nat)) : CandidateSets :=
  steps.foldl (fun D uv => prune D uv.1 uv.2) S

def traceA : List (Nat × Nat) :=
  [(1,0),(2,0),(4,0),(4,1),(5,0),(5,2),(5,4),(7,1),(7,2),(7,4),(7,5)]
def traceB : List (Nat × Nat) :=
  [(1,0),(2,0),(4,0),(5,0),(5,2),(5,4),(7,1),(7,2),(7,4),(7,5)]

theorem traceEdges : (traceA ++ traceB).all (fun uv => adj uv.1 uv.2) = true := by decide
theorem noA : propagate (seed A) traceA 7 = [] := by decide
theorem noB : propagate (seed B) traceB 7 = [] := by decide

def Realizes (R : Rotation) (S : CandidateSets) : Prop :=
  ∀ v < 20, R v ∈ S v

def GoodTurns (R : Rotation) : Prop :=
  ∀ u v, u < 20 → v < 20 → adj u v = true → compatible u v (R u) (R v) = true

theorem seed_sound {R : Rotation} {r : Turn}
    (h : Realizes R cycles) (h0 : R 0 = r) : Realizes R (seed r) := by
  intro v hv
  by_cases hz : v = 0
  · subst v
    simp [seed, h0]
  · simpa [seed, hz] using h v hv

theorem prune_sound (S : CandidateSets) {R : Rotation}
    (h : Realizes R S) {u v : Nat} (hu : u < 20) (hv : v < 20)
    (hc : compatible u v (R u) (R v) = true) : Realizes R (prune S u v) := by
  intro j hj
  by_cases he : j = u
  · subst j
    have he' : (S v).any (fun b => compatible u v (R u) b) = true :=
      List.any_eq_true.mpr ⟨R v, h v hv, hc⟩
    simp [prune, h u hu, he']
  · simpa [prune, he] using h j hj

def validTrace (tr : List (Nat × Nat)) : Bool :=
  tr.all (fun uv => decide (uv.1 < 20 ∧ uv.2 < 20) && adj uv.1 uv.2)

theorem validA : validTrace traceA = true := by decide
theorem validB : validTrace traceB = true := by decide

theorem propagation_sound (tr : List (Nat × Nat)) (S : CandidateSets)
    {R : Rotation} (hrs : Realizes R S) (hR : GoodTurns R)
    (ht : validTrace tr = true) : Realizes R (propagate S tr) := by
  induction tr generalizing S with
  | nil => exact hrs
  | cons p ps ih =>
    change ((decide (p.1 < 20 ∧ p.2 < 20) && adj p.1 p.2) && validTrace ps) = true at ht
    rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff] at ht
    have hb : p.1 < 20 ∧ p.2 < 20 := of_decide_eq_true ht.1.1
    exact ih (prune S p.1 p.2)
      (prune_sound S hrs hb.1 hb.2 (hR _ _ hb.1 hb.2 ht.1.2)) ht.2

theorem obstruct_root_normal_forms (R : Rotation) (h : Realizes R cycles)
    (hR : GoodTurns R) (h0 : R 0 = A ∨ R 0 = B) : False := by
  rcases h0 with ha | hb
  · have z := (propagation_sound traceA (seed A) (seed_sound h ha) hR validA) 7 (by decide)
    rw [noA] at z
    exact List.not_mem_nil z
  · have z := (propagation_sound traceB (seed B) (seed_sound h hb) hR validB) 7 (by decide)
    rw [noB] at z
    exact List.not_mem_nil z

theorem genusLower (g F : Nat) (euler : 20 + F + 2*g = 90+2) (size : 3*F ≤ 180)
    (h : F ≠ 60) : 7 ≤ g := by omega

#print axioms dimensions
#print axioms linkCounts
#print axioms rootOrbitCover
#print axioms traceEdges
#print axioms noA
#print axioms noB
#print axioms validA
#print axioms validB
#print axioms seed_sound
#print axioms prune_sound
#print axioms propagation_sound
#print axioms obstruct_root_normal_forms
#print axioms genusLower

/- Concrete constructions. The data use lexicographic triples of {0,...,5}. -/
def rot8 : Array Turn := #[
  [5,6,3,1,2,11,12,10,4],
  [8,7,4,10,13,2,0,3,14],
  [9,3,15,11,0,1,13,7,5],
  [1,0,6,12,15,2,9,8,14],
  [0,10,1,7,16,17,8,6,5],
  [2,7,9,4,6,0,11,16,18],
  [0,5,4,8,9,18,17,12,3],
  [1,8,19,9,5,2,13,16,4],
  [14,3,9,6,4,17,19,7,1],
  [5,7,19,15,18,6,8,3,2],
  [17,16,11,13,1,4,0,12,14],
  [18,12,0,2,15,13,10,16,5],
  [0,11,18,15,3,6,17,14,10],
  [1,10,11,15,14,19,16,7,2],
  [1,3,8,10,12,17,19,13,15],
  [14,13,11,2,3,12,18,9,19],
  [5,11,10,17,4,7,13,19,18],
  [14,12,6,18,19,8,4,16,10],
  [5,16,19,17,6,9,15,12,11],
  [15,9,7,8,17,18,16,13,14]
]

def triangularN : Array Turn := #[
  [1,2,3,6,4,5,11,12,10],
  [0,2,7,13,14,3,8,4,10],
  [0,1,7,5,11,13,15,9,3],
  [0,2,9,8,1,14,15,12,6],
  [0,5,16,7,8,1,10,17,6],
  [0,4,16,18,6,9,7,2,11],
  [0,3,12,18,5,9,8,17,4],
  [1,2,5,9,19,8,4,16,13],
  [1,3,9,6,17,14,19,7,4],
  [2,3,8,6,5,7,19,18,15],
  [0,1,4,17,16,11,13,14,12],
  [0,5,2,13,10,16,18,15,12],
  [0,10,14,17,18,6,3,15,11],
  [1,7,16,19,15,2,11,10,14],
  [1,3,15,19,8,17,12,10,13],
  [2,9,18,11,12,3,14,19,13],
  [4,5,18,11,10,17,19,13,7],
  [4,6,8,14,12,18,19,16,10],
  [5,6,12,17,19,9,15,11,16],
  [7,8,14,15,13,16,17,18,9]
]

def checksRows (R : Array Turn) : Bool :=
  (R.size == 20) && ((List.range 20).all fun v =>
    (R[v]!).length == 9 &&
    (R[v]!).eraseDups.length == 9 &&
    (R[v]!).all (fun u => decide (u < 20) && adj u v))

def darts : List (Nat × Nat) :=
  (List.range 20).flatMap fun u => (nbrs u).map (fun v => (u,v))

def step8 (uv : Nat × Nat) : Nat × Nat :=
  (uv.2, (sig (rot8[uv.2]!) uv.1).2)

def repeat8 (d : Nat × Nat) : Nat → Nat × Nat
  | 0 => d
  | t+1 => step8 (repeat8 d t)

def firstReturn8 (d : Nat × Nat) : Nat :=
  (((List.range 10).drop 1).find? (fun t => repeat8 d t == d)).getD 0

def period8 := darts.map firstReturn8

def crossingSign (t : Turn) (v : Nat) : Nat × Nat :=
  let (a,b) := sig t v
  (min a b, max a b)

def isTriangleN (a b c : Nat) : Bool :=
  let (p,q) := sig (triangularN[a]!) b
  adj a b && (c == p || c == q)

def triN : List (Nat × Nat × Nat) :=
  (List.range 20).flatMap fun a =>
    (List.range 20).flatMap fun b =>
      if a < b then
        ((List.range 20).filter fun c => decide (b < c) && isTriangleN a b c).map
          (fun c => (a,b,c))
      else []

def hasEdge (u v : Nat) (t : Nat × Nat × Nat) : Bool :=
  [t.1,t.2.1,t.2.2].contains u && [t.1,t.2.1,t.2.2].contains v

theorem rootOrbitSizes :
    (orbit A).eraseDups.length = 24 ∧ (orbit B).eraseDups.length = 72 ∧
    ((orbit A).all (fun r => !(orbit B).contains r)) = true := by decide

theorem edgeDimensions : darts.length = 180 := by decide

theorem rot8valid : checksRows rot8 = true := by decide

theorem rot8periods :
    period8.length = 180 ∧ period8.count 3 = 162 ∧ period8.count 9 = 18 := by decide

theorem orientableUpperEuler : 20 + (162/3 + 18/9) + 2*8 = 90+2 := by decide

theorem crossRows : checksRows triangularN = true := by decide

theorem crossTriangularLinks :
  ((List.range 20).all fun u =>
    (triangularN[u]!).all (fun v =>
      let (p,q) := sig (triangularN[u]!) v
      adj v p && adj v q &&
      crossingSign (triangularN[u]!) v == crossingSign (triangularN[v]!) u)) = true := by
  decide

theorem crossTriangleCount : triN.length = 60 := by decide

abbrev Face := Nat × Nat × Nat

def orientedEdges (t : Face) : List (Nat × Nat) :=
  [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]

def unorientedEdges (t : Face) : List (Nat × Nat) :=
  (orientedEdges t).map (fun uv => (min uv.1 uv.2, max uv.1 uv.2))

def oddCycle : List Face :=
  [(0,1,2),(1,2,7),(2,5,7),(2,5,11),(0,5,11),(0,11,12),(0,10,12),(0,1,10)]

def dualSteps : List (Face × Face) := oddCycle.zip (oddCycle.drop 1 ++ oddCycle.take 1)

def flipBit (uv : Face × Face) : Bool :=
  (orientedEdges uv.1).any (fun e => (orientedEdges uv.2).contains e)

theorem oddCycleFaces : (oddCycle.all fun t => triN.contains t) = true := by decide

theorem oddCycleShared :
    (dualSteps.all fun uv =>
      ((unorientedEdges uv.1).filter (fun e => (unorientedEdges uv.2).contains e)).length == 1)
      = true := by decide

theorem oddCycleFlipCount : (dualSteps.filter flipBit).length = 5 := by decide

theorem eulerGenusLower (e F : Nat) (he : 20 + F + e = 90+2)
    (hf : 3*F ≤ 180) : 12 ≤ e := by omega

theorem crossEuler : 20 + triN.length + 12 = 90+2 := by decide

#print axioms rootOrbitSizes
#print axioms edgeDimensions
#print axioms rot8valid
#print axioms rot8periods
#print axioms orientableUpperEuler
#print axioms crossRows
#print axioms crossTriangularLinks
#print axioms crossTriangleCount
#print axioms oddCycleFaces
#print axioms oddCycleShared
#print axioms oddCycleFlipCount
#print axioms eulerGenusLower
#print axioms crossEuler

end Johnson63
