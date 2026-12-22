import Init

namespace GaussianMixed

set_option maxRecDepth 50000
set_option maxHeartbeats 1500000

structure GMat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, BEq, Repr

/-- The ring (Z/2Z)[i] with i² = 1. Each element uses real bit then imaginary bit. -/
def mulG (x y : Nat) : Nat :=
  let ar := x % 2
  let ai := x / 2
  let br := y % 2
  let bi := y / 2
  (ar * br + ai * bi) % 2 + 2 * ((ar * bi + ai * br) % 2)

def act (m : GMat) (x : Nat) : Nat :=
  Nat.xor (mulG m.a (x % 4)) (mulG m.b (x / 4)) +
  4 * Nat.xor (mulG m.c (x % 4)) (mulG m.d (x / 4))

def tab (m : GMat) : List Nat := (List.range 16).map (act m)
def one : GMat := ⟨1,0,0,1⟩
def ii : GMat := ⟨2,0,0,2⟩
def diag : GMat := ⟨1,0,0,2⟩
def sw : GMat := ⟨0,1,1,0⟩
def hu : GMat := ⟨1,3,3,2⟩

def gl2 : List GMat :=
  ((List.range 16).map (fun x => GMat.mk (x % 2) ((x / 2) % 2) ((x / 4) % 2) (x / 8))).filter
    (fun m => Nat.xor (m.a * m.d) (m.b * m.c) == 1)
def gd : List GMat :=
  [⟨1,0,0,1⟩, ⟨1,3,0,1⟩, ⟨1,0,3,1⟩, ⟨1,3,3,1⟩]
def gs : List GMat :=
  [⟨0,1,1,0⟩, ⟨0,2,2,0⟩, ⟨1,0,0,1⟩, ⟨2,0,0,2⟩,
   ⟨1,3,3,1⟩, ⟨2,3,3,2⟩, ⟨3,1,1,3⟩, ⟨3,2,2,3⟩]
def kl : List GMat := [⟨1,0,0,1⟩, ⟨2,0,0,2⟩, ⟨0,1,1,0⟩, ⟨0,2,2,0⟩]
def kh : List GMat :=
  [⟨0,1,1,1⟩, ⟨0,2,2,1⟩, ⟨1,0,0,1⟩, ⟨1,1,1,0⟩, ⟨1,2,2,0⟩,
   ⟨1,3,3,1⟩, ⟨2,0,3,2⟩, ⟨2,1,2,3⟩, ⟨2,2,1,3⟩, ⟨2,3,0,2⟩,
   ⟨3,1,2,2⟩, ⟨3,2,1,2⟩]

def pairs : List (GMat × List GMat) := [(one,gl2),(diag,gd),(ii,gl2),(sw,gs)]
def minus : List (GMat × List GMat) := [(sw,kl),(hu,kh)]
def checks (t : GMat) (g : List GMat) : Bool :=
  let tables := g.map tab
  let dom := List.range 16
  tables.contains dom &&
  tables.eraseDups.length == tables.length &&
  g.all (fun u =>
    (tab u).eraseDups.length == 16 &&
    dom.all (fun x => act u (act ii x) == act ii (act u x) &&
      act u (act t x) == act t (act u x)) &&
    g.all (fun v => tables.contains (dom.map (fun x => act u (act v x)))))

theorem group_images :
  ((pairs ++ minus).map fun p => p.2.length) = [6,4,6,8,4,12] ∧
  (pairs ++ minus).all (fun p => checks p.1 p.2) = true := by decide

def insertAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertAsc x as
def sort (x : List Nat) : List Nat := x.foldr insertAsc []

def spanStep (s : List (List Nat)) : List (List Nat) :=
  (s.flatMap (fun v =>
    ((List.range 16).filter (fun a => !(v.contains a))).map
      (fun a => sort (v ++ v.map (Nat.xor a))))).eraseDups
def spans : List (List (List Nat)) :=
  let d0 := [[0]]
  let d1 := spanStep d0
  let d2 := spanStep d1
  let d3 := spanStep d2
  [d0,d1,d2,d3,spanStep d3]

theorem domain_census : spans.map List.length = [1,15,35,15,1] := by decide

def axes (s : List Nat) : List Nat :=
  (s.foldl (fun (d : List Nat × List Nat) x =>
    if d.2.contains x then d else
      (d.1 ++ [x],d.2 ++ d.2.map (Nat.xor x))) ([],[0])).1

def moves (a b : GMat) (f : List Nat) : Bool :=
  f.all fun z =>
    let x := act a (z % 16)
    let y := act b (z / 16)
    if f.any (fun k => k % 16 == x || k / 16 == y) then f.contains (x+16*y) else true
def gen (a b : GMat) (xs : List Nat) : List (List Nat) :=
  xs.foldl (fun gs0 x =>
    gs0.flatMap fun g =>
      ((List.range 16).filter (fun y => !g.any (fun z => z / 16 == y))).filterMap fun y =>
        let u := g ++ g.map (Nat.xor (x+16*y))
        if moves ii ii u && moves a b u then some u else none) [[0]]
def cand (a b : GMat) (s : List (List Nat)) : List (List Nat) :=
  (s.filter (fun vs => vs.all (fun x => vs.contains (act ii x) && vs.contains (act a x)))).flatMap
    (fun vs => gen a b (axes vs))

def key (g : List Nat) : Nat := g.foldl (fun h z => h + 2^z) 0
def twist (u v : GMat) (g : List Nat) : List Nat :=
  g.map (fun z => act u (z % 16) + 16 * act v (z / 16))
def minOrbit (u v : List GMat) (g : List Nat) : Nat :=
  u.foldl (fun h a => v.foldl (fun k b => min k (key (twist a b g))) h) (key g)

def countRow (a b : GMat) (u v : List GMat) : List (Nat × Nat) :=
  spans.map fun s =>
    let gs0 := cand a b s
    (gs0.length,(gs0.map (minOrbit u v)).eraseDups.length)

theorem real_lipschitz :
  countRow one sw gl2 kl = [(1,1),(3,1),(12,2),(0,0),(0,0)] := by decide
theorem real_hurwitz :
  countRow one hu gl2 kh = [(1,1),(9,1),(6,1),(0,0),(0,0)] := by decide
theorem mixed_lipschitz :
  countRow diag sw gd kl = [(1,1),(3,3),(8,2),(0,0),(0,0)] := by decide
theorem mixed_hurwitz :
  countRow diag hu gd kh = [(1,1),(9,3),(6,2),(12,1),(0,0)] := by decide
theorem imaginary_lipschitz :
  countRow ii sw gl2 kl = [(1,1),(3,1),(12,2),(0,0),(0,0)] := by decide
theorem imaginary_hurwitz :
  countRow ii hu gl2 kh = [(1,1),(9,1),(6,1),(0,0),(0,0)] := by decide
theorem swap_lipschitz :
  countRow sw sw gs kl = [(1,1),(1,1),(6,3),(4,1),(8,1)] := by decide
theorem swap_hurwitz :
  countRow sw hu gs kh = [(1,1),(3,1),(0,0),(0,0),(0,0)] := by decide

def atlas : List (List (Nat × Nat)) :=
  pairs.flatMap (fun (a,u) => minus.map (fun (b,v) => countRow a b u v))

theorem total_mixed : (atlas.flatten.map Prod.snd).sum = 36 := by
  change (([countRow one sw gl2 kl, countRow one hu gl2 kh,
    countRow diag sw gd kl, countRow diag hu gd kh,
    countRow ii sw gl2 kl, countRow ii hu gl2 kh,
    countRow sw sw gs kl, countRow sw hu gs kh].flatten).map Prod.snd).sum = 36
  rw [real_lipschitz,real_hurwitz,mixed_lipschitz,mixed_hurwitz,
    imaginary_lipschitz,imaginary_hurwitz,swap_lipschitz,swap_hurwitz]
  decide

def PurePosCount (n : Nat) : Nat := ((List.range (n+1)).map (fun d => d/2+1)).sum
theorem total_with_pure : (atlas.flatten.map Prod.snd).sum + PurePosCount 4 + (4/2+1) = 48 := by
  rw [total_mixed]
  decide

abbrev Mat4 := Fin 4 → Fin 4 → Int
def vv (v : List (List Int)) : Mat4 := fun i j => (v[i.val]?.getD [])[j.val]?.getD 0
def product4 (a b : Mat4) : Mat4 :=
  fun i j => a i 0*b 0 j + a i 1*b 1 j + a i 2*b 2 j + a i 3*b 3 j
def sample : Mat4 := vv [[0,1,0,0],[1,0,0,0],[0,-1,0,-1],[0,0,1,0]]
def sample2 : Mat4 := vv [[1,0,0,0],[0,1,0,0],[-1,0,-1,0],[0,-1,0,-1]]
def id4 : Mat4 := fun i j => if i==j then 1 else 0
theorem nonsplit_example :
  (∀ i j : Fin 4, product4 sample sample i j = sample2 i j) ∧
  (∀ i j : Fin 4, product4 sample2 sample2 i j = id4 i j) ∧
  sample2 2 0 % 2 ≠ id4 2 0 % 2 := by decide

#print axioms group_images
#print axioms domain_census
#print axioms real_lipschitz
#print axioms real_hurwitz
#print axioms mixed_lipschitz
#print axioms mixed_hurwitz
#print axioms imaginary_lipschitz
#print axioms imaginary_hurwitz
#print axioms swap_lipschitz
#print axioms swap_hurwitz
#print axioms total_mixed
#print axioms total_with_pure
#print axioms nonsplit_example

end GaussianMixed
