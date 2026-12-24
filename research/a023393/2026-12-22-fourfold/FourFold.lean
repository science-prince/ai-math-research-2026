import Lean

namespace FourFold
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def table : Array (Array Nat) :=
 #[#[301,301,301,301,213,0,0,0,0,0,0],
 #[301,301,301,301,259,180,0,0,0,0,0],
 #[301,301,301,301,275,223,156,0,0,0,0],
 #[301,301,301,293,271,241,196,138,0,0,0],
 #[213,259,275,271,259,242,214,175,124,0,0],
 #[0,180,223,241,242,232,218,192,159,113,0],
 #[0,0,156,196,214,218,210,198,175,145,102],
 #[0,0,0,138,175,192,198,192,182,161,132],
 #[0,0,0,0,124,159,175,182,177,167,148],
 #[0,0,0,0,0,113,145,161,167,164,155],
 #[0,0,0,0,0,0,102,132,148,155,153]]

def gap (i j : Nat) : Nat := (table[i]!)[j]!

def den : Nat := 360 * 8400^6

def cosBoundNumerator (d : Nat) : Nat :=
  let a := 22*d
  360*a^2*8400^4 + a^6 - 30*a^4*8400^2

def checkCorner (i j d : Nat) : Bool :=
  decide (((max (i-j) (j-i))^2) * den + (cosBoundNumerator d)*i*j < 360000*den)

def low (i : Nat) : Nat := 100*(i+4)
def high (i : Nat) : Nat := if i = 10 then 1503 else 100*(i+5)

def needCert (i j : Nat) : Bool :=
  let d := gap i j
  if d = 0 then true
  else
    let m := min d 300
    checkCorner (low i) (low j) m &&
    checkCorner (high i) (low j) m &&
    checkCorner (low i) (high j) m &&
    checkCorner (high i) (high j) m

theorem tableCertified : ((List.range 11).all fun i => (List.range 11).all fun j => needCert i j) = true := by
  decide +kernel

def bound (x j : Nat) (seen : List (Nat × Nat)) : Nat :=
  seen.foldl (fun h (i, d) => max h (d + gap i j)) (gap x j)

def canAdd (x : Nat) : List Nat → List (Nat × Nat) → Bool
  | [], _ => true
  | j :: js, seen =>
    let d := bound x j seen
    d + gap j x ≤ 600 && canAdd x js ((j,d) :: seen)

def options (anchor : Nat) : List Nat :=
  (List.range 11).filter (fun j => anchor ≤ j)

def canFinish (anchor : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, s => (options anchor).any (fun j =>
       canAdd j s [] && canFinish anchor n (s ++ [j]))

theorem noAnchor0 : canFinish 0 6 [0] = false := by decide +kernel
#print axioms noAnchor0
theorem noAnchor1 : canFinish 1 6 [1] = false := by decide +kernel
#print axioms noAnchor1
theorem noAnchor2 : canFinish 2 6 [2] = false := by decide +kernel
#print axioms noAnchor2
theorem noAnchor3 : canFinish 3 6 [3] = false := by decide +kernel
#print axioms noAnchor3
theorem noAnchor4 : canFinish 4 6 [4] = false := by decide +kernel
#print axioms noAnchor4
theorem noAnchor5 : canFinish 5 6 [5] = false := by decide +kernel
#print axioms noAnchor5
theorem noAnchor6 : canFinish 6 6 [6] = false := by decide +kernel
#print axioms noAnchor6
theorem noAnchor7 : canFinish 7 6 [7] = false := by decide +kernel
#print axioms noAnchor7
theorem noAnchor8 : canFinish 8 6 [8] = false := by decide +kernel
#print axioms noAnchor8
theorem noAnchor9 : canFinish 9 6 [9] = false := by decide +kernel
#print axioms noAnchor9
theorem noAnchor10 : canFinish 10 6 [10] = false := by decide +kernel
#print axioms noAnchor10
#print axioms tableCertified

abbrev Point := Nat × Nat

/-- All inequalities use an angular turn circumference of 600 integer units. -/
def Sep (p q : Point) : Prop :=
  p.2 + gap p.1 q.1 ≤ q.2 ∧ q.2 + gap q.1 p.1 ≤ 600 + p.2

theorem foldMax_le {α : Type} (f : α → Nat) (l : List α) (start limit : Nat)
    (h : start ≤ limit) (hl : ∀ u ∈ l, f u ≤ limit) :
    l.foldl (fun a u => max a (f u)) start ≤ limit := by
  induction l generalizing start with
  | nil => exact h
  | cons u us ih =>
    apply ih (max start (f u))
    · exact Nat.max_le.mpr ⟨h, hl u (by simp)⟩
    · exact fun x hx => hl x (by simp [hx])

abbrev Hist := Point × Nat
def counts (h : Hist) : Nat × Nat := (h.1.1, h.2)

theorem bound_sound (x j : Point) (s : List Hist)
    (hx : Sep j x)
    (hB : ∀ y ∈ s, y.2 + x.2 ≤ 600 + y.1.2)
    (hS : ∀ y ∈ s, Sep y.1 j) :
    bound x.1 j.1 (s.map counts) + x.2 ≤ 600 + j.2 := by
  have hx' := hx.2
  have hbase : gap x.1 j.1 ≤ 600 + j.2 - x.2 := by omega
  have hs : ∀ u ∈ s.map counts, u.2 + gap u.1 j.1 ≤ 600+j.2-x.2 := by
    intro u hu
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hu
    have h1 := hB y hy
    have h2 := (hS y hy).1
    simp only [counts]
    omega
  have h := foldMax_le (fun (u : Nat × Nat) => u.2 + gap u.1 j.1)
    (s.map counts) (gap x.1 j.1) (600+j.2-x.2) hbase hs
  change bound x.1 j.1 (s.map counts) ≤ 600+j.2-x.2 at h
  omega

theorem canAdd_sound (x : Point) (s : List Point) (seen : List Hist)
    (hp : s.Pairwise Sep)
    (hx : ∀ y ∈ s, Sep y x)
    (hB : ∀ y ∈ seen, y.2+x.2 ≤ 600 + y.1.2)
    (hS : ∀ y ∈ seen, ∀ j ∈ s, Sep y.1 j) :
    canAdd x.1 (s.map Prod.fst) (seen.map counts) = true := by
  induction s generalizing seen with
  | nil => rfl
  | cons y ys ih =>
    let b := bound x.1 y.1 (seen.map counts)
    have hyx := hx y (by simp)
    have hb : b+x.2 ≤ 600 + y.2 :=
      bound_sound x y seen hyx hB (fun z hz => hS z hz y (by simp))
    have hm : b + gap y.1 x.1 ≤ 600 := by
      have hh := hyx.1
      omega
    have hsp := List.pairwise_cons.mp hp
    have hrec := ih ((y,b)::seen) hsp.2 (fun j hj => hx j (by simp [hj])) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hb
      · exact hB z hz) (by
      intro z hz j hj
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hsp.1 j hj
      · exact hS z hz j (by simp [hj]))
    change (decide (b + gap y.1 x.1 ≤ 600) &&
       canAdd x.1 (ys.map Prod.fst) ((y.1,b)::seen.map counts)) = true
    simp [hm, show canAdd x.1 (ys.map Prod.fst) ((y.1,b)::seen.map counts) = true from hrec]

theorem canFinish_sound (a : Nat) (pref rest : List Point)
    (H : (pref ++ rest).Pairwise Sep)
    (hb : ∀ p ∈ rest, a ≤ p.1 ∧ p.1 < 11) :
    canFinish a rest.length (pref.map Prod.fst) = true := by
  induction rest generalizing pref with
  | nil => rfl
  | cons x xs ih =>
    have hpair := List.pairwise_append.mp H
    have hserv := canAdd_sound x pref [] hpair.1
      (fun y hy => hpair.2.2 y hy x (by simp))
      (by simp)
      (by simp)
    have hnew : ((pref ++ [x]) ++ xs).Pairwise Sep := by
      simpa [List.append_assoc] using H
    have hrec := ih (pref ++ [x]) hnew (fun y hy => hb y (by simp [hy]))
    change (options a).any (fun j =>
       canAdd j (pref.map Prod.fst) [] &&
       canFinish a xs.length (pref.map Prod.fst ++ [j])) = true
    apply List.any_eq_true.mpr
    refine ⟨x.1, ?_, ?_⟩
    · have hx := hb x (by simp)
      simp [options, hx.1, hx.2]
    · have hrec' : canFinish a xs.length (pref.map Prod.fst ++ [x.1]) = true := by
        simpa [List.map_append] using hrec
      simp only [List.map_nil] at hserv
      simp [hserv, hrec']

theorem threshold_entry {i j : Nat} (hi : i < 11) (hj : j < 11) :
    needCert i j = true :=
  List.all_eq_true.mp
    (List.all_eq_true.mp tableCertified i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)

theorem coeff_not_truncated : ∀ d : Fin 301,
  let a : Nat := 22*d.val
  30*a^4*8400^2 ≤ 360*a^2*8400^4+a^6 := by
  decide +kernel

theorem allAnchors {i : Nat} (hi : i < 11) : canFinish i 6 [i] = false := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noAnchor0
  · exact noAnchor1
  · exact noAnchor2
  · exact noAnchor3
  · exact noAnchor4
  · exact noAnchor5
  · exact noAnchor6
  · exact noAnchor7
  · exact noAnchor8
  · exact noAnchor9
  · exact noAnchor10

theorem noSevenOrbitWord (p : Point) (s : List Point)
    (hlen : s.length = 6) (ha : p.1 < 11)
    (hb : ∀ j ∈ s, p.1 ≤ j.1 ∧ j.1 < 11)
    (hs : (p :: s).Pairwise Sep) : False := by
  have h := canFinish_sound p.1 [p] s (by simpa using hs) hb
  simp only [hlen, List.map_cons, List.map_nil, Prod.fst] at h
  rw [allAnchors ha] at h
  contradiction

abbrev CPoint := Int × Int
def turn (p : CPoint) : CPoint := (-p.2, p.1)
def mates (p : CPoint) : List CPoint :=
  [p,turn p,turn (turn p),turn (turn (turn p))]
def centers : List CPoint :=
  (0,0) :: ([(480,-131),(191,-64),(493,70),(425,259),(287,113),(229,305)] :
      List CPoint).flatMap mates
def dsq (p q : CPoint) : Int :=
  (p.1-q.1)^2 + (p.2-q.2)^2

theorem packing25_count : centers.length = 25 := by decide +kernel
theorem packing25_inside : (centers.all fun p => decide (dsq p (0,0) ≤ 247949)) = true := by
  decide +kernel
theorem packing25_distance :
    centers.Pairwise (fun p q => 40221 ≤ dsq p q) := by
  decide +kernel
theorem packing25_rotates :
    (centers.all fun p => decide (turn p ∈ centers)) = true := by
  decide +kernel
theorem packing25_margin : (247949 : Nat) ≤ 498^2 ∧ 200^2 ≤ (40221 : Nat) := by
  decide +kernel

#print axioms foldMax_le
#print axioms bound_sound
#print axioms canAdd_sound
#print axioms canFinish_sound
#print axioms threshold_entry
#print axioms coeff_not_truncated
#print axioms allAnchors
#print axioms noSevenOrbitWord
#print axioms packing25_count
#print axioms packing25_inside
#print axioms packing25_distance
#print axioms packing25_rotates
#print axioms packing25_margin
end FourFold
