import Lean

namespace Golfer

/-- Actual parameters used in the proof: meeting only long-orbit players forces
    all but three players to be on maximal player cycles. -/
theorem shortPlayer35 (long : Nat) (h : 32 ≤ long) (lt : long < 35)
    (div : 8 ∣ long) : long=32 := by
  obtain ⟨d,e⟩ := div
  omega

theorem shortPlayer48 (long : Nat) (h : 45 ≤ long) (lt : long < 48)
    (div : 9 ∣ long) : long=45 := by
  obtain ⟨d,e⟩ := div
  omega

/-- A 16-cycle would force 14 or 16 moving points; blocks can only move in pairs. -/
theorem sixteenOne (remaining moved blockPairs : Nat)
    (h : remaining ≤ 2) (h' : remaining + moved = 16)
    (hm : moved = 10*blockPairs) : False := by omega

/-- Two 16-cycles leave exactly two members in the unique fixed block. -/
theorem sixteenTwo (remaining moved blockPairs : Nat)
    (h : remaining ≤ 4) (h' : remaining + moved = 32)
    (hm : moved = 10*blockPairs) : remaining = 2 ∧ blockPairs = 3 := by omega

/-- Odd block size prevents a 2-cycle of blocks when the induced map on
    the block's moved players has no fixed points and has order 2. -/
theorem oddTwoStep (pairs : Nat) (h : 2*pairs = 5) : False := by omega

/-- A 32-cycle has too many points for one allowed fixed-block 4-orbit
    plus at most one moving 4-cycle of blocks. -/
theorem thirtyTwo (fixed moving quartets : Nat)
    (h : fixed ≤ 4) (hw : fixed + moving = 32)
    (hm : moving = 20*quartets) (_hb : 4*quartets ≤ 7) : False := by omega

/-- A 27-cycle has too many points for one allowed fixed-block triple
    plus at most one moving 3-cycle of blocks. -/
theorem twentySeven (fixed moving triples : Nat)
    (h : fixed ≤ 3) (hw : fixed + moving = 27)
    (hm : moving = 18*triples) : False := by omega

/-- For pure order 8, the missing antipodal orbit leaves no room to miss
    an intra-color orbit of length eight. -/
theorem intra35 (m : Nat) (h : m ≤ 3) (budget : 1 + 2*(3-m) ≤ 2) :
    m=3 := by omega

theorem intra48 (m : Nat) (h : m ≤ 4) (budget : 2*(4-m) ≤ 2) :
    m=3 ∨ m=4 := by omega

/-- After exactly n move incidences on n players, those that never move
    number at least half the players that do not move exactly once. -/
theorem neverMove (n z o m : Nat)
    (h : z+o+m=n) (h' : o+2*m ≤ n) : n ≤ 2*z+o := by omega

theorem deletionAffineObstruction (q z o m : Nat) (hq : 5 ≤ q)
    (ho : o ≤ q+1) (hz : z ≤ q+1)
    (h : z+o+m=(q+1)*(q-1)) (h' : o+2*m ≤ (q+1)*(q-1)) : False := by
  have hg := neverMove ((q+1)*(q-1)) z o m h h'
  have hd : 4*(q+1) ≤ (q-1)*(q+1) := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_comm (q-1) (q+1)] at hd
  omega

/-- A nonidentity order-three player symmetry that fixes all nine weeks
    cannot meet the fixed-player and fixed-group incidence constraints. -/
theorem kernel48 (fixed moving stays : Nat)
    (hf : fixed ≤ 3) (ht : fixed+moving=48) (h : 9*(moving-36) ≤ stays)
    (hs : stays ≤ moving) : False := by omega

/-- Once a short (three-player) orbit is present for a line stabilizer,
    there is at most one such orbit per line, and no global fixed points. -/
theorem fourShort48 (long short : Nat)
    (hs : 0 < short) (hc : short ≤ 4) (h : 9*long+3*short=48) :
    (long=5 ∧ short=1) ∨ (long=4 ∧ short=4) := by omega

end Golfer

namespace Profiles35

abbrev Row := List Nat
def sum (r : Row) : Nat := r.foldl (· + ·) 0
def intra (r : Row) : Nat := sum (r.map fun x => x*(x-1)/2)
def dot (a b : Row) : Nat := sum (List.zipWith (· * ·) a b)
def add (a b : Row) : Row := List.zipWith (· + ·) a b
def pairOK (r s : Row) : Bool := (7 ≤ dot r s) && (dot r s ≤ 8)
def degOK (a b c d : Row) : Bool := dot a b + dot a c + dot a d == 23
def tails : List Row := ((List.range 256).map fun k =>
    (List.range 4).map fun i => (k / (4^i)) % 4).filter (fun r => sum r == 5)
def heads (shortTwo : Bool) : List Row :=
  if shortTwo then [[1,1,1],[1,2,0],[1,0,2]] else [[1,1,1]]
def rows (shortTwo : Bool) : List Row :=
  (heads shortTwo |>.flatMap (fun h => tails.map (h ++ ·))).filter (fun r => intra r == 3)
def cap : Row := [4,4,4,5,5,5,5]

/-- All four color rows, no ordering or normalization assumption. The
    final row is filled by the column capacities, so it is unique. -/
def validColorMatrix (a b c d : Row) : Bool :=
    add (add a b) (add c d) == cap &&
    pairOK a b && pairOK a c && pairOK a d &&
    pairOK b c && pairOK b d && pairOK c d &&
    degOK a b c d && degOK b a c d && degOK c a b d && degOK d a b c

def hunt (shortTwo : Bool) : Bool := (rows shortTwo).any fun a =>
   (rows shortTwo).any fun b => pairOK a b &&
    (rows shortTwo).any fun c => pairOK a c && pairOK b c &&
     let d := List.zipWith (· - ·) cap (add (add a b) c)
     (rows shortTwo).contains d && validColorMatrix a b c d

set_option maxRecDepth 30000 in
theorem fixedCount : (rows false).length = 12 := by decide

set_option maxRecDepth 30000 in
theorem shortCount : (rows true).length = 36 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem noFixed : hunt false = false := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem noShortTwo : hunt true = false := by decide

/-- Generic semantic bridge: if a color matrix is supplied to this search,
    the partition into four rows makes it appear via residual capacity. -/
theorem residual (a b c d : Row)
    (hs : a.length = 7 ∧ b.length = 7 ∧ c.length = 7 ∧ d.length = 7)
    (h : add (add a b) (add c d) = cap) :
    List.zipWith (· - ·) cap (add (add a b) c) = d := by
  have subzip (p c d : List Nat) (l : p.length = c.length) (l' : c.length = d.length) :
      List.zipWith (· - ·) (add p (add c d)) (add p c) = d := by
    induction p generalizing c d with
    | nil =>
      cases c <;> cases d <;> simp [add] at *
    | cons x p ih =>
      cases c with
      | nil => simp at l
      | cons y c =>
        cases d with
        | nil => simp at l'
        | cons z d =>
          have k : p.length = c.length := by simpa using l
          have k' : c.length = d.length := by simpa using l'
          have hh := ih c d k k'
          simp only [add, List.zipWith] at hh ⊢
          simp [hh]
          omega
  have lab : (add a b).length = c.length := by simp [add, List.length_zipWith, hs.1, hs.2.1, hs.2.2.1]
  exact h ▸ subzip (add a b) c d lab (hs.2.2.1.trans hs.2.2.2.symm)

theorem tailComplete (a b c d : Nat)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (h : sum [a,b,c,d] = 5) : [a,b,c,d] ∈ tails := by
  let n := a+4*b+16*c+64*d
  have hn : n < 256 := by dsimp [n]; omega
  have e0 : n / 1 % 4 = a := by dsimp [n]; omega
  have e1 : n / 4 % 4 = b := by dsimp [n]; omega
  have e2 : n / 16 % 4 = c := by dsimp [n]; omega
  have e3 : n / 64 % 4 = d := by dsimp [n]; omega
  unfold tails
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ?_, by simp [h]⟩
  refine ⟨n, List.mem_range.mpr hn, ?_⟩
  change [n / 1 % 4,n / 4 % 4,n / 16 % 4,n / 64 % 4] = [a,b,c,d]
  rw [e0,e1,e2,e3]

theorem rowComplete (shortTwo : Bool) (h : Row) (a b c d : Nat)
    (hh : h ∈ heads shortTwo)
    (ha : a < 4) (hb : b < 4) (hc : c < 4) (hd : d < 4)
    (hs : sum [a,b,c,d] = 5) (hi : intra (h ++ [a,b,c,d]) = 3) :
    h ++ [a,b,c,d] ∈ rows shortTwo := by
  unfold rows
  exact List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨h,hh,List.mem_map.mpr ⟨_,tailComplete a b c d ha hb hc hd hs,rfl⟩⟩,
     by simp [hi]⟩

theorem noMatrix (shortTwo : Bool) (a b c d : Row)
    (ha : a ∈ rows shortTwo) (hb : b ∈ rows shortTwo)
    (hc : c ∈ rows shortTwo) (hd : d ∈ rows shortTwo)
    (hs : a.length = 7 ∧ b.length = 7 ∧ c.length = 7 ∧ d.length = 7)
    (h : validColorMatrix a b c d = true) : False := by
  have hh := h
  simp only [validColorMatrix,Bool.and_eq_true,beq_iff_eq] at hh
  have hcap : add (add a b) (add c d) = cap := by grind
  have hab : pairOK a b = true := by grind
  have hac : pairOK a c = true := by grind
  have hbc : pairOK b c = true := by grind
  have hx : hunt shortTwo = true := by
    unfold hunt
    refine List.any_eq_true.mpr ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩
    rw [Bool.and_eq_true]
    refine ⟨hab,List.any_eq_true.mpr ⟨c,hc,?_⟩⟩
    rw [residual a b c d hs hcap]
    simpa [hac,hbc,h] using hd
  have hf : hunt shortTwo = false := by
    cases shortTwo
    · exact noFixed
    · exact noShortTwo
  simp [hf] at hx

end Profiles35

#print axioms Golfer.shortPlayer35
#print axioms Golfer.shortPlayer48
#print axioms Golfer.sixteenOne
#print axioms Golfer.sixteenTwo
#print axioms Golfer.oddTwoStep
#print axioms Golfer.thirtyTwo
#print axioms Golfer.twentySeven
#print axioms Golfer.intra35
#print axioms Golfer.intra48
#print axioms Golfer.neverMove
#print axioms Golfer.deletionAffineObstruction
#print axioms Profiles35.fixedCount
#print axioms Profiles35.shortCount
#print axioms Profiles35.noFixed
#print axioms Profiles35.noShortTwo
#print axioms Profiles35.residual

#print axioms Profiles35.tailComplete
#print axioms Profiles35.rowComplete
#print axioms Profiles35.noMatrix

#print axioms Golfer.kernel48
#print axioms Golfer.fourShort48
