import Lean
namespace MidsquareLocal

def norm (x y : Int) := x*x + y*y
def four (L x y : Int) : List Int :=
  [norm x y,norm (x-L) y,norm x (y-L),norm (x-L) (y-L)]

def squ (m : Nat) (z : Int) : Bool :=
  (List.range m).any fun r => (Int.ofNat r * Int.ofNat r) % (m : Int) == z % (m : Int)

abbrev p2 (L x y : Int) : Prop :=
  ¬ (L % 2 = 0 ∧ x % 2 = 0 ∧ y % 2 = 0)
abbrev goal2 (L x y : Int) : Prop :=
  (L % 4 = 0) ∧ ((x % 4 = 0 ∧ y % 2 = 1) ∨ (y % 4 = 0 ∧ x % 2 = 1))
abbrev p3 (L x y : Int) : Prop :=
  ¬ (L % 3 = 0 ∧ x % 3 = 0 ∧ y % 3 = 0)
abbrev goal3 (L x y : Int) : Prop :=
  L % 3 = 0 ∧ ((x % 3 = 0 ∧ y % 3 ≠ 0) ∨ (y % 3 = 0 ∧ x % 3 ≠ 0))

def test2 (L x y : Nat) : Bool :=
  if (four L x y).all (squ 16) then
    decide (p2 L x y → goal2 L x y)
  else true
def test3 (L x y : Nat) : Bool :=
  if (four L x y).all (squ 3) then
    decide (p3 L x y → goal3 L x y)
  else true

def scan (m : Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  (List.range m).all fun L => (List.range m).all fun x => (List.range m).all fun y => f L x y

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 22000 in
theorem scan2 : scan 16 test2 = true := by decide
theorem scan3 : scan 3 test3 = true := by decide

theorem apply_scan {f : Nat → Nat → Nat → Bool} {m L x y : Nat}
    (h : scan m f = true) (hL : L < m) (hx : x < m) (hy : y < m) : f L x y = true := by
  exact (List.all_eq_true.mp ((List.all_eq_true.mp (List.all_eq_true.mp h L (List.mem_range.mpr hL))) x
    (List.mem_range.mpr hx))) y (List.mem_range.mpr hy)

theorem resRange {a : Int} {m : Nat} (hm : 0 < m) : (a % (m : Int)).toNat < m := by
  have hp : (0 : Int) < (m : Int) := by omega
  have hn := Int.emod_nonneg a (by omega : (m : Int) ≠ 0)
  have ht := Int.emod_lt_of_pos a hp
  omega

theorem resCast {a : Int} {m : Nat} (hm : 0 < m) : Int.ofNat (a % (m : Int)).toNat = a % (m : Int) := by
  apply Int.toNat_of_nonneg
  apply Int.emod_nonneg
  omega

theorem resCastCoe {a : Int} {m : Nat} (hm : 0 < m) : ((a % (m : Int)).toNat : Int) = a % (m : Int) := resCast hm

theorem normCong (m : Int) {x y x' y' : Int}
    (hx : x % m = x' % m) (hy : y % m = y' % m) : norm x y % m = norm x' y' % m := by
  unfold norm
  rw [Int.add_emod (x*x), Int.add_emod (x'*x'), Int.mul_emod x x, Int.mul_emod y y,
    Int.mul_emod x' x', Int.mul_emod y' y', hx, hy]

theorem subCong (m : Int) {a b a' b' : Int}
    (ha : a % m = a' % m) (hb : b % m = b' % m) : (a-b)%m = (a'-b')%m := by
  rw [Int.sub_emod a b, Int.sub_emod a' b', ha,hb]

theorem squareResidue {m : Nat} (hm : 0 < m) {z r : Int} (h : z % (m:Int) = (r*r) % (m : Int)) :
  squ m z = true := by
  unfold squ
  apply List.any_eq_true.mpr
  refine ⟨(r%(m:Int)).toNat, List.mem_range.mpr (resRange hm), ?_⟩
  rw [resCast hm, ← Int.mul_emod, ← h, beq_self_eq_true]

theorem squareTransport {m : Nat} (hm : 0 < m) {L x y : Int}
    (hs : ∀ z ∈ four L x y, ∃ r : Int, z = r*r) :
  (four (L%(m:Int)) (x%(m:Int)) (y%(m:Int))).all (squ m) = true := by
  unfold four
  have ha : x % (m:Int) = (x%(m:Int))%(m:Int) := (Int.emod_emod _ _).symm
  have hb : y % (m:Int) = (y%(m:Int))%(m:Int) := (Int.emod_emod _ _).symm
  have hL : L % (m:Int) = (L%(m:Int))%(m:Int) := (Int.emod_emod _ _).symm
  have hc := subCong (m:Int) ha hL
  have hd := subCong (m:Int) hb hL
  have witness {z z' : Int} (hz : z ∈ four L x y) (he : z%(m:Int) = z'%(m:Int)) : squ m z' = true := by
    obtain ⟨r,hr⟩ := hs z hz
    apply squareResidue hm
    rw [← he,hr]
  have h1 := witness (show norm x y ∈ four L x y by simp [four]) (normCong (m:Int) ha hb)
  have h2 := witness (show norm (x-L) y ∈ four L x y by simp [four]) (normCong (m:Int) hc hb)
  have h3 := witness (show norm x (y-L) ∈ four L x y by simp [four]) (normCong (m:Int) ha hd)
  have h4 := witness (show norm (x-L) (y-L) ∈ four L x y by simp [four]) (normCong (m:Int) hc hd)
  simp [h1,h2,h3,h4]

theorem lift2 {L x y : Int} (hP : p2 L x y)
    (hs : ∀ z ∈ four L x y, ∃ r : Int, z = r*r) : goal2 L x y := by
  have hpos : 0 < (16 : Nat) := by decide
  have hc := apply_scan scan2 (resRange (a:=L) hpos) (resRange (a:=x) hpos) (resRange (a:=y) hpos)
  unfold test2 at hc
  simp only [resCastCoe hpos,squareTransport hpos hs,if_true,decide_eq_true_eq] at hc
  change p2 (L % 16) (x % 16) (y % 16) → goal2 (L % 16) (x % 16) (y % 16) at hc
  have h2 : (2 : Int) ∣ 16 := by decide
  have h4 : (4 : Int) ∣ 16 := by decide
  simpa only [p2,goal2,Int.emod_emod_of_dvd _ h2,Int.emod_emod_of_dvd _ h4] using hc
    (by simpa only [p2,Int.emod_emod_of_dvd _ h2] using hP)

theorem lift3 {L x y : Int} (hP : p3 L x y)
    (hs : ∀ z ∈ four L x y, ∃ r : Int, z = r*r) : goal3 L x y := by
  have hpos : 0 < (3 : Nat) := by decide
  have hc := apply_scan scan3 (resRange (a:=L) hpos) (resRange (a:=x) hpos) (resRange (a:=y) hpos)
  unfold test3 at hc
  simp only [resCastCoe hpos,squareTransport hpos hs,if_true,decide_eq_true_eq] at hc
  change p3 (L % 3) (x % 3) (y % 3) → goal3 (L % 3) (x % 3) (y % 3) at hc
  simpa only [p3,goal3,Int.emod_emod] using hc
    (by simpa only [p3,Int.emod_emod] using hP)

theorem necessary12 {L x y : Int} (h2 : p2 L x y) (h3 : p3 L x y)
    (hs : ∀ z ∈ four L x y, ∃ r : Int, z = r*r) : L % 12 = 0 := by
  have h4 := (lift2 h2 hs).1
  have h31 := (lift3 h3 hs).1
  omega
end MidsquareLocal
#print axioms MidsquareLocal.scan2
#print axioms MidsquareLocal.lift2
#print axioms MidsquareLocal.lift3
#print axioms MidsquareLocal.necessary12
