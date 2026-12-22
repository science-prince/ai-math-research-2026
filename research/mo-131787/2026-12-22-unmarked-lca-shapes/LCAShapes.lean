import Init

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace LCAShapes

/- An ordered presentation of a shape, before forgetting the order of branches.
   Feasible marks the mandatory vertices (zero or one child) and optionally
   marks any branching vertex. The link to actual LCA on the rooted graph
   and Pólya's unordered-multiset counting are proved separately on paper. -/
mutual
inductive Tree where
  | node : Forest → Tree
inductive Forest where
  | nil : Forest
  | cons : Tree → Forest → Forest
end

def mandatory : Forest → Nat
  | .nil | .cons _ .nil => 1
  | .cons _ (.cons _ _) => 0

def branches : Forest → Nat
  | .nil => 0
  | .cons _ ts => branches ts + 1

mutual
def size : Tree → Nat
  | .node ts => fsize ts + 1
def fsize : Forest → Nat
  | .nil => 0
  | .cons t ts => size t + fsize ts
end

mutual
def base : Tree → Nat
  | .node ts => fbase ts + mandatory ts
def fbase : Forest → Nat
  | .nil => 0
  | .cons t ts => base t + fbase ts
end

mutual
def Feasible : Tree → Nat → Prop
  | .node ts, n => ∃ m r, FFeasible ts m ∧ mandatory ts ≤ r ∧ r ≤ 1 ∧ n = m + r
def FFeasible : Forest → Nat → Prop
  | .nil, n => n = 0
  | .cons t ts, n => ∃ i j, Feasible t i ∧ FFeasible ts j ∧ n = i + j
end

theorem mandatory_le (ts : Forest) : mandatory ts ≤ 1 := by
  cases ts with
  | nil => decide
  | cons t tl => cases tl <;> simp [mandatory]

theorem degree_budget (ts : Forest) : 2 ≤ branches ts + 2 * mandatory ts := by
  cases ts with
  | nil => simp [branches, mandatory]
  | cons t tl =>
    cases tl with
    | nil => simp [branches, mandatory]
    | cons u rest =>
      simp only [branches, mandatory]
      omega

mutual
theorem base_le_size : ∀ t : Tree, base t ≤ size t
  | .node ts => by
    simp only [base, size]
    exact Nat.add_le_add (fbase_le_fsize ts) (mandatory_le ts)
theorem fbase_le_fsize : ∀ ts : Forest, fbase ts ≤ fsize ts
  | .nil => Nat.le_refl _
  | .cons t ts => by
    simp only [fbase, fsize]
    exact Nat.add_le_add (base_le_size t) (fbase_le_fsize ts)
end

mutual
theorem size_plus_one_le_twice_base : ∀ t : Tree, size t + 1 ≤ 2 * base t
  | .node ts => by
    simp only [size, base]
    have h := forest_budget ts
    have j := degree_budget ts
    omega
theorem forest_budget : ∀ ts : Forest, fsize ts + branches ts ≤ 2 * fbase ts
  | .nil => Nat.le_refl _
  | .cons t ts => by
    simp only [fsize, branches, fbase]
    have h := size_plus_one_le_twice_base t
    have j := forest_budget ts
    omega
end

theorem size_bound (t : Tree) : size t ≤ 2 * base t - 1 := by
  have h := size_plus_one_le_twice_base t
  omega

theorem interval_sum (a A b B n : Nat) (ha : a ≤ A) (hb : b ≤ B) :
    (∃ i j : Nat, a ≤ i ∧ i ≤ A ∧ b ≤ j ∧ j ≤ B ∧ n = i + j) ↔
      a + b ≤ n ∧ n ≤ A + B := by
  constructor
  · rintro ⟨i,j,hl,hr,gl,gr,h⟩
    omega
  · rintro ⟨lo,hi⟩
    by_cases h : n - b ≤ A
    · exact ⟨n - b,b,by omega,h,Nat.le_refl _,hb,by omega⟩
    · exact ⟨A,n-A,ha,Nat.le_refl _,by omega,by omega,by omega⟩

mutual
theorem feasible_iff (t : Tree) (n : Nat) : Feasible t n ↔ base t ≤ n ∧ n ≤ size t := by
  cases t with
  | node ts =>
    change (∃ m r, FFeasible ts m ∧ mandatory ts ≤ r ∧ r ≤ 1 ∧ n = m + r) ↔
      fbase ts + mandatory ts ≤ n ∧ n ≤ fsize ts + 1
    simp only [ffeasible_iff ts, and_assoc]
    exact interval_sum _ _ _ _ _ (fbase_le_fsize ts) (mandatory_le ts)
theorem ffeasible_iff (ts : Forest) (n : Nat) :
    FFeasible ts n ↔ fbase ts ≤ n ∧ n ≤ fsize ts := by
  cases ts with
  | nil => simp [FFeasible, fbase, fsize]
  | cons t ts =>
    change (∃ i j, Feasible t i ∧ FFeasible ts j ∧ n = i + j) ↔
      fbase (.cons t ts) ≤ n ∧ n ≤ fsize (.cons t ts)
    simp only [feasible_iff t, ffeasible_iff ts, fbase, fsize, and_assoc]
    exact interval_sum _ _ _ _ _ (base_le_size t) (fbase_le_fsize ts)
end

theorem seed_size_bound (t : Tree) (n : Nat) (h : Feasible t n) :
    n ≤ size t ∧ size t ≤ 2 * n - 1 := by
  obtain ⟨b,s⟩ := (feasible_iff t n).mp h
  have z := size_plus_one_le_twice_base t
  exact ⟨s,by omega⟩

/- Formal indicator identity underlying the difference of the two generating
   functions. Sum this over unmarked isomorphism classes on paper. -/
theorem interval_indicator (b s n : Nat) (h : b ≤ s) :
    (if b ≤ n ∧ n ≤ s then 1 else 0 : Nat) +
      (if s < n then 1 else 0 : Nat) =
      (if b ≤ n then 1 else 0 : Nat) := by
  by_cases a : b ≤ n <;> by_cases c : s < n <;> simp_all <;> omega

/- Euler transform via logarithmic derivative. State stores three sequences
   indexed from 0, b[0] = c[0] = 0 and e[0] = 1. -/
abbrev Rows := List Nat × List Nat × List Nat

def properDivMass (b : List Nat) (n : Nat) : Nat :=
  ((List.range' 1 (n-1)).map (fun j => if n % j = 0 then j * b.getD j 0 else 0)).sum

def crossMass (c e : List Nat) (n : Nat) : Nat :=
  ((List.range' 1 (n-1)).map (fun j => c.getD j 0 * e.getD (n-j) 0)).sum

def genStep (n : Nat) (rows : Rows) : Rows :=
  let (b,c,e) := rows
  let p := properDivMass b n
  let q := (p + crossMass c e n) / n
  let bnew := (if n = 1 then 1 else 0) + b.getD (n-1) 0 + q
  (b ++ [bnew], c ++ [p + n*bnew], e ++ [bnew + q])

def genRows (n : Nat) : Rows :=
  (List.range' 1 n).foldl (fun rows i => genStep i rows) ([0],[0],[1])

/- Total-size coefficients r[n] = e[n-1]. Store r[n] only after e[n-1]
   has been computed. -/
def sizeStep (n : Nat) (rows : Rows) : Rows :=
  let (r,c,e) := rows
  let rn := e.getD (n-1) 0
  let cn := properDivMass r n + n*rn
  let en := (cn + crossMass c e n) / n
  (r ++ [rn], c ++ [cn], e ++ [en])

def sizeRows (n : Nat) : Rows :=
  (List.range' 1 n).foldl (fun rows i => sizeStep i rows) ([0],[0],[1])

def attained (n : Nat) : List Nat :=
  let b := (genRows n).1
  let r := (sizeRows n).1
  (List.range' 1 n).map (fun k => (b.take (k+1)).sum - (r.take k).sum)

theorem base_prefix : (genRows 18).1 =
    [0,1,2,5,16,53,194,730,2868,11526,47370,197786,837467,3585696,
      15501423,67563442,296579626,1309973823,5817855174] := by
  decide +kernel

theorem size_prefix : (sizeRows 18).1 =
    [0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973,87811,
      235381,634847,1721159] := by decide +kernel

theorem attained_prefix : attained 18 =
    [1,2,6,20,69,254,964,3784,15195,62279,259346,1094971,4675901,
      20164838,87695307,384187122,1693925564,7511145891] := by decide +kernel

-- Rational Taylor certificate: exp(761/1296) > 16/9. Replacing exp by its
-- first four nonnegative terms suffices. This verifies the arithmetic
-- used in the paper bound rho < 2/9, not the analytic estimate itself.
theorem short_upper_radius_certificate :
    16 * (6 * 1296 ^ 3) < 9 * (6 * 1296 ^ 3 + 6 * 761 * 1296 ^ 2 +
      3 * 761 ^ 2 * 1296 + 761 ^ 3) := by decide +kernel

#print axioms LCAShapes.degree_budget
#print axioms LCAShapes.base_le_size
#print axioms LCAShapes.fbase_le_fsize
#print axioms LCAShapes.size_plus_one_le_twice_base
#print axioms LCAShapes.forest_budget
#print axioms LCAShapes.size_bound
#print axioms LCAShapes.interval_sum
#print axioms LCAShapes.feasible_iff
#print axioms LCAShapes.ffeasible_iff
#print axioms LCAShapes.seed_size_bound
#print axioms LCAShapes.interval_indicator
#print axioms LCAShapes.base_prefix
#print axioms LCAShapes.size_prefix
#print axioms LCAShapes.attained_prefix
#print axioms LCAShapes.short_upper_radius_certificate

end LCAShapes
