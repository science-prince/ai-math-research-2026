import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace MeanCone

def tot : List (Int × Int) → Int
  | [] => 0
  | (_,w)::t => w + tot t

def vertex (x : Int) : List (Int × Int) → Int
  | [] => 0
  | (d,w)::t => w * (x+d) + vertex (x+d) t

def gaps : List (Int × Int) → Int
  | [] => 0
  | (d,w)::t => d * (w + tot t) + gaps t

theorem vertex_gap (x : Int) (t : List (Int × Int)) :
    vertex x t = x * tot t + gaps t := by
  induction t generalizing x with
  | nil => simp [vertex,tot,gaps]
  | cons h t ih =>
    rcases h with ⟨d,w⟩
    simp only [vertex, tot, gaps, ih, Int.add_mul, Int.mul_add]
    rw [Int.mul_comm w x, Int.mul_comm w d]
    omega

theorem translation_cancel (x w : Int) (t : List (Int × Int))
    (hc : w + tot t = 0) :
    w*x + vertex x t = gaps t := by
  rw [vertex_gap, Int.mul_comm w x]
  have key : x*w + x*tot t = 0 := by rw [← Int.mul_add, hc, Int.mul_zero]
  omega

theorem nested_collision (a b k l : Int) :
    (k+l)*a = k*(a+b) ↔ l*a=k*b := by
  simp only [Int.add_mul,Int.mul_add]
  omega

theorem shared_equal_size (a b z k : Int) (hk : 0 < k) :
    k*(a+z)=k*(b+z) ↔ a=b := by
  constructor
  · intro h
    have e : k*(a-b)=0 := by
      simp only [Int.mul_sub]
      simp only [Int.mul_add] at h
      omega
    have h₀ := Int.mul_eq_zero.mp e
    rcases h₀ with f|f
    · omega
    · omega
  · intro h; rw [h]

theorem two_level (q p x : Int) :
    p*x - q*x = (p-q)*x := by rw [Int.sub_mul]

theorem three_levels (q p : Int) (hq : 0 < q) (hp : q < p) :
    -q < 0 ∧ 0 < p-q ∧ p-q < p := by omega

def dot : List (Int × Int) → Int
  | [] => 0
  | (c,g)::r => c*g + dot r

def nonnegCone : List (Int × Int) → Prop
  | [] => True
  | (c,g)::r => 0 ≤ c ∧ 0 < g ∧ nonnegCone r

def hasPos : List (Int × Int) → Prop
  | [] => False
  | (c,_)::r => 0 < c ∨ hasPos r

theorem one_sign_nonneg (r : List (Int × Int)) (h : nonnegCone r) :
    0 ≤ dot r := by
  induction r with
  | nil => simp [dot]
  | cons hd r ih =>
    rcases hd with ⟨c,g⟩
    rcases h with ⟨c0,g0,hr⟩
    have h1 := Int.mul_nonneg c0 (Int.le_of_lt g0)
    have h2 := ih hr
    simp only [dot]
    omega

theorem one_sign_ne (r : List (Int × Int)) (h : nonnegCone r)
    (hp : hasPos r) : dot r ≠ 0 := by
  induction r with
  | nil => exact hp.elim
  | cons hd r ih =>
    rcases hd with ⟨c,g⟩
    rcases h with ⟨c0,g0,hr⟩
    have h1 := Int.mul_nonneg c0 (Int.le_of_lt g0)
    have h2 := one_sign_nonneg r hr
    simp only [hasPos] at hp
    simp only [dot]
    rcases hp with cp | hp
    · have := Int.mul_pos cp g0
      omega
    · have := ih hr hp
      omega

def pm : List Int → Int
  | [] => 0
  | c::r => (if 0 < c then c else 0) + pm r

def nm : List Int → Int
  | [] => 0
  | c::r => (if c < 0 then -c else 0) + nm r

def balance (P N : Int) : List Int → List (Int × Int)
  | [] => []
  | c::r =>
    (c, if 0 < c then N else if c < 0 then P else 1)::balance P N r

theorem mass_pos_nonneg (l : List Int) : 0 ≤ pm l := by
  induction l with
  | nil => simp [pm]
  | cons c l ih => simp only [pm]; split <;> omega

theorem mass_neg_nonneg (l : List Int) : 0 ≤ nm l := by
  induction l with
  | nil => simp [nm]
  | cons c l ih => simp only [nm]; split <;> omega

theorem mass_pos_gt (l : List Int) (h : ∃ c ∈ l, 0 < c) : 0 < pm l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases h with ⟨c,hc,hp⟩
    rcases List.mem_cons.mp hc with eq | hm
    · subst c
      have q := mass_pos_nonneg l
      simp [pm,hp]
      omega
    · have q := ih ⟨c,hm,hp⟩
      simp only [pm]
      split <;> omega

theorem mass_neg_gt (l : List Int) (h : ∃ c ∈ l, c < 0) : 0 < nm l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases h with ⟨c,hc,hp⟩
    rcases List.mem_cons.mp hc with eq | hm
    · subst c
      have q := mass_neg_nonneg l
      simp [nm,hp]
      omega
    · have q := ih ⟨c,hm,hp⟩
      simp only [nm]
      split <;> omega

theorem balance_dot (P N : Int) (l : List Int) :
    dot (balance P N l) = N*pm l - P*nm l := by
  induction l with
  | nil => simp [balance,dot,pm,nm]
  | cons c r ih =>
    simp only [balance,dot,pm,nm,ih]
    by_cases h : 0 < c
    · have h' : ¬c < 0 := by omega
      simp only [if_pos h, if_neg h', Int.mul_add, Int.zero_add]
      rw [Int.mul_comm c N]
      omega
    · simp only [if_neg h, Int.zero_add]
      by_cases h' : c < 0
      · simp only [if_pos h', Int.mul_add, Int.mul_neg]
        rw [Int.mul_comm c P]
        omega
      · simp only [if_neg h', Int.zero_add, Int.mul_one]
        omega

theorem balanced_exists (l : List Int) (hp : ∃ c ∈ l, 0 < c)
    (hn : ∃ c ∈ l, c < 0) :
    0 < pm l ∧ 0 < nm l ∧ dot (balance (pm l) (nm l) l) = 0 := by
  refine ⟨mass_pos_gt l hp,mass_neg_gt l hn,?_⟩
  rw [balance_dot,Int.mul_comm (nm l) (pm l),Int.sub_self]

theorem balance_positive (P N : Int) (hp : 0 < P) (hn : 0 < N)
    (l : List Int) (v : Int × Int) (hv : v ∈ balance P N l) : 0 < v.2 := by
  induction l with
  | nil => simp [balance] at hv
  | cons c r ih =>
    simp only [balance,List.mem_cons] at hv
    rcases hv with eq | hm
    · subst v
      simp only
      split <;> first | exact hn | (split <;> omega)
    · exact ih hm

theorem balanced_positive_zero (l : List Int) (hp : ∃ c ∈ l, 0 < c)
    (hn : ∃ c ∈ l, c < 0) :
    ∃ P N, (∀ v ∈ balance P N l, 0 < v.2) ∧ dot (balance P N l) = 0 := by
  rcases balanced_exists l hp hn with ⟨p,n,h⟩
  exact ⟨pm l,nm l,balance_positive _ _ p n l,h⟩

theorem pair_balance (p q : Int) : p*(-q)+q*p = 0 := by
  rw [Int.mul_neg,Int.mul_comm p q]
  omega

theorem cross_pivot (p q r s : Int) (h : r*(-q) + s*p = 0) :
    s*p = r*q := by
  rw [Int.mul_neg] at h
  omega

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def choose (n k : Nat) : Nat := fact n / (fact k * fact (n-k))

def safeWalk (u v w : Int) : Nat → Nat → Nat → Nat → Nat
  | 0,i,j,k => if i+j+k=0 then 1 else 0
  | f+1,i,j,k =>
    if (i : Int)*u + (j : Int)*v + (k : Int)*w < 0 then 0
    else if i+j+k=0 then 1
    else (if i=0 then 0 else safeWalk u v w f (i-1) j k)
       + (if j=0 then 0 else safeWalk u v w f i (j-1) k)
       + (if k=0 then 0 else safeWalk u v w f i j (k-1))

def aggregate (active : Bool) (s : Nat) : Nat :=
  ((List.range (s+1)).flatMap fun a =>
    (List.range (s+1)).map fun b =>
      if a=0 || a>b || a+b>s || (a=b && a+b<s) then 0
      else
        let c := s-a-b
        let ways := fact s / (fact a * fact b * fact c)
        let rem := if active then ways -
          2 * safeWalk (b+c) (-((a+c : Nat) : Int)) (((b-a : Nat)) : Int) s a b c
          else ways
        rem / (if a=b then 2 else 1)).sum

def lifted (active : Bool) (n : Nat) : Nat :=
  ((List.range (n+1)).map fun s => choose n s * aggregate active s).sum

theorem mixed_support : ((List.range 9).drop 2 |>.map (aggregate true)) =
    [0,1,9,37,158,530,1847] := by decide

theorem all_support : ((List.range 9).drop 2 |>.map (aggregate false)) =
    [1,3,19,65,241,770,2507] := by decide

theorem exact_active_seven : lifted true 7 = 2763 := by decide
theorem exact_active_eight : lifted true 8 = 13269 := by decide
theorem exact_all_eight : lifted false 8 = 20581 := by decide

#print axioms vertex_gap
#print axioms translation_cancel
#print axioms nested_collision
#print axioms shared_equal_size
#print axioms two_level
#print axioms three_levels
#print axioms one_sign_nonneg
#print axioms one_sign_ne
#print axioms mass_pos_nonneg
#print axioms mass_neg_nonneg
#print axioms mass_pos_gt
#print axioms mass_neg_gt
#print axioms balance_dot
#print axioms balanced_exists
#print axioms balance_positive
#print axioms balanced_positive_zero
#print axioms pair_balance
#print axioms cross_pivot
#print axioms mixed_support
#print axioms all_support
#print axioms exact_active_seven
#print axioms exact_active_eight
#print axioms exact_all_eight

end MeanCone
