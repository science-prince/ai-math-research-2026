import Init

namespace SquareAdditiveLocalMin

theorem sqEven_mod4 (r : Nat) (h : r % 2 = 0) : r*r % 4 = 0 := by
  rw [Nat.mul_mod]
  have h' : r%4=0 ∨ r%4=2 := by omega
  rcases h' with h'|h' <;> simp [h']

theorem sqOdd_mod8 (r : Nat) (h : r % 2 = 1) : r*r % 8 = 1 := by
  rw [Nat.mul_mod]
  have h' : r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7 := by omega
  rcases h' with h'|h'|h'|h' <;> simp [h']

theorem sqZero_mod16 (r : Nat) (h : r*r % 8 = 0) : r*r % 16 = 0 := by
  have h' : r%4=0 := by
    rw [Nat.mul_mod] at h
    have q : r%8=0 ∨ r%8=1 ∨ r%8=2 ∨ r%8=3 ∨ r%8=4 ∨ r%8=5 ∨ r%8=6 ∨ r%8=7 := by omega
    rcases q with q|q|q|q|q|q|q|q <;> (rw [q] at h; omega)
  rw [Nat.mul_mod]
  have t : r%16=0 ∨ r%16=4 ∨ r%16=8 ∨ r%16=12 := by omega
  rcases t with t|t|t|t <;> simp [t]

theorem sqFour_mod32 (r : Nat) (h : r*r % 8 = 4) : r*r % 32 = 4 := by
  have h' : r%4=2 := by
    rw [Nat.mul_mod] at h
    have q : r%8=0 ∨ r%8=1 ∨ r%8=2 ∨ r%8=3 ∨ r%8=4 ∨ r%8=5 ∨ r%8=6 ∨ r%8=7 := by omega
    rcases q with q|q|q|q|q|q|q|q <;> (rw [q] at h; omega)
  rw [Nat.mul_mod]
  have t : r%32=2 ∨ r%32=6 ∨ r%32=10 ∨ r%32=14 ∨
      r%32=18 ∨ r%32=22 ∨ r%32=26 ∨ r%32=30 := by omega
  rcases t with t|t|t|t|t|t|t|t <;> simp [t]

theorem parity_rectangle (a b c d : Nat)
    (ha : a%2=0) (hb : b%2=0) (hc : c%2=1) (hd : d%2=1) :
    a*a+b*b ≠ c*c+d*d := by
  have ha4 := sqEven_mod4 a ha
  have hb4 := sqEven_mod4 b hb
  have hc4 : c*c%4=1 := by have q := sqOdd_mod8 c hc; omega
  have hd4 : d*d%4=1 := by have q := sqOdd_mod8 d hd; omega
  omega

theorem rootZero_gap (p a a' b r s : Nat)
    (hr : p ∣ r) (hs : p ∣ s) (h : a+b=r*r) (h' : a'+b=s*s) :
    p*p ∣ a-a' := by
  have hd := Nat.dvd_sub (Nat.mul_dvd_mul hr hr) (Nat.mul_dvd_mul hs hs)
  rw [← h, ← h', Nat.add_sub_add_right] at hd
  exact hd

def c2 (n : Nat) := n*(n-1)/2
def u2 (n : Nat) := (n-2)+(n-4)+(n-4)
def cost4B (t u z : Nat) :=
  3*c2 t+u2 t+5*c2 u+u2 u+4*c2 z+u2 z+2*u*z
def cost4A (e u : Nat) :=
  3*c2 (5-e)+u2 (5-e)+(if u=0 then 8 else 9)*c2 e+u2 e
def small := [1,2,3,4]
def positions := [0,1,2,3,4]

theorem four_mixed_table :
  (small.all fun e => small.all fun t => (List.range (6-t)).all fun u =>
     70 ≤ 40+cost4A e u+cost4B t u (5-t-u)) = true := by decide

theorem five_mixed_table :
  (small.all fun e =>
     70 ≤ 55+3*c2 (5-e)+u2 (5-e)+5*c2 e+u2 e) = true := by decide

theorem six_min_pairs :
  (positions.all fun x => positions.all fun y => positions.all fun z =>
     !(x+y+z==5) || (2 ≤ c2 x+c2 y+c2 z)) = true := by decide

theorem odd_case_total : 6*c2 5+2*u2 5 = 70 := by decide

def oddPrimes : List (Nat × Nat) :=
  [(3,24),(5,14),(7,10),(11,7),(13,6),(17,4),(19,4),(23,3),
   (29,2),(31,2),(37,2),(43,1),(47,1)]

def divisor := 2^70 * (oddPrimes.map fun (p,k) => p^k).prod

theorem divisor_exact :
  divisor = 16012602509880447702844892214362401286495050230461449120752018909959639846092800000000000000 := by decide

theorem product_span_bracket :
  27*6452120065^10 < 2^8*7^7*divisor ∧ 2^8*7^7*divisor < 27*6452120066^10 := by decide

theorem root400_height :
  27*6400000000^10 < 2^8*7^7*divisor ∧ 400^2=2*80000 ∧ 80000^2=6400000000 := by decide

theorem spanFekete_boundary : 256*7^7=210827008 ∧ 784^2*343=256*7^7 := by decide

def squareResidues (p : Nat) : List Nat :=
  ((List.range p).map fun r => r*r%p).eraseDups

def suffixes : List Nat → List (List Nat)
  | [] => []
  | x::xs => (x::xs)::suffixes xs

def multisets : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, xs => (suffixes xs).flatMap (fun ys =>
      match ys with | [] => [] | x::_ => (multisets k ys).map (x::·))

def counts (k : Nat) (xs : List Nat) := (xs.filter fun x => x==k).length
def lowU (p n : Nat) := if p=3 then n-3 else 0
def lowSavings (p n : Nat) := c2 n - lowU p n

def existsA (p : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], m, _ => m==0
  | (a,n)::xs, m, budget =>
    (List.range (m+1)).any fun k =>
      let cost := if k==0 then 0 else if n==0 then c2 k + lowU p k else 2*c2 k+lowSavings p n
      (a != 0 || k != 0) && decide (cost≤budget) && existsA p xs (m-k) (budget-cost)

def noBelowB (p v : Nat) (qr B : List Nat) : Bool :=
  let C := B.eraseDups
  let bbase := (C.map fun b => let n := counts b B; c2 n + lowU p n).sum
  if bbase ≥ v then true else
    let allowed := (List.range p).filter fun a => C.all fun b => qr.contains ((a+b)%p)
    let A := allowed.map fun a => (a, counts ((p-a)%p) B)
    !existsA p A 5 (v-1-bbase)

def noBelow (p v : Nat) : Bool :=
  let qr := squareResidues p
  (multisets 4 qr).all (fun B => noBelowB p v qr (1::B))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3_min : noBelow 3 24 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_min : noBelow 5 14 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_min : noBelow 7 10 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_min : noBelow 11 7 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_min : noBelow 13 6 = true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p17_min : noBelow 17 4 = true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p19_min : noBelow 19 4 = true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p23_min : noBelow 23 3 = true := by decide

def zeroBanks : List (Nat × List Nat × List Nat) :=
  [(41,[0,8,31,39,40],[0,1,2,10,33]),(53,[0,6,36,42,43],[0,1,4,10,11]),
   (59,[0,4,19,25,45],[0,1,3,41,49]),(61,[0,15,41,56,57],[0,1,4,5,19]),
   (67,[0,15,21,25,35],[0,1,4,14,56]),(71,[0,1,2,4,8],[0,1,2,4,8]),
   (73,[0,69,70,71,72],[0,1,2,3,4]),(79,[0,9,18,19,21],[0,1,2,4,31]),
   (83,[0,25,26,27,37],[0,1,3,4,11]),(89,[0,16,67,79,88],[0,1,2,5,18]),
   (97,[0,93,94,95,96],[0,1,2,3,4]),(101,[0,16,19,76,96],[0,1,4,5,6]),
   (103,[0,13,15,28,59],[0,1,2,4,13]),(107,[0,9,33,36,86],[0,1,3,4,16]),
   (109,[0,25,60,80,105],[0,1,3,4,20]),(113,[0,7,49,81,98],[0,1,2,4,7]),
   (127,[0,17,30,34,60],[0,1,2,4,8]),(131,[0,12,35,45,61],[0,1,3,4,13])]

theorem zero_prime_census :
  (zeroBanks.all fun (p,A,B) =>
    A.eraseDups.length == 5 && B.eraseDups.length == 5 &&
    A.all (· < p) && B.all (· < p) &&
    A.all (fun a => B.all (fun b => (squareResidues p).contains ((a+b)%p)))) = true := by decide

#print axioms sqEven_mod4
#print axioms sqOdd_mod8
#print axioms sqZero_mod16
#print axioms sqFour_mod32
#print axioms parity_rectangle
#print axioms rootZero_gap
#print axioms four_mixed_table
#print axioms five_mixed_table
#print axioms six_min_pairs
#print axioms odd_case_total
#print axioms divisor_exact
#print axioms product_span_bracket
#print axioms root400_height
#print axioms spanFekete_boundary
#print axioms p3_min
#print axioms p5_min
#print axioms p7_min
#print axioms p11_min
#print axioms p13_min
#print axioms p17_min
#print axioms p19_min
#print axioms p23_min
#print axioms zero_prime_census
end SquareAdditiveLocalMin
