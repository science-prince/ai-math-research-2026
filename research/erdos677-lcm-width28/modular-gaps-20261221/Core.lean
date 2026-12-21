import Lean

namespace E677Shift

def block (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => block n k * (n + (k+1))

theorem block_mod_congr {q n m : Nat} (h : n % q = m % q) (k : Nat) :
    block n k % q = block m k % q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (block n k * (n + (k+1))) % q = (block m k * (m + (k+1))) % q
    have hadd : (n + (k+1)) % q = (m + (k+1)) % q := by
      rw [Nat.add_mod n (k+1) q, Nat.add_mod m (k+1) q, h]
    rw [Nat.mul_mod (block n k) (n+(k+1)), Nat.mul_mod (block m k) (m+(k+1)), ih, hadd]

private theorem mod_mul_left (x y q : Nat) : (x % q * y) % q = (x * y) % q := by
  rw [Nat.mul_comm (x % q) y, Nat.mul_mod_mod, Nat.mul_comm y x]

theorem cancel_mod (q a b u x y : Nat) (hu : (u * a) % q = 1)
    (h : (a*x) % q = (b*y) % q) :
    x % q = (((u*b) % q) * y) % q := by
  calc
    x % q = ((((u*a)%q) * x) % q) := by simp [hu]
    _ = ((u*a)*x) % q := mod_mul_left _ _ _
    _ = (u*(a*x)) % q := by rw [Nat.mul_assoc]
    _ = (u%q * ((a*x)%q)) % q := Nat.mul_mod _ _ _
    _ = (u%q * ((b*y)%q)) % q := by rw [h]
    _ = (u*(b*y)) % q := (Nat.mul_mod _ _ _).symm
    _ = ((u*b)*y) % q := by rw [Nat.mul_assoc]
    _ = (((u*b)%q)*y) % q := (mod_mul_left _ _ _).symm

structure Row where
  q : Nat
  shifts : List Nat
  allowed : List Nat

def possible (k q : Nat) (ds : List Nat) : List Nat :=
  let E := ds.flatMap (fun d => (List.range q).map (fun t =>
    (block (t+d) k % q, block t k % q)))
  (List.range q).filter (fun r => E.any (fun (x,y) => decide (x = (r*y) % q)))

def Row.sound (k : Nat) (R : Row) : Prop :=
  0 < R.q ∧ possible k R.q R.shifts = R.allowed

def Row.pass (R : Row) (p : Nat × Nat) : Bool :=
  let q := R.q
  let u := (p.1 % q) ^ (q-2) % q
  if (u * p.1) % q = 1 then decide ((u * p.2) % q ∈ R.allowed) else true

theorem rowPass {R : Row} {k n d a b : Nat}
    (hS : R.sound k) (hd : d % R.q ∈ R.shifts)
    (heq : a * block (n+d) k = b * block n k) :
    R.pass (a,b) = true := by
  unfold Row.pass
  dsimp only
  let q := R.q
  let u := (a % q) ^ (q-2) % q
  change (if (u * a) % q = 1 then decide ((u*b)%q ∈ R.allowed) else true) = true
  split
  · rename_i hinv
    rw [decide_eq_true_eq]
    have hmod : (a*block (n+d) k)%q = (b*block n k)%q := congrArg (fun x : Nat => x%q) heq
    have hleft := block_mod_congr (q := q) (n := n+d) (m := n%q + d%q)
      (Nat.add_mod n d q) k
    have hright := block_mod_congr (q := q) (n := n) (m := n%q) (Nat.mod_mod n q).symm k
    have hrow := cancel_mod q a b u (block (n+d) k) (block n k) hinv hmod
    rw [hleft] at hrow
    have hrow' : block (n%q+d%q) k % q = ((u*b)%q * (block (n%q) k % q)) % q := by
      calc
        _ = (((u*b)%q) * block n k) % q := hrow
        _ = (((u*b)%q) * (block n k % q)) % q := (Nat.mul_mod_mod _ _ _).symm
        _ = _ := by rw [hright]
    rw [← hS.2]
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ hS.1), ?_⟩
    apply List.any_eq_true.mpr
    refine ⟨(block (n%q+d%q) k %q, block (n%q) k %q), ?_, ?_⟩
    · apply List.mem_flatMap.mpr
      exact ⟨d%q, hd, List.mem_map.mpr ⟨n%q, List.mem_range.mpr (Nat.mod_lt _ hS.1), rfl⟩⟩
    · exact decide_eq_true hrow'
  · rfl

def primePowers (k p : Nat) : List Nat :=
  ((List.range k).map (fun j => p^(j+1))).filter (fun P => decide (P < k))

def expAt (k p n : Nat) : Nat :=
  ((primePowers k p).map (fun P =>
    (((List.range k).filter (fun i => decide ((n+(i+1))%P=0))).length - 1))).sum

def caps (k : Nat) : List (Nat × Nat) :=
  (([2,3,5,7,11,13,17,19,23] : List Nat).filter (fun p => decide (p < k))).map
    (fun p =>
      let N := (primePowers k p).getLastD 1
      let Es := (List.range N).map (expAt k p)
      (p, Es.foldl max 0 - Es.foldl min k))

def options (p e : Nat) : List (Nat × Nat) :=
  ((List.range e).map (fun j => (p^(j+1),1))) ++
     (1,1) :: ((List.range e).map (fun j => (1,p^(j+1))))

def pairs : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(1,1)]
  | (p,e)::pr =>
    let rest := pairs pr
    (options p e).flatMap (fun (a,b) => rest.map (fun (c,d) => (a*c,b*d)))

def pool (k : Nat) : List (Nat × Nat) :=
  (pairs (caps k)).filter (fun (a,b) => decide (a<b))

def survivors (k : Nat) (Rs : List Row) : List (Nat × Nat) :=
  (pool k).filter (fun p => Rs.all (fun r => r.pass p))

theorem fromCertificate {k : Nat} {Rs : List Row}
    (hRs : ∀ r, r ∈ Rs → r.sound k) (hEmpty : survivors k Rs = []) :
    ∀ a b n d : Nat, (a,b) ∈ pool k →
      (∀ r, r ∈ Rs → d % r.q ∈ r.shifts) →
      a * block (n+d) k ≠ b * block n k := by
  intro a b n d hp hd heq
  have ht : Rs.all (fun r => r.pass (a,b)) = true := List.all_eq_true.mpr (fun r hr =>
    rowPass (hRs r hr) (hd r hr) heq)
  exact (List.filter_eq_nil_iff.mp hEmpty (a,b) hp) ht
end E677Shift
#print axioms E677Shift.fromCertificate
