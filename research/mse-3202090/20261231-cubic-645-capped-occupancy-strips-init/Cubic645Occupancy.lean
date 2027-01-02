import Init

namespace Cubic645Quantile

def floorPrefix (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => floorPrefix s n + n/s

def corrected (n s r : Int) : Int :=
  n*n-s*n+r*(s-r)

private theorem ordinary_step (n s r : Int) :
    corrected (n+1) s (r+1) = corrected n s r + 2*(n-r) := by
  unfold corrected
  grind only

private theorem wrap_step (n s : Int) :
    corrected (n+1) s 0 = corrected n s (s-1) + 2*(n-(s-1)) := by
  unfold corrected
  grind only

theorem floorPrefix_eq_rangeSum (s n : Nat) :
    floorPrefix s n=((List.range n).map (fun j=>j/s)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [floorPrefix,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,ih]

theorem floorPrefix_identity (s n : Nat) (hs : 0<s) :
    2*(s:Int)*(floorPrefix s n:Int) =
      corrected (n:Int) (s:Int) (↑(n%s : Nat):Int) := by
  induction n with
  | zero => simp [floorPrefix,corrected]
  | succ n ih =>
    have qn : (s:Int)*↑(n/s : Nat)+↑(n%s : Nat)=(n:Int) := by
      simpa only [Int.natCast_add,Int.natCast_mul] using
        congrArg (fun v : Nat => (v:Int)) (Nat.div_add_mod n s)
    have hmod : (n+1)%s=(n%s+1)%s := (Nat.mod_add_mod n s 1).symm
    change 2*(s:Int)*↑(floorPrefix s n+n/s : Nat) =
      corrected (↑(n+1 : Nat):Int) (s:Int) (↑((n+1)%s : Nat):Int)
    simp only [Int.natCast_add,Int.natCast_one]
    calc
      _ = 2*(s:Int)*(floorPrefix s n:Int) + 2*((n:Int)-(↑(n%s : Nat):Int)) := by
        rw [←qn]
        grind only
      _ = corrected (n:Int) (s:Int) (↑(n%s : Nat):Int) +
            2*((n:Int)-(↑(n%s : Nat):Int)) := by rw [ih]
      _ = _ := by
        by_cases hc : n%s+1<s
        · have eq : (n+1)%s=n%s+1 := hmod.trans (Nat.mod_eq_of_lt hc)
          rw [eq,Int.natCast_add_one]
          exact (ordinary_step (n:Int) (s:Int) (↑(n%s : Nat):Int)).symm
        · have hm := Nat.mod_lt n hs
          have eq0 : n%s+1=s := by omega
          have eq : (n+1)%s=0 := by rw [hmod,eq0,Nat.mod_self]
          have z : (↑(n%s : Nat):Int)=(s:Int)-1 := by omega
          rw [eq,Int.natCast_zero,z]
          exact (wrap_step (n:Int) (s:Int)).symm

theorem floorPrefix_lower (s n : Nat) (hs : 0<s) :
    (n:Int)*(n:Int)-(s:Int)*(n:Int) ≤ 2*(s:Int)*(floorPrefix s n:Int) := by
  rw [floorPrefix_identity s n hs]
  unfold corrected
  have r0 : (0:Int) ≤ (↑(n%s : Nat):Int) := by omega
  have r1 : (0:Int) ≤ (s:Int)-(↑(n%s : Nat):Int) := by
    have h := Nat.mod_lt n hs
    omega
  have prod := Int.mul_nonneg r0 r1
  omega

def stripBound (r s n : Int) : Int := n*r*s-n*n

theorem six_strip_capacity (r s k a b c : Int)
    (haP : s*a≤stripBound r s k) (haN : -(s*a)≤stripBound r s k)
    (hbP : s*b≤stripBound r s (2*k)) (hbN : -(s*b)≤stripBound r s (2*k))
    (hcP : s*c≤stripBound r s (3*k)) (hcN : -(s*c)≤stripBound r s (3*k)) :
    s*(2*a+2*b+c) ≤ 9*k*r*s-19*k*k ∧ -(s*(2*a+2*b+c)) ≤ 9*k*r*s-19*k*k := by
  have ec : 2*stripBound r s k+2*stripBound r s (2*k)+stripBound r s (3*k) =
      9*k*r*s-19*k*k := by unfold stripBound; grind only
  have ed : s*(2*a+2*b+c)=2*(s*a)+2*(s*b)+s*c := by grind only
  rw [ed,←ec]
  constructor <;> omega

#print axioms floorPrefix_eq_rangeSum
#print axioms floorPrefix_identity
#print axioms floorPrefix_lower
#print axioms six_strip_capacity

end Cubic645Quantile

namespace Cubic645Occupancy

def prefixCount (xs : List Nat) (d : Nat) : Nat :=
  xs.countP (fun x=>decide (x<d))

def deficit (d : Nat) (xs : List Nat) : Nat :=
  (xs.map (fun x=>d-x)).sum

theorem prefixCount_succ (xs : List Nat) (d : Nat) :
    prefixCount xs (d+1)=prefixCount xs d+xs.count d := by
  unfold prefixCount
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons,List.countP_cons,List.count_cons,ih]
    by_cases lt : x<d
    · have lt' : x<d+1 := by omega
      have ne : x≠d := by omega
      simp [lt,lt',ne] <;> omega
    · by_cases eq : x=d
      · subst x
        simp <;> omega
      · have lt' : ¬x<d+1 := by omega
        simp [lt,lt',eq]

theorem prefix_capacity (xs : List Nat) (d s : Nat)
    (cap : ∀ j, xs.count j≤s) : prefixCount xs d≤d*s := by
  induction d with
  | zero => simp [prefixCount]
  | succ d ih =>
    rw [prefixCount_succ,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih (cap d)

theorem deficit_succ (xs : List Nat) (d : Nat) :
    deficit (d+1) xs=deficit d xs+prefixCount xs (d+1) := by
  unfold deficit prefixCount
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.countP_cons,ih]
    by_cases h : x<d+1 <;> simp [h] <;> omega

theorem support_integral (xs : List Nat) (d : Nat) :
    d*xs.length≤xs.sum+deficit d xs := by
  unfold deficit
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

private theorem deficit_zero (xs : List Nat) : deficit 0 xs=0 := by
  unfold deficit
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.zero_sub,Nat.zero_add]
    simpa only [Nat.zero_sub] using ih

theorem twice_deficit_bound (xs : List Nat) (d s : Nat)
    (cap : ∀ j, xs.count j≤s) : 2*deficit d xs≤s*d*(d+1) := by
  induction d with
  | zero => simp [deficit_zero]
  | succ d ih =>
    have pre := prefix_capacity xs (d+1) s cap
    have ec : s*(d+1)*((d+1)+1)=s*d*(d+1)+2*((d+1)*s) := by grind only
    rw [deficit_succ,ec]
    omega

theorem cap_sum_corrected (s : Nat) (xs : List Nat) (hs : 0<s)
    (cap : ∀ j, xs.count j≤s) :
    Cubic645Quantile.corrected (xs.length:Int) (s:Int) (↑(xs.length%s : Nat):Int)
      ≤2*(s:Int)*(xs.sum:Int) := by
  let S : Int := s
  let N : Int := xs.length
  let D : Int := (↑(xs.length/s : Nat):Int)
  let U : Int := (↑(xs.length%s : Nat):Int)
  let sum : Int := xs.sum
  let Qd : Int := deficit (xs.length/s) xs
  change Cubic645Quantile.corrected N S U ≤ 2*S*sum
  have hS : 0≤S := by dsimp only [S]; omega
  have hU : 0≤U := by dsimp only [U]; omega
  have Ucap : 0≤S-U := by
    have hh := Nat.mod_lt xs.length hs
    dsimp only [S,U]
    omega
  have qn : N=S*D+U := by
    simpa only [N,S,D,U,Int.natCast_add,Int.natCast_mul] using
      (congrArg (fun w : Nat => (w:Int)) (Nat.div_add_mod xs.length s)).symm
  have support : D*N≤sum+Qd := by
    simpa only [D,N,sum,Qd,Int.natCast_add,Int.natCast_mul] using
      Int.ofNat_le.mpr (support_integral xs (xs.length/s))
  have two : ((2:Nat):Int)=2 := by decide
  have dcap : 2*Qd≤S*D*(D+1) := by
    simpa only [S,D,Qd,Int.natCast_add,Int.natCast_mul,Int.natCast_one,two] using
      Int.ofNat_le.mpr (twice_deficit_bound xs (xs.length/s) s cap)
  have p1 := Int.mul_le_mul_of_nonneg_left support (show 0≤2*S by omega)
  have p2 := Int.mul_le_mul_of_nonneg_left dcap hS
  have mulsum : 2*S*(sum+Qd)=2*S*sum+S*(2*Qd) := by grind only
  rw [mulsum] at p1
  have bound : 2*S*(D*N)-S*(S*D*(D+1))≤2*S*sum := by omega
  have alg : 2*S*(D*N)-S*(S*D*(D+1))=Cubic645Quantile.corrected N S U := by
    rw [qn]
    unfold Cubic645Quantile.corrected
    grind only
  rwa [alg] at bound

theorem cap_sum_ge_floorPrefix (s : Nat) (xs : List Nat) (hs : 0<s)
    (cap : ∀ j, xs.count j≤s) : Cubic645Quantile.floorPrefix s xs.length≤xs.sum := by
  have h := cap_sum_corrected s xs hs cap
  rw [←Cubic645Quantile.floorPrefix_identity s xs.length hs] at h
  have hS : (0:Int)<2*(s:Int) := by omega
  exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_left h hS)

#print axioms prefixCount_succ
#print axioms prefix_capacity
#print axioms deficit_succ
#print axioms support_integral
#print axioms twice_deficit_bound
#print axioms cap_sum_corrected
#print axioms cap_sum_ge_floorPrefix

end Cubic645Occupancy
