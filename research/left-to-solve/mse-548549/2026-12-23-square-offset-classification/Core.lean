import Init

namespace RepdigitSquareOffset

theorem twoPowPos (n : Nat) : 0 < 2^n := Nat.pow_pos (by decide)
theorem fivePowPos (n : Nat) : 0 < 5^n := Nat.pow_pos (by decide)

theorem twoPowEven {n : Nat} (h : 0 < n) : (2^n)%2=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤n by omega)
  rw [Nat.add_comm, Nat.pow_succ]
  omega

theorem fivePowMod8 (n : Nat) : 5^n%8 = (if n%2=0 then 1 else 5) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    split <;> rename_i q <;> simp <;> omega

theorem fivePowOdd (n : Nat) : 5^n%2=1 := by
  have hh := fivePowMod8 n
  split at hh <;> omega

theorem odd_product {a b : Nat} (ha : a%2=1) (hb : b%2=1) : (a*b)%2=1 := by
  rw [Nat.mul_mod, ha, hb]

/-- Unique exact exponent in an expression with an odd positive cofactor. -/
theorem exact_two_exp {a b s t : Nat} (hs : s%2=1) (ht : t%2=1)
    (eq : 2^a*s=2^b*t) : a=b := by
  have aux (a b s t : Nat) (hs : s%2=1) (eq : 2^a*s=2^b*t) (le : a≤b) : a=b := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.pow_add, Nat.mul_assoc] at eq
    have es := Nat.mul_left_cancel (twoPowPos a) eq
    by_cases dz : d=0
    · omega
    · have ev := twoPowEven (show 0<d by omega)
      have zz : s%2=0 := by rw [es,Nat.mul_mod,ev]; simp
      omega
  by_cases le : a≤b
  · exact aux a b s t hs eq le
  · exact (aux b a t s ht eq.symm (by omega)).symm

/-- Elementary 2-adic valuation of 5^n-1. -/
theorem five_exact {n : Nat} (hp : 0<n) :
    ∃ k s t : Nat, s%2=1 ∧ t%2=1 ∧ n=2^k*s ∧ 5^n=1+2^(k+2)*t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n%2=0
    · let m := n/2
      have hm : 0<m := by dsimp [m]; omega
      have mlt : m<n := by dsimp [m]; omega
      obtain ⟨k,s,t,hs,ht,em,ep⟩ := ih m mlt hm
      have en : n=m+m := by dsimp [m]; omega
      refine ⟨k+1,s,t*(1+2^(k+1)*t),hs,?_,?_,?_⟩
      · apply odd_product ht
        have u := twoPowEven (n:=k+1) (by omega)
        have h : (2^(k+1)*t)%2=0 := by rw [Nat.mul_mod,u]; simp
        omega
      · rw [Nat.pow_succ,en,em]; grind
      · calc
          5^n = (1+2^(k+2)*t)*(1+2^(k+2)*t) := by rw [en,Nat.pow_add,ep]
          _ = 1+2^(k+1+2)*(t*(1+2^(k+1)*t)) := by
            rw [show k+1+2=(k+1)+1+1 by omega, show k+2=(k+1)+1 by omega]
            simp only [Nat.pow_succ]
            grind
    · have e : 5^n%8=5 := by rw [fivePowMod8, if_neg hn]
      refine ⟨0,n,5^n/4,by omega,by omega,by simp,?_⟩
      change 5^n=1+4*(5^n/4)
      omega

/-- Growth inequality needed for equal differences of two fixed prime powers. -/
theorem pos_growth (h : Nat) (hp : 0<h) :
    4*h*(2^h-1)+1 ≤ 5^h ∧ (h≥3 → 4*h*(2^h-1)+1 < 5^h) := by
  induction h with
  | zero => omega
  | succ h ih =>
    by_cases q : h≤1
    · have : h=0 ∨ h=1 := by omega
      rcases this with rfl|rfl <;> decide
    · have hb : 2≤h := by omega
      have ge := Nat.pow_le_pow_right (n:=2) (by decide : 2>0) hb
      have A : 4≤2^h := ge
      have ⟨x,ex⟩ := Nat.exists_eq_add_of_le hb
      have ⟨y,ey⟩ := Nat.exists_eq_add_of_le A
      have old := (ih (by omega)).1
      have m := Nat.mul_le_mul_right 5 old
      rw [←Nat.pow_succ] at m
      have e1 : 2^(h+1)-1=7+2*y := by rw [Nat.pow_succ,ey]; omega
      have e2 : 2^h-1=3+y := by omega
      have e3 : (4*h*(2^h-1)+1)*5 =
          4*(h+1)*(2^(h+1)-1)+1 + (32*x+12*x*y+16*y+40) := by
        rw [e1,e2,ex]
        grind
      rw [e3] at m
      omega

/-- Same-sign split equality has only the (u,v,h)=(3,0,2) solution
    under the opposite-parity constraint. -/
theorem same_sign_split {u v h : Nat} (_hu : 0<u) (hh : 0<h) (par : u%2≠v%2)
    (eq : 5^v*(5^h-1)=2^u*(2^h-1)) : u=3 ∧ v=0 ∧ h=2 := by
  obtain ⟨k,s,t,hs,ht,eh,et⟩ := five_exact hh
  have t1 : 5^h-1=2^(k+2)*t := by omega
  have t2 : (2^h-1)%2=1 := by have ee := twoPowEven hh; have pp := twoPowPos h; omega
  rw [t1, Nat.mul_left_comm] at eq
  have eu := exact_two_exp (odd_product (fivePowOdd v) ht) t2 eq
  have su : 0<s := by omega
  have U : 2^u ≤ 4*h := by
    rw [←eu,Nat.pow_add,eh]
    have hh := Nat.mul_le_mul_left (2^k) (show 1≤s by omega)
    simp only [Nat.mul_one] at hh
    have ss := Nat.mul_le_mul_right 4 hh
    change 2^k*4≤2^k*s*4 at ss
    omega
  have e2 : 0<2^h-1 := by
    have ee := Nat.pow_le_pow_right (n:=2) (by decide : 2>0) (show 1≤h by omega)
    change 2≤2^h at ee
    omega
  have e5 : 0<5^h-1 := by
    have ee := Nat.pow_le_pow_right (n:=5) (by decide : 5>0) (show 1≤h by omega)
    change 5≤5^h at ee
    omega
  have H := pos_growth h hh
  have cmp1 := Nat.mul_le_mul_right (2^h-1) U
  have lhs' : 5^v*(5^h-1)=2^u*(2^h-1) := by rw [t1,Nat.mul_left_comm]; exact eq
  have cmp : 5^v*(5^h-1) ≤ 4*h*(2^h-1) := by rw [lhs']; exact cmp1
  have vz : v=0 := by
    apply Classical.byContradiction
    intro nz
    have five : 5≤5^v := Nat.pow_le_pow_right (n:=5) (by decide : 5>0) (show 1≤v by omega)
    have G := Nat.mul_le_mul_right (5^h-1) five
    omega
  have hle : h≤2 := by
    apply Classical.byContradiction
    intro nxt
    have strict := H.2 (by omega)
    rw [vz, Nat.pow_zero, Nat.one_mul] at cmp
    omega
  have hr : h=1 ∨ h=2 := by omega
  rcases hr with rfl|rfl
  · rw [vz] at par lhs'
    change 4=2^u*(2-1) at lhs'
    have ue : 2^u=2^2 := by omega
    have uni := exact_two_exp (s:=1) (t:=1) (by decide) (by decide)
      (by simpa only [Nat.mul_one] using ue)
    omega
  · rw [vz] at lhs'
    change 24=2^u*(4-1) at lhs'
    have ue : 2^u=2^3 := by omega
    have uni := exact_two_exp (s:=1) (t:=1) (by decide) (by decide)
      (by simpa only [Nat.mul_one] using ue)
    omega

/-- Opposite-sign gap equality has only the (u,v,h)=(1,0,1) solution. -/
theorem opposite_sign_split {u v h : Nat} (_hu : 0<u) (hh : 0<h)
    (eq : 5^v*(5^h+1)=2^u*(2^h+1)) : u=1 ∧ v=0 ∧ h=1 := by
  have F := fivePowMod8 h
  have rem : (5^h+1)%4=2 := by split at F <;> omega
  have o1 : ((5^h+1)/2)%2=1 := by omega
  have eo : 5^h+1=2*((5^h+1)/2) := by omega
  have o2 : (2^h+1)%2=1 := by have h0:=twoPowEven hh; omega
  have eq' : 2^1*(5^v*((5^h+1)/2))=2^u*(2^h+1) := by
    change 2*(5^v*((5^h+1)/2))=_
    rw [←Nat.mul_left_comm,←eo,eq]
  have ue := (exact_two_exp (odd_product (fivePowOdd v) o1) o2 eq').symm
  rw [ue] at eq
  change 5^v*(5^h+1)=2*(2^h+1) at eq
  have hl : h=1 := by
    apply Classical.byContradiction
    intro he
    have h2 : 2≤h := by omega
    have t : 4≤2^h := Nat.pow_le_pow_right (n:=2) (by decide : 2>0) h2
    have p := Nat.pow_le_pow_left (show 4≤5 by decide) h
    rw [show (4:Nat)=2*2 by decide, Nat.mul_pow] at p
    have e := Nat.mul_le_mul_right (2^h) t
    have w := Nat.mul_le_mul_right (5^h+1) (show 1≤5^v by have := fivePowPos v; omega)
    simp only [Nat.one_mul] at w
    omega
  rw [hl] at eq
  change 5^v*6=6 at eq
  have vl : v=0 := by
    apply Classical.byContradiction
    intro nv
    have v5 : 5≤5^v := Nat.pow_le_pow_right (n:=5) (by decide : 5>0) (show 1≤v by omega)
    omega
  exact ⟨ue,vl,hl⟩

/-- Converse arithmetic certificates for the exact split exceptions. -/
theorem double_hits_normalized :
    5^0*(5^2-1)=2^3*(2^2-1) ∧ 5^0*(5^1+1)=2^1*(2^1+1) := by decide

theorem fivePowZmod5 {n : Nat} (h : 0<n) : 5^n%5=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤n by omega)
  rw [Nat.add_comm,Nat.pow_succ]
  omega

theorem twoPowMod5 (n : Nat) : 2^n%5 =
    (if n%4=0 then 1 else if n%4=1 then 2 else if n%4=2 then 4 else 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    have e : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
    have f : (n+1)%4=(n%4+1)%4 := by omega
    rcases e with e|e|e|e <;> simp [e,f]

theorem fourPowBound {h : Nat} (hh : 2≤h) : 4*2^h≤5^h := by
  have p : 4≤2^h := Nat.pow_le_pow_right (n:=2) (by decide : 2>0) hh
  have q := Nat.pow_le_pow_left (show 4≤5 by decide) h
  rw [show (4:Nat)=2*2 by decide,Nat.mul_pow] at q
  exact Nat.le_trans (Nat.mul_le_mul_right (2^h) p) q

/-- An aligned gap equaling a later positive split gap. -/
theorem cross_positive {u v h : Nat} (hh : 0<h)
    (eq : 2^u*5^v + 2^(u+h) = 5^(v+h)+1) : u=1 ∧ v=0 ∧ h=1 := by
  have r := fivePowMod8 (v+h)
  have rv : (5^(v+h)+1)%4=2 := by split at r <;> omega
  have rhs : 5^(v+h)+1=2^1*((5^(v+h)+1)/2) := by change _=2*_; omega
  have od : ((5^(v+h)+1)/2)%2=1 := by omega
  have lc : (5^v+2^h)%2=1 := by
    have a := fivePowOdd v; have b := twoPowEven hh; omega
  rw [Nat.pow_add, ←Nat.mul_add,rhs] at eq
  have ue := exact_two_exp lc od eq
  have eq2 : 5^v*(5^h-2)=2*(2^h)-1 := by
    rw [←rhs,ue] at eq
    change 2*(5^v+2^h)=_ at eq
    rw [Nat.pow_add 5] at eq
    have e5 : 2≤5^h := by
      have vv := Nat.pow_le_pow_right (n:=5) (by decide : 5>0) (show 1≤h by omega)
      change 5≤5^h at vv
      omega
    rw [Nat.mul_sub]
    omega
  have hl : h=1 := by
    apply Classical.byContradiction
    intro q
    have p := fourPowBound (h:=h) (by omega)
    have cmp := Nat.mul_le_mul_right (5^h-2) (show 1≤5^v by have := fivePowPos v; omega)
    rw [Nat.one_mul,eq2] at cmp
    have tp := twoPowPos h
    omega
  rw [hl] at eq2
  change 5^v*3=3 at eq2
  have vv : v=0 := by
    apply Classical.byContradiction
    intro q
    have p : 5≤5^v := Nat.pow_le_pow_right (n:=5) (by decide : 5>0) (show 1≤v by omega)
    omega
  exact ⟨ue,vv,hl⟩

theorem residue8_five {n : Nat} (r : n%8=5) :
    ((n-1)/4)%2=1 ∧ n-1=4*((n-1)/4) := by omega

/-- An aligned gap with positive 5-exponent cannot equal a later negative split gap. -/
theorem cross_negative_no {u v h : Nat} (hv : 0<v) (hh : 0<h) (par : u%2≠v%2)
    (eq : 2^u*5^v + 5^(v+h) = 2^(u+h)+1) : False := by
  have c := congrArg (·%5) eq
  have z1 := fivePowZmod5 hv
  have z2 := fivePowZmod5 (n:=v+h) (by omega)
  rw [Nat.add_mod, Nat.mul_mod, z1, Nat.mul_zero,z2,Nat.zero_add,Nat.zero_mod] at c
  have r : 2^(u+h)%5=4 := by rw [Nat.add_mod] at c; omega
  have uhe : (u+h)%2=0 := by
    rw [twoPowMod5] at r
    have e : (u+h)%4=0 ∨ (u+h)%4=1 ∨ (u+h)%4=2 ∨ (u+h)%4=3 := by omega
    rcases e with e|e|e|e
    · simp [e] at r
    · simp [e] at r
    · omega
    · simp [e] at r
  have vho : (v+h)%2=1 := by omega
  have f := fivePowMod8 (v+h)
  simp [vho] at f
  obtain ⟨odd,E⟩ := residue8_five f
  have hp : 0<2^u := twoPowPos u
  have ps : 1<5^(v+h) := by
    have ge : 5≤5^(v+h) := Nat.pow_le_pow_right (n:=5) (by decide : 5>0) (show 1≤v+h by omega)
    omega
  rw [Nat.pow_add 2] at eq
  have lev : 5^v < 2^h := by
    apply Classical.byContradiction
    intro ne
    have p := Nat.mul_le_mul_left (2^u) (show 2^h≤5^v by omega)
    omega
  have qq : 2^u*(2^h-5^v)=5^(v+h)-1 := by rw [Nat.mul_sub]; omega
  have dodd : (2^h-5^v)%2=1 := by
    have ev := twoPowEven hh; have o := fivePowOdd v; omega
  have hhE : 2^u*(2^h-5^v)=2^2*((5^(v+h)-1)/4) := qq.trans E
  have ue := exact_two_exp dodd odd hhE
  rw [ue] at qq
  change 4*(2^h-5^v)=5^(v+h)-1 at qq
  have p : 5≤5^v := Nat.pow_le_pow_right (n:=5) (by decide : 5>0) (show 1≤v by omega)
  have t := Nat.pow_le_pow_left (show 2≤5 by decide) h
  have m1 := Nat.mul_le_mul_right (5^h) p
  have m2 := Nat.mul_le_mul_left 5 t
  have m := Nat.le_trans m2 m1
  rw [←Nat.pow_add] at m
  omega

def alignedGap (u v : Nat) : Nat := 2^u*5^v-1
def splitGap (u v : Nat) : Nat := (5^v-2^u)+(2^u-5^v)

theorem zeroV (u : Nat) : alignedGap u 0=splitGap u 0 := by
  unfold alignedGap splitGap
  simp only [Nat.pow_zero,Nat.mul_one]
  have h := twoPowPos u
  omega

theorem split_gap_collision {u v h : Nat} (hu : 0<u) (hh : 0<h) (par : u%2≠v%2)
    (eq : splitGap u v = splitGap (u+h) (v+h)) :
    (u=1 ∧ v=0 ∧ h=1) ∨ (u=3 ∧ v=0 ∧ h=2) := by
  unfold splitGap at eq
  rw [Nat.pow_add 2, Nat.pow_add 5] at eq
  by_cases a : 2^u≤5^v
  · by_cases b : 2^u*2^h≤5^v*5^h
    · right; apply same_sign_split hu hh par
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one]
      omega
    · left; apply opposite_sign_split hu hh
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one]
      omega
  · by_cases b : 2^u*2^h≤5^v*5^h
    · left; apply opposite_sign_split hu hh
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one]
      omega
    · right; apply same_sign_split hu hh par
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one]
      omega

theorem later_product {u v h : Nat} (hh : 0<h) :
    2*(2^u*5^v) ≤ 2^(u+h)*5^(v+h) := by
  have p : 2≤2^h := Nat.pow_le_pow_right (n:=2) (by decide : 2>0) (show 1≤h by omega)
  have q := fivePowPos h
  have M := Nat.mul_le_mul p (show 1≤5^h by omega)
  rw [Nat.mul_one] at M
  rw [Nat.pow_add 2,Nat.pow_add 5,show (2^u * 2^h) * (5^v * 5^h)=(2^h*5^h)*(2^u*5^v) by ac_rfl]
  exact Nat.mul_le_mul_right _ M

theorem split_le_product (u v : Nat) : splitGap u v≤2^u*5^v := by
  unfold splitGap
  have a := twoPowPos u
  have b := fivePowPos v
  have x := Nat.mul_le_mul_left (2^u) (show 1≤5^v by omega)
  have y := Nat.mul_le_mul_right (5^v) (show 1≤2^u by omega)
  rw [Nat.mul_one] at x
  rw [Nat.one_mul] at y
  omega

/-- For the unbalanced normalized model, these are the only collisions
    for any positive length difference, in any combination of orientations. -/
theorem normalized_collision {u v h r : Nat} (hu : 0<u) (hh : 0<h)
    (par : u%2≠v%2)
    (a : r=alignedGap u v ∨ r=splitGap u v)
    (b : r=alignedGap (u+h) (v+h) ∨ r=splitGap (u+h) (v+h)) :
    (u=1 ∧ v=0 ∧ h=1 ∧ r=1) ∨ (u=3 ∧ v=0 ∧ h=2 ∧ r=7) := by
  have p := later_product (u:=u) (v:=v) hh
  have pp := Nat.mul_pos (twoPowPos u) (fivePowPos v)
  have later : 2^u*5^v < alignedGap (u+h) (v+h) := by
    unfold alignedGap
    have pp2 : 1<2^u*5^v := by
      have z : 2≤2^u := Nat.pow_le_pow_right (n:=2) (by decide : 2>0) (show 1≤u by omega)
      have b := Nat.mul_le_mul z (show 1≤5^v by have := fivePowPos v; omega)
      rw [Nat.mul_one] at b
      omega
    omega
  cases b with
  | inl ar =>
    have bb := split_le_product u v
    rcases a with a|a
    · unfold alignedGap at a
      omega
    · omega
  | inr sp =>
    have sf : r=splitGap u v → (u=1 ∧ v=0 ∧ h=1 ∧ r=1) ∨ (u=3 ∧ v=0 ∧ h=2 ∧ r=7) := by
      intro ff
      rcases split_gap_collision hu hh par (ff.symm.trans sp) with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl,rfl,ff⟩
      · exact Or.inr ⟨rfl,rfl,rfl,ff⟩
    cases a with
    | inr a => exact sf a
    | inl a =>
      by_cases zv : v=0
      · rw [zv,zeroV,←zv] at a
        exact sf a
      · unfold alignedGap at a
        unfold splitGap at sp
        have x := Nat.mul_pos (twoPowPos u) (fivePowPos v)
        by_cases lt : 2^(u+h)≤5^(v+h)
        · have ee : 2^u*5^v+2^(u+h)=5^(v+h)+1 := by omega
          have Z := cross_positive hh ee
          omega
        · have ee : 2^u*5^v+5^(v+h)=2^(u+h)+1 := by omega
          exact False.elim (cross_negative_no (by omega) hh par ee)

theorem balanced_no_later {v h : Nat} (hv : 0<v) (hh : 5≤h) :
    (5^v-1)/4 < splitGap (h-4) (v+h) ∧
    (5^v-1)/4 < alignedGap (h-4) (v+h) := by
  have p : 2^(h-4)≤2^h :=
    Nat.pow_le_pow_right (n:=2) (by decide : 2>0) (by omega)
  have q := Nat.pow_le_pow_left (show 2≤5 by decide) h
  have z : 2^(h-4)≤5^h := Nat.le_trans p q
  have V : 5≤5^v := Nat.pow_le_pow_right (n:=5) (by decide : 5>0) (show 1≤v by omega)
  have Z : 5≤5^h := Nat.pow_le_pow_right (n:=5) (by decide : 5>0) (show 1≤h by omega)
  have C := Nat.mul_le_mul_right (5^h) V
  rw [←Nat.pow_add] at C
  have D := Nat.mul_le_mul_left (5^v) Z
  rw [←Nat.pow_add] at D
  have E : 5^v*3 ≤ 5^(v+h)-2^(h-4) := by
    have f : 5^(v+h) = 5^v*5^h := Nat.pow_add _ _ _
    have y := Nat.mul_le_mul_right (5^h) (show 1≤5^v by omega)
    have Y := Nat.mul_le_mul_right (5^h) (show 1+3≤5^v by omega)
    have W := Nat.mul_le_mul_left (5^v) (show 4≤5^h by omega)
    rw [Nat.one_mul,←f] at y
    have xx : 5^v * 3 + 5^h ≤ 5^v*5^h := by
      have f2 := Nat.mul_le_mul_left (5^v-1) (show 4≤5^h by omega)
      rw [Nat.sub_mul,Nat.sub_mul,Nat.one_mul,Nat.one_mul] at f2
      have q1 : 5^v≤5^v*4 := by omega
      omega
    omega
  unfold splitGap alignedGap
  have ee := Nat.mul_le_mul_right (5^(v+h)) (show 1≤2^(h-4) by have := twoPowPos (h-4); omega)
  rw [Nat.one_mul] at ee
  omega

theorem tenPowMod9 (n : Nat) : 10^n%9=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem sum_diff_square {a b : Nat} (h : a≤b) :
    (a+b)^2=(b-a)^2+4*(a*b) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  grind

/-- Elementary bridge from a pair with product fixed by the repeated digits.
    The square root and the offset are both constructed without rounding. -/
theorem pair_to_square {a b d L : Nat}
    (hd : d=2 ∨ d=5 ∨ d=8) (ab : a≤b) (fac : 4*(a*b)=d*10^L) :
    let r := b-a
    let c := (r^2+d)/9
    let m := (a+b)/3
    9*c-d=r^2 ∧ (d*((10^L-1)/9)+c)=m^2 := by
  dsimp only
  have t9 := tenPowMod9 L
  have t3 : 10^L%3=1 := by omega
  have d3 : d%3=2 := by rcases hd with rfl|rfl|rfl <;> decide
  have c3 := congrArg (·%3) fac
  rw [Nat.mul_mod,Nat.mul_mod d,d3,t3] at c3
  change (1*(a*b%3))%3=2 at c3
  have ap : (a*b)%3=2 := by omega
  have ap' := Nat.mul_mod a b 3
  have s3 : (a+b)%3=0 := by
    have A : a%3=0 ∨ a%3=1 ∨ a%3=2 := by omega
    have B : b%3=0 ∨ b%3=1 ∨ b%3=2 := by omega
    rw [Nat.add_mod]
    rcases A with A|A|A <;> rcases B with B|B|B <;> simp [A,B,ap] at ap' ⊢
  have rS := sum_diff_square ab
  have Sm : a+b=3*((a+b)/3) := by omega
  have MS : (a+b)^2=9*((a+b)/3)^2 := by
    have MM := congrArg (·^2) Sm
    rw [Nat.mul_pow] at MM
    exact MM
  rw [MS,fac] at rS
  have nt : 10^L-1 = 9*((10^L-1)/9) := by omega
  have tp : 0<10^L := Nat.pow_pos (by decide)
  have split : d*10^L=9*(d*((10^L-1)/9))+d := by
    have te : 10^L=9*((10^L-1)/9)+1 := by omega
    calc
      d*10^L = d*(9*((10^L-1)/9)+1) := congrArg (d*·) te
      _ = 9*(d*((10^L-1)/9))+d := by rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_one]
  rw [split] at rS
  omega

theorem square_to_pair {m r d L : Nat}
    (hd : 0<d) (hl : 0<L) (hr : 0<r)
    (equation : (3*m)^2=r^2+d*10^L) :
    ∃ a b : Nat, 0<a ∧ a<b ∧ a+b=3*m ∧ b-a=r ∧ 4*(a*b)=d*10^L := by
  have t0 : 10^L%2=0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤L by omega)
    rw [Nat.add_comm,Nat.pow_succ]
    omega
  have modEq := congrArg (·%2) equation
  rw [Nat.add_mod,Nat.mul_mod d,t0,Nat.mul_zero,Nat.zero_mod,Nat.add_zero,
      Nat.mod_mod,Nat.pow_two (3*m),Nat.pow_two r,Nat.mul_mod,Nat.mul_mod r] at modEq
  have parity : (3*m)%2=r%2 := by
    have M : (3*m)%2=0 ∨ (3*m)%2=1 := by omega
    have R : r%2=0 ∨ r%2=1 := by omega
    rcases M with M|M <;> rcases R with R|R <;> simp [M,R] at modEq ⊢
  have lt : r<3*m := by
    apply Classical.byContradiction
    intro ne
    have p := Nat.pow_le_pow_left (show 3*m≤r by omega) 2
    have pp := Nat.mul_pos hd (Nat.pow_pos (a:=10) (by decide) (n:=L))
    omega
  let a := (3*m-r)/2
  let b := (3*m+r)/2
  have ha : 0<a := by dsimp [a]; omega
  have ltB : a<b := by dsimp [a,b]; omega
  have sum : a+b=3*m := by dsimp [a,b]; omega
  have gap : b-a=r := by dsimp [a,b]; omega
  have sf := sum_diff_square (show a≤b by omega)
  rw [sum,gap] at sf
  exact ⟨a,b,ha,ltB,sum,gap,by omega⟩

#print axioms fivePowMod8
#print axioms exact_two_exp
#print axioms five_exact
#print axioms pos_growth
#print axioms same_sign_split
#print axioms opposite_sign_split
#print axioms double_hits_normalized
#print axioms cross_positive
#print axioms cross_negative_no
#print axioms normalized_collision
#print axioms balanced_no_later
#print axioms pair_to_square
#print axioms square_to_pair
end RepdigitSquareOffset
