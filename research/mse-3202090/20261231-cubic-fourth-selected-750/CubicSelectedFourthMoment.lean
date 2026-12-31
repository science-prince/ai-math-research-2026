import Init
set_option maxHeartbeats 400000
namespace CubicMoment675Recurrence

def progressSq : Nat→Int→Int
  | 0,_ => 0
  | n+1,a => a*a+progressSq n (a+2)

theorem progress_sq_eq_range (n : Nat) (a : Int) :
    progressSq n a=((List.range n).map (fun j:Nat =>
      (a+2*(j:Int))*(a+2*(j:Int)))).sum := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a*a+progressSq n (a+2)=_
    rw [ih,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    have t (j : Nat) : a+2*((j.succ:Nat):Int)=(a+2)+2*(j:Int) := by
      rw [Int.natCast_succ]
      grind only
    simp only [Function.comp_def,t,Int.natCast_zero,Int.mul_zero,Int.add_zero]

theorem progress_sq_closed (n : Nat) (a : Int) :
    3*progressSq n a =
      3*(n:Int)*a*a+6*a*(n:Int)*((n:Int)-1)+2*(n:Int)*((n:Int)-1)*(2*(n:Int)-1) := by
  induction n generalizing a with
  | zero => simp [progressSq]
  | succ n ih =>
      calc
        _ = 3*a*a+3*progressSq n (a+2) := by rw [progressSq]; grind only
        _ = _ := by rw [ih,Int.natCast_succ]; grind only

def center (n i : Nat) : Int := 2*(i:Int)+1-(n:Int)

theorem translated_centered_squares (n : Nat) (A : Int) :
    3*((List.range n).map (fun i=>(A+center n i)*(A+center n i))).sum =
      (n:Int)*(3*A*A+(n:Int)*(n:Int)-1) := by
  have h (i : Nat) : A+center n i=(A+1-(n:Int))+2*(i:Int) := by
    unfold center
    grind only
  simp only [h,←progress_sq_eq_range,progress_sq_closed]
  grind only

#print axioms progress_sq_eq_range
#print axioms progress_sq_closed
#print axioms translated_centered_squares
end CubicMoment675Recurrence

namespace CubicFourthMoment
open CubicMoment675Recurrence

def fourth (a : Int) : Int := a*a*a*a
def quadratic (n : Nat) : Int := (n:Int)*(n:Int)-1
def quartic (n : Nat) : Int := quadratic n*(3*(n:Int)*(n:Int)-7)

def fourthRec : Nat→Int→Int→Int
  | 0, _, _ => 0
  | n+1, A, B => fourth (A-B*(n:Int))+fourthRec n (A+B) B

theorem fourth_rec_eq_range (n : Nat) (A B : Int) :
    fourthRec n A B=((List.range n).map (fun i=>fourth (A+B*center n i))).sum := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    have first : A+B*center (n+1) 0=A-B*(n:Int) := by
      simp only [center,Int.natCast_succ,Int.natCast_zero] <;> grind only
    have tail (i : Nat) : A+B*center (n+1) i.succ=(A+B)+B*center n i := by
      simp only [center,Int.natCast_succ] <;> grind only
    change fourth (A-B*(n:Int))+fourthRec n (A+B) B=_
    rw [ih,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
    simp only [first,tail,Function.comp_def]

set_option maxHeartbeats 1200000 in
theorem fourth_rec_closed (n : Nat) (A B : Int) :
    15*fourthRec n A B=
      (n:Int)*(15*fourth A+30*A*A*B*B*quadratic n+fourth B*quartic n) := by
  induction n generalizing A with
  | zero => simp [fourthRec]
  | succ n ih =>
    calc
      _ = 15*fourth (A-B*(n:Int))+15*fourthRec n (A+B) B := by
        rw [fourthRec]
        grind only
      _ = _ := by
        rw [ih,Int.natCast_succ]
        unfold fourth quartic quadratic
        grind only

theorem scaled_centered_fourth (n : Nat) (A B : Int) :
    15*((List.range n).map (fun i=>fourth (A+B*center n i))).sum=
      (n:Int)*(15*fourth A+30*A*A*B*B*quadratic n+fourth B*quartic n) := by
  rw [←fourth_rec_eq_range,fourth_rec_closed]

private theorem scale_sum {I : Type} (xs : List I) (f : I→Int) (k : Int) :
    k*(xs.map f).sum=(xs.map (fun i=>k*f i)).sum := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,Int.mul_add,ih]

private theorem sum_affine_two {I : Type} (xs : List I) (f g : I→Int) (A B C : Int) :
    (xs.map (fun i=>A*f i+B*g i+C)).sum=
      A*(xs.map f).sum+B*(xs.map g).sum+(xs.length:Int)*C := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,ih]
    grind only

def rectFourth (R S m : Nat) : Int :=
  ((List.range R).map (fun r=>((List.range S).map
    (fun w=>fourth ((m:Int)*center R r+1*center S w))).sum)).sum

set_option maxHeartbeats 1200000 in
theorem exact_rect_fourth (R S m : Nat) :
    15*rectFourth R S m =
      (R:Int)*(S:Int)*(fourth (m:Int)*quartic R+
        10*(m:Int)*(m:Int)*quadratic R*quadratic S+quartic S) := by
  unfold rectFourth
  rw [scale_sum]
  simp only [scaled_centered_fourth]
  have point (i : Nat) :
      (S:Int)*(15*fourth ((m:Int)*center R i)+
         30*((m:Int)*center R i)*((m:Int)*center R i)*1*1*quadratic S+fourth 1*quartic S)
        = ((S:Int)*fourth (m:Int))*(15*fourth (center R i))+
          ((S:Int)*10*(m:Int)*(m:Int)*quadratic S)*(3*(center R i*center R i))+
          (S:Int)*quartic S := by
    unfold fourth
    grind only
  simp only [point,sum_affine_two,List.length_range]
  rw [←scale_sum (List.range R) (fun i=>fourth (center R i)) 15]
  rw [←scale_sum (List.range R) (fun i=>center R i*center R i) 3]
  have h4 := scaled_centered_fourth R 0 1
  simp only [show fourth 0=0 by decide,show fourth 1=1 by decide,
    Int.one_mul,Int.zero_mul,Int.mul_zero,Int.zero_add] at h4
  have h2 := translated_centered_squares R 0
  simp only [Int.zero_mul,Int.mul_zero,Int.zero_add] at h2
  rw [h4,h2]
  unfold quadratic
  grind only

theorem translated_numeric_check :
    15*fourthRec 5 (-3) 2=266235 := by decide +kernel

theorem rectangle_numeric_check : rectFourth 5 4 7=5460596 := by decide +kernel

#print axioms fourth_rec_eq_range
#print axioms fourth_rec_closed
#print axioms scaled_centered_fourth
#print axioms exact_rect_fourth
#print axioms translated_numeric_check
#print axioms rectangle_numeric_check

end CubicFourthMoment

namespace CubicFourthMomentBound
open CubicMoment675Recurrence CubicFourthMoment

def cube (a : Int) : Int := a*a*a
def cap (n : Int) : Int := (n+2)*(3*n*n+6*n-4)
def form (n s m : Int) : Int :=
  fourth m*(n*cap n)+10*m*m*(n*(n+2))*(s*(s+2))+s*cap s

theorem fourth_nonneg (x : Int) : 0≤fourth x := by
  have eq : fourth x=(x*x)*(x*x) := by unfold fourth; grind only
  rw [eq]
  have h : 0≤x*x := by
    by_cases hx : 0≤x
    · exact Int.mul_nonneg hx hx
    · have h' : x≤0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos h' h'
  exact Int.mul_nonneg h h

private theorem cap_coeff (n : Int) (hn : 3≤n) :
    30*n*(n+2)+15≤4*cap n := by
  let u := n-3
  have hu : 0≤u := by dsimp only [u]; omega
  have h2 := Int.mul_nonneg hu hu
  have h3 := Int.mul_nonneg h2 hu
  have id : 4*cap n-(30*n*(n+2)+15)=12*(u*u*u)+126*(u*u)+404*u+355 := by
    unfold cap u
    grind only
  omega

private theorem cap_small (s : Int) (hs : 0≤s) : s*cap s≤15*fourth s := by
  by_cases z : s=0
  · subst s
    decide
  · let u := s-1
    have hu : 0≤u := by dsimp only [u]; omega
    have h2 := Int.mul_nonneg hu hu
    have h3 := Int.mul_nonneg h2 hu
    have id : 15*cube s-cap s=12*(u*u*u)+24*(u*u)+4*u := by
      unfold cube cap u
      grind only
    have h : cap s≤15*cube s := by omega
    have e := Int.mul_le_mul_of_nonneg_left h hs
    have f : s*(15*cube s)=15*fourth s := by unfold cube fourth; grind only
    rw [f] at e
    exact e

private theorem cube_mono (s m : Int) (hs : 0≤s) (h : s≤m) : cube s≤cube m := by
  have m0 : 0≤m := by omega
  unfold cube
  calc
    _ ≤ s*s*m := Int.mul_le_mul_of_nonneg_left h (Int.mul_nonneg hs hs)
    _ ≤ s*m*m := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_left h hs) m0
    _ ≤ m*m*m := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right h m0) m0

private theorem fourth_expanded_lower (x y : Int) (hx : 0≤x) (hy : 0≤y) :
    fourth x+4*cube x*y≤fourth (x+y) := by
  have h2 := Int.mul_nonneg (Int.mul_nonneg hx hx) (Int.mul_nonneg hy hy)
  have h3 := Int.mul_nonneg hx (Int.mul_nonneg (Int.mul_nonneg hy hy) hy)
  have h4 := fourth_nonneg y
  have id : fourth (x+y)=fourth x+4*cube x*y+6*(x*x*(y*y))+4*(x*(y*y*y))+fourth y := by
    unfold cube fourth
    grind only
  rw [id]
  omega

set_option maxHeartbeats 2000000 in
theorem width_comparison (n s m : Int) (hn : 3≤n) (hs : 0≤s) (hm : 1≤m) (hsm : s≤m) :
    cube n*form n s m≤cap n*fourth (n*m+s) := by
  have n0 : 0≤n := by omega
  have m0 : 0≤m := by omega
  have n2 : 0≤n+2 := by omega
  have n3 : 0≤cube n := Int.mul_nonneg (Int.mul_nonneg n0 n0) n0
  have cap0 : 0≤cap n := by
    have h := cap_coeff n hn
    have a := Int.mul_nonneg (by decide : (0:Int)≤30) (Int.mul_nonneg n0 n2)
    have eq : 30*(n*(n+2))=30*n*(n+2) := by grind only
    rw [eq] at a
    omega
  let X := cube m*s
  have X0 : 0≤X := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg m0 m0) m0) hs
  let H := 10*m*m*n*(n+2)*s
  have H0 : 0≤H :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (by decide : (0:Int)≤10) m0) m0) n0) n2) hs
  have cross : 10*m*m*(n*(n+2))*(s*(s+2))≤(30*n*(n+2))*X := calc
    _ = H*(s+2) := by unfold H; grind only
    _ ≤ H*(3*m) := Int.mul_le_mul_of_nonneg_left (by omega) H0
    _ = _ := by unfold H X cube; grind only
  have tail : s*cap s≤15*X := calc
    _ ≤ 15*fourth s := cap_small s hs
    _ ≤ 15*(s*cube m) := by
      apply Int.mul_le_mul_of_nonneg_left _ (by decide)
      have e : fourth s=s*cube s := by unfold fourth cube; grind only
      rw [e]
      exact Int.mul_le_mul_of_nonneg_left (cube_mono s m hs hsm) hs
    _ = _ := by unfold X; grind only
  have hTail : 10*m*m*(n*(n+2))*(s*(s+2))+s*cap s≤(4*cap n)*X := calc
    _ ≤ (30*n*(n+2))*X+15*X := Int.add_le_add cross tail
    _ = (30*n*(n+2)+15)*X := by grind only
    _ ≤ _ := Int.mul_le_mul_of_nonneg_right (cap_coeff n hn) X0
  have hComb := Int.add_le_add_left hTail (fourth m*(n*cap n))
  have hl := Int.mul_le_mul_of_nonneg_left hComb n3
  calc
    _ ≤ cube n*(fourth m*(n*cap n)+(4*cap n)*X) := by
      unfold form
      have e : fourth m*(n*cap n)+10*m*m*(n*(n+2))*(s*(s+2))+s*cap s =
          fourth m*(n*cap n)+(10*m*m*(n*(n+2))*(s*(s+2))+s*cap s) := by grind only
      rw [e]
      exact hl
    _ = cap n*(fourth (n*m)+4*cube (n*m)*s) := by
      unfold X cube fourth
      grind only
    _ ≤ _ := Int.mul_le_mul_of_nonneg_left (fourth_expanded_lower (n*m) s (Int.mul_nonneg n0 m0) hs) cap0

private theorem cap_large (n : Int) (hn : 43≤n) : 250*cap n≤821*cube n := by
  let u := n-43
  have hu : 0≤u := by dsimp only [u]; omega
  have h2 := Int.mul_nonneg hu hu
  have h3 := Int.mul_nonneg h2 hu
  have id : 821*cube n-250*cap n=71*(u*u*u)+6159*(u*u)+133837*u+13997 := by
    unfold cap cube u
    grind only
  omega

def width (R S m : Nat) : Int := ((R:Int)-1)*(m:Int)+((S:Int)-1)

set_option maxHeartbeats 2000000 in
theorem rectangular_width_bound (R S m : Nat)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m) :
    3750*rectFourth R S m≤821*(R:Int)*(S:Int)*fourth (width R S m) := by
  let n : Int := (R:Int)-1
  let s : Int := (S:Int)-1
  have n43 : 43≤n := by dsimp only [n]; omega
  have s0 : 0≤s := by dsimp only [s]; omega
  have m1 : (1:Int)≤m := by omega
  have sm : s≤(m:Int) := by dsimp only [s]; omega
  have mC := width_comparison n s (m:Int) (by omega) s0 m1 sm
  have F : 15*rectFourth R S m=(R:Int)*(S:Int)*form n s (m:Int) := by
    rw [exact_rect_fourth]
    unfold form n s cap quartic quadratic
    grind only
  have r0 : (0:Int)≤R := by omega
  have s0' : (0:Int)≤S := by omega
  have RS0 : 0≤(R:Int)*(S:Int) := Int.mul_nonneg r0 s0'
  have n3 : 0<cube n := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  have w : n*(m:Int)+s=width R S m := rfl
  rw [w] at mC
  refine Int.le_of_mul_le_mul_left ?_ n3
  calc
    _ = (250*((R:Int)*(S:Int)))*(cube n*form n s (m:Int)) := by
       have h : cube n*(3750*rectFourth R S m)=(250*cube n)*(15*rectFourth R S m) := by grind only
       rw [h,F]
       grind only
    _ ≤ (250*((R:Int)*(S:Int)))*(cap n*fourth (width R S m)) :=
      Int.mul_le_mul_of_nonneg_left mC (Int.mul_nonneg (by decide) RS0)
    _ = (250*cap n)*((R:Int)*(S:Int)*fourth (width R S m)) := by grind only
    _ ≤ _ := by
      have e := Int.mul_le_mul_of_nonneg_right (cap_large n n43)
        (Int.mul_nonneg RS0 (fourth_nonneg (width R S m)))
      have swap : (821*cube n)*((R:Int)*(S:Int)*fourth (width R S m)) =
        cube n*(821*(R:Int)*(S:Int)*fourth (width R S m)) := by grind only
      rwa [swap] at e

theorem normalized_rect_example : 3750*rectFourth 44 8 11≤
    821*(44:Int)*8*fourth (width 44 8 11) := by decide +kernel

#print axioms cap_coeff
#print axioms cap_small
#print axioms width_comparison
#print axioms cap_large
#print axioms rectangular_width_bound
#print axioms normalized_rect_example
end CubicFourthMomentBound

namespace CubicMoment675ActualColumns
open CubicMoment675Recurrence (center)

def gridPairs (rs ws : List Nat) : List (Nat×Nat) :=
    rs.flatMap (fun r=>ws.map (fun w=>(r,w)))

def valCol {N R S : Nat} (cols : Fin N→Fin R×Fin S) (j : Fin N) : Nat×Nat :=
  ((cols j).1.val,(cols j).2.val)

private theorem map_nodup_of_inj {A B : Type} (f : A→B) (inj : Function.Injective f)
    (xs : List A) (nd : xs.Nodup) : (xs.map f).Nodup := by
  unfold List.Nodup at nd ⊢
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ nd
  intro a b heq e
  exact heq (inj e)

theorem grid_nodup (rs ws : List Nat) (hr : rs.Nodup) (hw : ws.Nodup) :
    (gridPairs rs ws).Nodup := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
      obtain ⟨hnr,hrr⟩ := List.nodup_cons.mp hr
      change ((ws.map (fun w=>(r,w))) ++ gridPairs rs ws).Nodup
      refine List.nodup_append.mpr ⟨map_nodup_of_inj (fun w=>(r,w))
        (fun _ _ h=>congrArg Prod.snd h) ws hw,ih hrr,?_⟩
      intro x hx y hy e
      subst y
      obtain ⟨w,_,E⟩ := List.mem_map.mp hx
      obtain ⟨r',hr',he⟩ := List.mem_flatMap.mp hy
      obtain ⟨w',_,E'⟩ := List.mem_map.mp he
      have q : r'=r := (congrArg Prod.fst E').trans (congrArg Prod.fst E).symm
      exact hnr (q ▸ hr')

theorem valCol_inj {N R S : Nat} (cols : Fin N→Fin R×Fin S)
    (inj : Function.Injective cols) : Function.Injective (valCol cols) := by
  intro a b e
  apply inj
  apply Prod.ext
  · exact Fin.ext (congrArg Prod.fst e)
  · exact Fin.ext (congrArg Prod.snd e)

def actualCols {N R S : Nat} (cols : Fin N→Fin R×Fin S) : List (Nat×Nat) :=
  (List.finRange N).map (valCol cols)

theorem actual_cols_perm_filter {N R S : Nat} (cols : Fin N→Fin R×Fin S)
    (inj : Function.Injective cols) :
    (actualCols cols).Perm ((gridPairs (List.range R) (List.range S)).filter
      (fun p=>(actualCols cols).contains p)) := by
  have hnd : (actualCols cols).Nodup :=
    map_nodup_of_inj (valCol cols) (valCol_inj cols inj) _ (List.nodup_finRange N)
  have gnd : (gridPairs (List.range R) (List.range S)).Nodup :=
    grid_nodup (List.range R) (List.range S) List.nodup_range List.nodup_range
  have fnd := (List.filter_sublist (p:=fun p=>(actualCols cols).contains p)).nodup gnd
  apply (List.perm_ext_iff_of_nodup hnd fnd).mpr
  intro p
  rw [List.mem_filter,List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨j,_,jp⟩ := List.mem_map.mp h
    have vp : valCol cols j∈gridPairs (List.range R) (List.range S) :=
      List.mem_flatMap.mpr ⟨(cols j).1.val,List.mem_range.mpr (cols j).1.isLt,
        List.mem_map.mpr ⟨(cols j).2.val,List.mem_range.mpr (cols j).2.isLt,rfl⟩⟩
    exact ⟨jp ▸ vp,h⟩
  · exact fun h=>h.2

private theorem int_sum_of_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.sum_cons,ih]
  | swap a b xs => simp only [List.sum_cons]; omega
  | trans p q ihp ihq => exact ihp.trans ihq

theorem sum_perm_for_moments {xs ys : List Int} (h : xs.Perm ys) : xs.sum=ys.sum := int_sum_of_perm h
end CubicMoment675ActualColumns

namespace CubicSelectedFourthMoment
open CubicMoment675Recurrence CubicMoment675ActualColumns CubicFourthMoment CubicFourthMomentBound

private theorem sum_grid (rs ws : List Nat) (f : Nat×Nat→Int) :
    ((gridPairs rs ws).map f).sum=(rs.map (fun r=>(ws.map (fun w=>f (r,w))).sum)).sum := by
  induction rs with
  | nil => simp [gridPairs]
  | cons r rs ih =>
    change ((ws.map (fun w=>(r,w))++gridPairs rs ws).map f).sum=_
    simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
      List.map_cons,List.sum_cons,ih]

private theorem sum_filter_nonneg {I : Type} (xs : List I) (q : I→Bool) (f : I→Int)
    (nonneg : ∀ i,0≤f i) : ((xs.filter q).map f).sum≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have n := nonneg a
    cases h : q a <;> simp [List.filter_cons,h] <;> omega

def zInt (R S m : Nat) (p : Nat×Nat) : Int :=
  (m:Int)*center R p.1+1*center S p.2

def selectedFourth {N R S : Nat} (m : Nat) (cols : Fin N→Fin R×Fin S) : Int :=
  ((List.finRange N).map (fun i=>fourth (zInt R S m (valCol cols i)))).sum

theorem selected_le_rectangle {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols) :
    selectedFourth m cols≤rectFourth R S m := by
  let f := fun ij => fourth (zInt R S m ij)
  let g := gridPairs (List.range R) (List.range S)
  let q := fun ij => (actualCols cols).contains ij
  have e : selectedFourth m cols=((actualCols cols).map f).sum := by
    simp only [selectedFourth,actualCols,List.map_map,Function.comp_def,f]
  have p := actual_cols_perm_filter cols inj
  have hs : ((actualCols cols).map f).sum=((g.filter q).map f).sum :=
    sum_perm_for_moments (p.map f)
  have h := sum_filter_nonneg g q f (fun i=>fourth_nonneg (zInt R S m i))
  have eq : (g.map f).sum=rectFourth R S m := by
    simpa only [g,f,zInt,rectFourth] using sum_grid (List.range R) (List.range S) f
  rw [e,hs,←eq]
  exact h

set_option maxHeartbeats 2000000 in
theorem actual_cols_normalized_fourth {N R S : Nat} (m : Nat)
    (cols : Fin N→Fin R×Fin S) (inj : Function.Injective cols)
    (hR : 44≤R) (hS : 1≤S) (hSm : S≤m)
    (density : 100*(R:Int)*(S:Int)≤103*(N:Int)) :
    500*selectedFourth m cols≤113*(N:Int)*fourth (width R S m) := by
  let W4 := fourth (width R S m)
  have W4non : 0≤W4 := fourth_nonneg _
  have N0 : (0:Int)≤N := by omega
  have mom : 3750*selectedFourth m cols≤821*(R:Int)*(S:Int)*W4 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left
      (selected_le_rectangle m cols inj) (by decide)) (rectangular_width_bound R S m hR hS hSm)
  refine Int.le_of_mul_le_mul_left ?_ (show (0:Int)<750 by decide)
  calc
    _ = 100*(3750*selectedFourth m cols) := by grind only
    _ ≤ 100*(821*(R:Int)*(S:Int)*W4) :=
      Int.mul_le_mul_of_nonneg_left mom (by decide)
    _ = 821*((100*(R:Int)*(S:Int))*W4) := by grind only
    _ ≤ 821*((103*(N:Int))*W4) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_right density W4non) (by decide)
    _ = 84563*((N:Int)*W4) := by grind only
    _ ≤ 84750*((N:Int)*W4) :=
      Int.mul_le_mul_of_nonneg_right (show (84563:Int)≤84750 by decide) (Int.mul_nonneg N0 W4non)
    _ = 750*(113*(N:Int)*fourth (width R S m)) := by dsimp only [W4]; grind only

#print axioms selected_le_rectangle
#print axioms actual_cols_normalized_fourth

end CubicSelectedFourthMoment
