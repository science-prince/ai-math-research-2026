import Init
namespace CubicTripleNonroot
structure Vec where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  deriving DecidableEq

def mono : Vec := ⟨0,1,0⟩
def one : Vec := ⟨1,0,0⟩

def raw (x : Nat) (v : Vec) : Nat := v.c0+v.c1*x+v.c2*x*x
def ev (r x : Nat) (v : Vec) : Nat := raw x v % r
def reduce (r : Nat) (v : Vec) : Vec := ⟨v.c0%r,v.c1%r,v.c2%r⟩
def addRaw (u v : Vec) : Vec := ⟨u.c0+v.c0,u.c1+v.c1,u.c2+v.c2⟩
def add (r : Nat) (u v : Vec) : Vec := reduce r (addRaw u v)
def carry (u v : Vec) : Nat := u.c1*v.c2+u.c2*v.c1
def high (u v : Vec) : Nat := u.c2*v.c2
def mulRaw (t : Nat) (u v : Vec) : Vec :=
  ⟨u.c0*v.c0+t*carry u v,
   u.c0*v.c1+u.c1*v.c0+carry u v+t*high u v,
   u.c0*v.c2+u.c1*v.c1+u.c2*v.c0+high u v⟩
def mul (r t : Nat) (u v : Vec) : Vec := reduce r (mulRaw t u v)

def M (r a b : Nat) : Prop := a%r=b%r
theorem mAdd {r a b c d : Nat} (h : M r a b) (k : M r c d) :
    M r (a+c) (b+d) := by
  unfold M at *
  rw [Nat.add_mod a c r,Nat.add_mod b d r,h,k]
theorem mMul {r a b c d : Nat} (h : M r a b) (k : M r c d) :
    M r (a*c) (b*d) := by
  unfold M at *
  rw [Nat.mul_mod a c r,Nat.mul_mod b d r,h,k]
theorem lt_cancel_mod_add (a b c r : Nat) (ha : a<r) (hb : b<r)
    (h : (a+c)%r=(b+c)%r) : a=b := by
  have ht : (a+c%r)%r=(b+c%r)%r := by simpa only [Nat.add_mod_mod] using h
  have ht2 := congrArg (fun n : Nat => (n+(r-c%r))%r) ht
  have he : c%r+(r-c%r)=r := by
    have hc : c%r≤r := Nat.le_of_lt (Nat.mod_lt c (Nat.zero_lt_of_lt ha))
    omega
  simp only [Nat.mod_add_mod,Nat.add_assoc,he,Nat.add_mod_right] at ht2
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using ht2

theorem mCancel {r a b c : Nat} (hr : 0<r) (h : M r (a+c) (b+c)) : M r a b := by
  unfold M at *
  exact lt_cancel_mod_add (a%r) (b%r) c r (Nat.mod_lt _ hr) (Nat.mod_lt _ hr)
     (by simpa only [Nat.mod_add_mod] using h)

theorem ev_reduce (r x : Nat) (v : Vec) : ev r x (reduce r v)=ev r x v := by
  change M r (v.c0%r+(v.c1%r)*x+(v.c2%r)*x*x) (v.c0+v.c1*x+v.c2*x*x)
  exact mAdd (mAdd (Nat.mod_mod _ _) (mMul (Nat.mod_mod _ _) rfl))
    (mMul (mMul (Nat.mod_mod _ _) rfl) rfl)

theorem ev_mono (r x : Nat) : ev r x mono=x%r := by simp [ev,raw,mono]
theorem ev_one (r x : Nat) : ev r x one=1%r := by simp [ev,raw,one]
theorem ev_add (r x : Nat) (u v : Vec) :
    ev r x (add r u v)=(ev r x u+ev r x v)%r := by
  unfold add
  rw [ev_reduce]
  unfold ev
  rw [←Nat.add_mod]
  congr 1
  unfold raw addRaw
  grind only
theorem raw_mul_balance (t x : Nat) (u v : Vec) :
    raw x u*raw x v+(carry u v+high u v*x)*(x+t) =
    raw x (mulRaw t u v)+(carry u v+high u v*x)*(x*x*x) := by
  unfold raw mulRaw carry high
  grind only

theorem ev_mul {r t x : Nat} (hr : 0<r) (hx : M r (x*x*x) (x+t)) (u v : Vec) :
    ev r x (mul r t u v)=(ev r x u*ev r x v)%r := by
  unfold mul
  rw [ev_reduce]
  unfold ev
  rw [←Nat.mul_mod]
  change M r (raw x (mulRaw t u v)) (raw x u*raw x v)
  have E := congrArg (fun a : Nat=>a%r) (raw_mul_balance t x u v)
  have H := mAdd (r:=r) (a:=raw x (mulRaw t u v)) (b:=raw x (mulRaw t u v)) rfl
    (mMul (r:=r) (a:=carry u v+high u v*x) (b:=carry u v+high u v*x) rfl hx)
  exact (mCancel hr (E.trans H)).symm

def valueFrom (n : Nat) : List Bool → Nat
  | [] => n
  | b::bs => valueFrom (2*n+(if b then 1 else 0)) bs
def powFrom (r t : Nat) (acc : Vec) : List Bool → Vec
  | [] => acc
  | b::bs =>
    let sq := mul r t acc acc
    powFrom r t (if b then mul r t sq mono else sq) bs

theorem ev_powFrom {r t x : Nat} (hr : 0<r) (hx : M r (x*x*x) (x+t))
    (bs : List Bool) (u : Nat) (acc : Vec) (h : ev r x acc=x^u%r) :
    ev r x (powFrom r t acc bs)=x^(valueFrom u bs)%r := by
  induction bs generalizing acc u with
  | nil => exact h
  | cons b bs ih =>
    have Q : ev r x (mul r t acc acc)=x^(2*u)%r := by
      rw [ev_mul hr hx,h,←Nat.mul_mod,Nat.two_mul,Nat.pow_add]
    cases b with
    | false =>
      simpa only [powFrom,valueFrom,Bool.false_eq_true,if_false,Nat.add_zero] using
        ih (2*u) (mul r t acc acc) Q
    | true =>
      have T : ev r x (mul r t (mul r t acc acc) mono)=x^(2*u+1)%r := by
        rw [ev_mul hr hx,Q,ev_mono,←Nat.mul_mod,Nat.pow_succ]
      simpa only [powFrom,valueFrom,if_true] using
        ih (2*u+1) (mul r t (mul r t acc acc) mono) T

def check (r t : Nat) (bs : List Bool) (inverse : Vec) : Bool :=
  decide (valueFrom 0 bs = r ∧
    mul r t inverse (powFrom r t one bs) = add r one (mul r t inverse mono))

/-- Certificate vector times (X^r-X) is 1 in the cubic quotient.
    Fermat at the chosen auxiliary modulus rules out all cubic roots. -/
theorem nonroot_at_frobenius_point {r t : Nat} (hr : 1<r)
    (bs : List Bool) (inverse : Vec) (hc : check r t bs inverse=true)
    (x : Nat) (fermat : x^r%r=x%r) :
    x^3%r ≠ (x+t)%r := by
  intro hx
  have hr0 : 0<r := by omega
  have H : M r (x*x*x) (x+t) := by
    simpa only [M,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using hx
  unfold check at hc
  have ⟨B,G⟩ := of_decide_eq_true hc
  have E := congrArg (ev r x) G
  have Epow := ev_powFrom hr0 H bs 0 one (by simp only [ev_one,Nat.pow_zero])
  rw [B,fermat] at Epow
  rw [ev_mul hr0 H,Epow,ev_add,ev_one,ev_mul hr0 H,ev_mono] at E
  have K := lt_cancel_mod_add 0 1 (ev r x inverse*(x%r)) r hr0 hr
    (by simpa only [Nat.zero_add,Nat.add_mod_mod,Nat.mod_add_mod] using E)
  omega
theorem nonroot_of_check {r t : Nat} (hr : 1<r)
    (fermat : ∀ x : Nat, x^r%r=x%r) (bs : List Bool) (inverse : Vec)
    (hc : check r t bs inverse=true) (x : Nat) : x^3%r ≠ (x+t)%r :=
  nonroot_at_frobenius_point hr bs inverse hc x (fermat x)

end CubicTripleNonroot

#print axioms CubicTripleNonroot.ev_reduce
#print axioms CubicTripleNonroot.ev_add
#print axioms CubicTripleNonroot.raw_mul_balance
#print axioms CubicTripleNonroot.ev_mul
#print axioms CubicTripleNonroot.ev_powFrom
#print axioms CubicTripleNonroot.nonroot_at_frobenius_point
#print axioms CubicTripleNonroot.nonroot_of_check

namespace CubicTripleNonroot
def residue (r x : Nat) : Nat := (x^3%r+r-x%r)%r
def imageReady (r : Nat) (marks : List Nat) : Bool :=
  decide (1<r) && (List.range r).all (fun a => !(marks.contains (residue r a)))
def checkList (r : Nat) (bs : List Bool) (pack : List (Nat×Vec)) : Bool :=
  pack.all (fun entry => check r entry.1 bs entry.2)

theorem residue_restore {r : Nat} (hr : 0<r) (x : Nat) :
    (residue r x + x)%r=x^3%r := by
  unfold residue
  rw [Nat.mod_add_mod,←Nat.add_mod_mod]
  have h : x%r≤x^3%r+r := by have Z := Nat.mod_lt x hr; omega
  rw [Nat.sub_add_cancel h,Nat.add_mod_right,Nat.mod_mod]

theorem checkList_ready {r : Nat} (hr : 1<r)
    (fermat : ∀ x : Nat, x^r%r=x%r) (bs : List Bool) (pack : List (Nat×Vec))
    (ok : checkList r bs pack=true) :
    imageReady r (pack.map Prod.fst)=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hr,List.all_eq_true.mpr ?_⟩
  intro x _
  cases hx : (pack.map Prod.fst).contains (residue r x) with
  | false => rfl
  | true =>
    have H : residue r x ∈ pack.map Prod.fst := List.contains_iff_mem.mp hx
    obtain ⟨e,he,Em⟩ := List.mem_map.mp H
    have NE := nonroot_of_check hr fermat bs e.2 ((List.all_eq_true.mp ok) e he) x
    have Z := (residue_restore (show 0<r by omega) x).symm
    rw [←Em,Nat.add_comm e.1 x] at Z
    exact False.elim (NE Z)

def fermatOnResidues (r : Nat) : Bool := (List.range r).all (fun a=>a^r%r==a)

theorem fermat_expands {r : Nat} (hr : 0<r) (h : fermatOnResidues r=true)
    (x : Nat) : x^r%r=x%r := by
  rw [Nat.pow_mod]
  exact beq_iff_eq.mp ((List.all_eq_true.mp h) _ (List.mem_range.mpr (Nat.mod_lt _ hr)))

end CubicTripleNonroot
#print axioms CubicTripleNonroot.residue_restore
#print axioms CubicTripleNonroot.checkList_ready
#print axioms CubicTripleNonroot.fermat_expands

namespace CubicTripleNonroot
theorem zero_mark_rejects_every_certificate {r : Nat} (hr : 1<r)
    (bs : List Bool) (v : Vec) : check r 0 bs v=false := by
  cases C : check r 0 bs v with
  | false => rfl
  | true =>
    have N := nonroot_at_frobenius_point hr bs v C 0
      (by rw [Nat.zero_pow (by omega : 0<r)])
    exact False.elim (N (by simp))

def bits37 : List Bool := [true,false,false,true,false,true]
def certs37 : List (Nat×Vec) := [(2,⟨0,26,31⟩),(4,⟨26,16,3⟩),(11,⟨4,11,30⟩),(15,⟨31,1,17⟩),(16,⟨18,30,35⟩),(18,⟨2,28,30⟩),(19,⟨35,28,7⟩),(21,⟨19,30,2⟩),(22,⟨6,1,20⟩),(26,⟨33,11,7⟩),(33,⟨11,16,34⟩),(35,⟨0,26,6⟩)]
def bits1873 : List Bool := [true,true,true,false,true,false,true,false,false,false,true]
def certs1873 : List (Nat×Vec) := [(918,⟨1434,931,1388⟩),(1193,⟨1323,804,908⟩),(1220,⟨1330,1610,769⟩),(1495,⟨724,98,394⟩)]

#eval "TRIPLE-CHECK-37-12-MARKS"
#time theorem certifiedMarkPacket37 : checkList 37 bits37 certs37=true := by decide +kernel
#eval "TRIPLE-CHECK-1873-4-MARKS"
#time theorem certifiedMarkPacket1873 : checkList 1873 bits1873 certs1873=true := by decide +kernel
#eval "SHARED-FERMAT-TABLE-37"
#time theorem providedFermat37 : fermatOnResidues 37=true := by decide +kernel
theorem via_cert_ready37 : imageReady 37 (certs37.map Prod.fst)=true :=
  checkList_ready (by decide) (fermat_expands (by decide) providedFermat37)
    bits37 certs37 certifiedMarkPacket37
theorem via_cert_ready1873_conditional (fermat : ∀ x : Nat, x^1873%1873=x%1873) :
    imageReady 1873 (certs1873.map Prod.fst)=true :=
  checkList_ready (by decide) fermat bits1873 certs1873 certifiedMarkPacket1873
theorem reachable_zero_all_certificates (bs : List Bool) (v : Vec) : check 1873 0 bs v=false :=
  zero_mark_rejects_every_certificate (by decide) bs v
theorem bad_exponent_bits_fails_example :
    check 1873 918 [true,false] ⟨1434,931,1388⟩=false := by decide
#eval "DIRECT-SPARSE-37-12-MARKS"
#time theorem oldImageReady37_actual : imageReady 37 (certs37.map Prod.fst)=true := by decide +kernel
set_option maxRecDepth 10000 in
#eval "DIRECT-SPARSE-1873-4-MARKS"
set_option maxRecDepth 10000 in
#time theorem oldImageReady1873_actual : imageReady 1873 (certs1873.map Prod.fst)=true := by decide +kernel

#print axioms zero_mark_rejects_every_certificate
#print axioms certifiedMarkPacket37
#print axioms certifiedMarkPacket1873
#print axioms providedFermat37
#print axioms via_cert_ready37
#print axioms via_cert_ready1873_conditional
#print axioms reachable_zero_all_certificates
#print axioms bad_exponent_bits_fails_example
#print axioms oldImageReady37_actual
#print axioms oldImageReady1873_actual
end CubicTripleNonroot


namespace CubicTripleNonroot
private theorem powOne_multiple {r g n u : Nat} (hr : 1<r)
    (H : g^n%r=1) (d : n∣u) : g^u%r=1 := by
  obtain ⟨j,rfl⟩ := d
  rw [Nat.pow_mul,Nat.pow_mod (g^n),H,Nat.one_pow,Nat.mod_eq_of_lt hr]

private theorem pow_reduces {r g n u : Nat} (hr : 1<r)
    (h : g^n%r=1) : g^u%r=g^(u%n)%r := by
  calc
    g^u%r = g^(u%n+n*(u/n))%r :=
      congrArg (fun i : Nat => g^i%r) (Nat.mod_add_div u n).symm
    _ = (g^(u%n)*(g^n)^(u/n))%r := by rw [Nat.pow_add,Nat.pow_mul]
    _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (g^n),h,Nat.one_pow,
      Nat.mod_eq_of_lt hr,Nat.mul_one,Nat.mod_mod]

private theorem powOne_gcd {r g n u : Nat} (hr : 1<r)
    (hn : g^n%r=1) (hu : g^u%r=1) : g^(n.gcd u)%r=1 := by
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    by_cases z : n=0
    · subst n
      simpa only [Nat.gcd_zero_left] using hu
    · rw [Nat.gcd_rec]
      have hh : g^(u%n)%r=1 := (pow_reduces hr hn).symm.trans hu
      exact ih (u%n) (Nat.mod_lt _ (Nat.pos_of_ne_zero z)) hh hn

def coverProperDivisors (h : Nat) (cuts : List Nat) : Bool :=
  (List.range h).all (fun j =>
    if 0<j ∧ j∣h then cuts.any (fun k => decide (j∣k)) else true)

def sharedFermatReady (r gen : Nat) (cuts : List Nat) : Bool :=
  let h := r-1
  ((decide (1<r)) && (gen^h%r==1)) &&
    (coverProperDivisors h cuts &&
      cuts.all (fun u => !((gen^u%r)==1)))

private theorem noSmall_period {r g h : Nat} (cuts : List Nat) (hr : 1<r)
    (hP : g^h%r=1) (hCover : coverProperDivisors h cuts=true)
    (hCuts : cuts.all (fun u=>!((g^u%r)==1))=true)
    (n : Nat) (hn : 0<n) (hlt : n<h) : g^n%r≠1 := by
  intro hh
  let j := h.gcd n
  have j0 : 0<j := Nat.gcd_pos_of_pos_right h hn
  have jd : j∣h := Nat.gcd_dvd_left h n
  have jlt : j<h := Nat.lt_of_le_of_lt (Nat.gcd_le_right h hn) hlt
  have seen := (List.all_eq_true.mp hCover) j (List.mem_range.mpr jlt)
  simp only [if_pos (show 0<j ∧ j∣h from ⟨j0,jd⟩)] at seen
  obtain ⟨k,hk,has⟩ := List.any_eq_true.mp seen
  have J : g^j%r=1 := powOne_gcd hr hP hh
  have G := powOne_multiple hr J (of_decide_eq_true has)
  have B := (List.all_eq_true.mp hCuts) k hk
  rw [G] at B
  exact (by decide : !(1==1)=true → False) B

private theorem positive_power_residue {r g h i : Nat} (P : g^h%r=1) (hi : i≤h) :
    0<g^i%r := by
  by_cases Z : g^i%r=0
  · have E : (g^(h-i)*g^i)%r=1 := by rw [Nat.pow_sub_mul_pow _ hi,P]
    rw [Nat.mul_mod,Z,Nat.mul_zero,Nat.zero_mod] at E
    omega
  · omega

private theorem residue_strict_distinct {r g h i j : Nat}
    (P : g^h%r=1)
    (small : ∀ k : Nat, 0<k → k<h → g^k%r≠1)
    (H : i<j) (hj : j<h) : g^i%r≠g^j%r := by
  intro E
  have A : (g^(h-j)*g^j)%r=1 := by
    rw [Nat.pow_sub_mul_pow _ (Nat.le_of_lt hj),P]
  have B : (g^(h-j)*g^i)%r=1 := by
    rw [Nat.mul_mod,E,←Nat.mul_mod]
    exact A
  rw [←Nat.pow_add] at B
  exact small (h-j+i) (by omega) (by omega) B

private theorem nodup_range_map (F : Nat→Nat) (h : Nat)
    (sep : ∀ i j : Nat, i<j → j<h → F i≠F j) :
    ((List.range h).map F).Nodup := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,List.nodup_append]
    refine ⟨ih (fun i j hij hj => sep i j hij (by omega)), by simp, ?_⟩
    intro a ha b hb
    obtain ⟨i,hi,HE⟩ := List.mem_map.mp ha
    have H := List.mem_range.mp hi
    rw [←HE,List.mem_singleton.mp hb]
    exact sep i h H (by omega)

private theorem nonzero_as_power {r g a : Nat} (hr : 1<r)
    (P : g^(r-1)%r=1) (small : ∀ k : Nat, 0<k → k<r-1 → g^k%r≠1)
    (ha : 0<a) (ar : a<r) : ∃ k, k<r-1 ∧ g^k%r=a := by
  let image := (List.range (r-1)).map (fun k => g^k%r)
  let univ := (List.range (r-1)).map Nat.succ
  have ami : a ∈ univ := List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by omega⟩
  by_cases C : a∈image
  · obtain ⟨j,hj,E⟩ := List.mem_map.mp C
    exact ⟨j,List.mem_range.mp hj,E⟩
  · have nd : image.Nodup :=
      nodup_range_map (fun k => g^k%r) (r-1) (fun i j H J => residue_strict_distinct P small H J)
    have sub : image ⊆ univ.erase a := by
      intro y hy
      have ne : y≠a := fun E => C (E ▸ hy)
      apply (List.mem_erase_of_ne ne).mpr
      obtain ⟨j,hj,E⟩ := List.mem_map.mp hy
      have y0 : 0<y := E ▸ positive_power_residue P (Nat.le_of_lt (List.mem_range.mp hj))
      have yr : y<r := E ▸ Nat.mod_lt _ (by omega)
      exact List.mem_map.mpr ⟨y-1,List.mem_range.mpr (by omega),by omega⟩
    have B := List.Nodup.length_le_of_subset nd sub
    rw [List.length_erase_of_mem ami] at B
    simp only [image,univ,List.length_map,List.length_range] at B
    omega

/-- Compact shared certificate for the Frobenius fact; no stored power row,
    inverse index array, or assumption of primality is required. -/
theorem sharedFermat_of_ready {r gen : Nat} (cuts : List Nat)
    (H : sharedFermatReady r gen cuts=true) (x : Nat) : x^r%r=x%r := by
  have ⟨A,B⟩ := Bool.and_eq_true_iff.mp H
  have ⟨L,P0⟩ := Bool.and_eq_true_iff.mp A
  have ⟨CV,CT⟩ := Bool.and_eq_true_iff.mp B
  have hr : 1<r := of_decide_eq_true L
  have period : gen^(r-1)%r=1 := beq_iff_eq.mp P0
  have pr := noSmall_period cuts hr period CV CT
  let a := x%r
  have ar : a<r := Nat.mod_lt _ (by omega)
  by_cases z : a=0
  · rw [Nat.pow_mod]
    change a^r%r=a
    rw [z,Nat.zero_pow (by omega : 0<r),Nat.zero_mod]
  · obtain ⟨j,_,E⟩ := nonzero_as_power hr period pr (by omega : 0<a) ar
    have hF : a^(r-1)%r=1 := by
      rw [←E,←Nat.pow_mod,←Nat.pow_mul,Nat.mul_comm j,Nat.pow_mul,
        Nat.pow_mod (gen^(r-1)),period,Nat.one_pow,Nat.mod_eq_of_lt hr]
    have K : x^(r-1)%r=1 := (Nat.pow_mod x (r-1) r).trans hF
    have nEq : (r-1).succ=r := by omega
    calc
      x^r%r = (x^(r-1)*x)%r := by rw [←Nat.pow_succ,nEq]
      _ = x%r := by rw [Nat.mul_mod,K,Nat.one_mul,Nat.mod_mod]

#eval "ONE-SHARED-FERMAT-1873-KERNEL"
#time theorem readyFermat1873 : sharedFermatReady 1873 10 [936,624,144]=true := by decide +kernel
theorem ready1873_without_assumptions : imageReady 1873 (certs1873.map Prod.fst)=true :=
  via_cert_ready1873_conditional (sharedFermat_of_ready [936,624,144] readyFermat1873)
#eval "ONE-SHARED-FERMAT-37-KERNEL"
#time theorem readyFermat37 : sharedFermatReady 37 2 [18,12]=true := by decide +kernel
theorem ready37_also_via_group : imageReady 37 (certs37.map Prod.fst)=true :=
  checkList_ready (by decide) (sharedFermat_of_ready [18,12] readyFermat37)
    bits37 certs37 certifiedMarkPacket37
theorem proper_divisor_cut_missing_rejected : sharedFermatReady 37 2 [18]=false := by decide
theorem weak_common_period_generator_rejected : sharedFermatReady 37 1 [18,12]=false := by decide

#print axioms sharedFermat_of_ready
#print axioms readyFermat1873
#print axioms ready1873_without_assumptions
#print axioms readyFermat37
#print axioms ready37_also_via_group
#print axioms proper_divisor_cut_missing_rejected
#print axioms weak_common_period_generator_rejected
end CubicTripleNonroot


namespace CubicAllEvenQWheel
open CubicTripleNonroot
structure Flag where
  ell : Nat
  gen : Nat
  cuts : List Nat
  digits : List Bool
  wit : Vec

def ready (f : Flag) : Bool :=
  sharedFermatReady f.ell f.gen f.cuts && check f.ell 2 f.digits f.wit

def kills (f : Flag) (q : Nat) : Bool := q%f.ell==f.ell-1

theorem square_of_negOne (r q : Nat) (hr : 1<r) (h : q%r=r-1) : q^2%r=1 := by
  obtain ⟨s,H⟩ : ∃ s : Nat, r=s+2 := ⟨r-2,by omega⟩
  subst r
  rw [Nat.pow_mod,h]
  have E : (s+2-1)^2=s*(s+2)+1 := by
    rw [show s+2-1=s+1 by omega]
    grind only
  rw [E,Nat.add_mod]
  have ans : (s*(s+2))%(s+2)=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left _ _)
  rw [ans,Nat.mod_eq_of_lt hr,Nat.zero_add,Nat.mod_eq_of_lt hr]

theorem even_power_of_negOne {r q m : Nat} (hr : 1<r) (h : q%r=r-1)
    (he : m%2=0) : q^m%r=1 := by
  have H : m=2*(m/2) := by omega
  calc
    q^m%r = q^(2*(m/2))%r := congrArg (fun k : Nat=>q^k%r) H
    _ = 1 := by
      rw [Nat.pow_mul,Nat.pow_mod (q^2),square_of_negOne r q hr h,
        Nat.one_pow,Nat.mod_eq_of_lt hr]

theorem force_two_root {r p q m : Nat} (hr : 1<r) (h : q%r=r-1)
    (he : m%2=0) (H : p^3+q=q^m+p) : p^3%r=(p+2)%r := by
  have P := even_power_of_negOne hr h he
  have Hq : q%r+1=r := by omega
  calc
    p^3%r = (p^3+r)%r := (Nat.add_mod_right _ _).symm
    _ = (p^3+(q%r+1))%r := by rw [Hq]
    _ = (p^3+q+1)%r := by
      rw [show p^3+(q%r+1)=p^3+1+q%r by omega,Nat.add_mod_mod]
      congr 1
      omega
    _ = (q^m+p+1)%r := congrArg (fun z : Nat => (z+1)%r) H
    _ = (q^m%r+(p+1))%r := by rw [Nat.mod_add_mod,Nat.add_assoc]
    _ = (p+2)%r := by rw [P]; congr 1; omega

theorem every_even_phase_excluded {p q m : Nat} (f : Flag)
    (ok : ready f=true) (hit : kills f q=true) (he : m%2=0) :
    p^3+q≠q^m+p := by
  intro H
  have ⟨F,C⟩ := Bool.and_eq_true_iff.mp ok
  have B := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp F).1).1
  have R : 1<f.ell := of_decide_eq_true B
  have N := nonroot_of_check R (sharedFermat_of_ready f.cuts F) f.digits f.wit C p
  exact N (force_two_root R (beq_iff_eq.mp hit) he H)

theorem kills_self_never (f : Flag) (h : 1<f.ell) : kills f f.ell=false := by
  unfold kills
  rw [Nat.mod_self]
  have G : f.ell-1≠0 := by omega
  cases E : ((0:Nat)==f.ell-1) with
  | false => rfl
  | true => exact False.elim (G (beq_iff_eq.mp E).symm)

def excludesFactor (q r : Nat) : Bool := decide (1<r ∧ r<q ∧ q%r=0)
def wheelReject (ds : List Nat) (fs : List Flag) (q : Nat) : Bool :=
  (ds.any (excludesFactor q)) || (fs.any (fun f => kills f q))
def NoFactors (q : Nat) : Prop := ∀ a b : Nat, a*b=q → a=1∨b=1

theorem no_factor_reject {q r : Nat} (hp : NoFactors q) : excludesFactor q r=false := by
  cases H : excludesFactor q r with
  | false => rfl
  | true =>
    have ⟨H1,H2,H3⟩ := of_decide_eq_true H
    obtain ⟨d,E⟩ := Nat.dvd_of_mod_eq_zero H3
    have T := hp r d E.symm
    rcases T with A|A
    · omega
    · simp only [A,Nat.mul_one] at E
      omega

theorem wheel_keeps_solution {p q m : Nat} (ds : List Nat) (fs : List Flag)
    (ok : fs.all ready=true) (hq : NoFactors q) (he : m%2=0) (H : p^3+q=q^m+p) :
    wheelReject ds fs q=false := by
  cases R : wheelReject ds fs q with
  | false => rfl
  | true =>
    have W := Bool.or_eq_true_iff.mp R
    rcases W with A | B
    · obtain ⟨r,_,K⟩ := List.any_eq_true.mp A
      rw [no_factor_reject hq] at K
      contradiction
    · obtain ⟨f,mem,K⟩ := List.any_eq_true.mp B
      exact False.elim (every_even_phase_excluded f ((List.all_eq_true.mp ok) f mem) K he H)

end CubicAllEvenQWheel
#print axioms CubicAllEvenQWheel.square_of_negOne
#print axioms CubicAllEvenQWheel.even_power_of_negOne
#print axioms CubicAllEvenQWheel.force_two_root
#print axioms CubicAllEvenQWheel.every_even_phase_excluded
#print axioms CubicAllEvenQWheel.kills_self_never
#print axioms CubicAllEvenQWheel.no_factor_reject
#print axioms CubicAllEvenQWheel.wheel_keeps_solution

namespace CubicAllEvenQWheel
def sixFlags : List Flag := [
  ⟨5,2,[2],[true,false,true],⟨4,2,3⟩⟩,
  ⟨7,3,[3,2],[true,true,true],⟨5,4,1⟩⟩,
  ⟨17,3,[8],[true,false,false,false,true],⟨2,10,13⟩⟩,
  ⟨37,2,[18,12],[true,false,false,true,false,true],⟨0,26,31⟩⟩,
  ⟨43,3,[21,14,6],[true,false,true,false,true,true],⟨10,36,24⟩⟩,
  ⟨47,5,[23,2],[true,false,true,true,true,true],⟨33,5,35⟩⟩]
#time theorem sixFlagsReady : sixFlags.all ready=true := by decide +kernel

def wheelFactors : List Nat := [5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def qAt (J j : Nat) : Nat := 25+24*(J+j)
-- This is the untouched accepted factor-list payload for 512 ≤ j < 576.
def oldFactors64 : Array Nat := #[
  7,13,47,5,0,0,0,7,5,11,0,0,
  0,5,7,19,0,0,5,113,11,7,0,5,
  0,37,17,13,5,0,0,11,103,5,19,7,
  0,43,5,0,13,0,7,5,29,59,0,0,
  5,7,0,0,71,5,31,0,7,0,5,0,
  17,23,37,5]
def previouslyFactorKept64 : List Nat :=
  ((List.range 64).filter (fun j => !excludesFactor (qAt 512 j) (oldFactors64.getD j 0))).map (qAt 512)
def earlyRejectOnOld64 : List Nat :=
  previouslyFactorKept64.filter (fun q=>wheelReject wheelFactors sixFlags q)

#time theorem all_phase_early_count_on_old64 :
    (previouslyFactorKept64.length,earlyRejectOnOld64) =
      (22,[12409,12697,12889,13009,13033,13249,13441,13537,13633,13729]) := by decide +kernel

theorem old_one_coarse_residual_not_excluded : wheelReject wheelFactors sixFlags 12841=false := by decide
theorem no_zero_candidate_identities_removed :
    sixFlags.all (fun f=>!(kills f f.ell))=true := by decide

#print axioms sixFlagsReady
#print axioms all_phase_early_count_on_old64
#print axioms old_one_coarse_residual_not_excluded
#print axioms no_zero_candidate_identities_removed
end CubicAllEvenQWheel


namespace CubicWheelCRT
open CubicTripleNonroot

def crtChoice (m n a b inverse : Nat) : Nat :=
  a+m*((inverse*(b+n-a%n))%n)

theorem crtChoice_small_and_matches {m n a b u : Nat} (hm : 0<m) (hn : 1<n)
    (ha : a<m) (hb : b<n) (inv : (m*u)%n=1) :
    crtChoice m n a b u<m*n ∧
    crtChoice m n a b u%m=a ∧ crtChoice m n a b u%n=b := by
  let d := b+n-a%n
  let t := u*d%n
  have hn0 : 0<n := by omega
  have ht : t<n := Nat.mod_lt _ hn0
  have E : (a%n)+d=b+n := by
    have A := Nat.mod_lt a hn0
    dsimp [d]
    omega
  have mulBound := Nat.mul_le_mul_left m (show t+1≤n by omega)
  rw [Nat.mul_add,Nat.mul_one] at mulBound
  have D : M n (m*t) d := by
    unfold M t
    rw [Nat.mul_mod_mod,←Nat.mul_assoc,Nat.mul_mod,inv,Nat.one_mul,Nat.mod_mod]
  have Q : (a+m*t)%n=(a%n+d)%n :=
    mAdd ((Nat.mod_mod _ _).symm) D
  rw [E,Nat.add_mod_right,Nat.mod_eq_of_lt hb] at Q
  refine ⟨?_,?_,Q⟩
  · change a+m*t<m*n
    omega
  · change (a+m*t)%m=a
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

theorem crtChoice_iff {m n a b u : Nat} (q : Nat) (hm : 0<m) (hn : 1<n)
    (ha : a<m) (hb : b<n) (inv : (m*u)%n=1) :
    q%(m*n)=crtChoice m n a b u ↔ q%m=a ∧ q%n=b := by
  have ⟨_,R1,R2⟩ := crtChoice_small_and_matches hm hn ha hb inv
  have Hm : q%(m*n)%m=q%m := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
  have Hn : q%(m*n)%n=q%n := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
  constructor
  · intro Q
    exact ⟨Hm.symm.trans (Q ▸ R1),Hn.symm.trans (Q ▸ R2)⟩
  · rintro ⟨A,B⟩
    let x := q%(m*n)
    let v := x/m
    let t := u*(b+n-a%n)%n
    have Xsmall : x<m*n := Nat.mod_lt _ (Nat.mul_pos hm (by omega))
    have first : x%m=a := Hm.trans A
    have second : x%n=b := Hn.trans B
    have Dec : m*v+a=x := by simpa only [v,first] using Nat.div_add_mod x m
    have vsmall : v<n := by
      by_cases H : v<n
      · exact H
      · have X := Nat.mul_le_mul_left m (Nat.le_of_not_gt H)
        omega
    have tsmall : t<n := Nat.mod_lt _ (by omega)
    have N : M n (m*v+a) (m*t+a) := by
      unfold M
      rw [Dec,second,Nat.add_comm]
      exact R2.symm
    have T := mCancel (by omega : 0<n) N
    have U := mMul T (rfl : M n u u)
    have constantCancel (k : Nat) : ((m*k)*u)%n=k%n := by
      rw [show (m*k)*u=(m*u)*k by ac_rfl,Nat.mul_mod,inv,Nat.one_mul,Nat.mod_mod]
    unfold M at U
    rw [constantCancel,constantCancel,Nat.mod_eq_of_lt vsmall,Nat.mod_eq_of_lt tsmall] at U
    have VT : v=t := U
    change x=a+m*t
    rw [←VT,Nat.add_comm]
    exact Dec.symm

def below (U m a : Nat) : Nat :=
  if a<U then (U-1-a)/m+1 else 0

theorem class_index_exact (U m a j : Nat) (hm : 0<m) :
    a+m*j<U ↔ j<below U m a := by
  unfold below
  by_cases A : a<U
  · rw [if_pos A,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hm,Nat.mul_comm j]
    omega
  · rw [if_neg A]
    omega

private theorem mapped_indices_nodup (m a n : Nat) (hm : 0<m) :
    ((List.range n).map (fun v => a+m*v)).Nodup := by
  change List.Pairwise (fun (a b : Nat)=>a≠b) ((List.range n).map _)
  rw [List.pairwise_map]
  apply List.Pairwise.imp ?_ List.pairwise_lt_range
  intro v w H
  have K := Nat.mul_lt_mul_of_pos_left H hm
  omega

/-- Exact arithmetic-progression prefix count; the right-hand side computes
    without enumeration of the candidate interval. -/
theorem class_prefix_count (U m a : Nat) (hm : 0<m) (ha : a<m) :
    ((List.range U).filter (fun x=> x%m==a)).length=below U m a := by
  let selected := (List.range U).filter (fun x=> x%m==a)
  let repr := (List.range (below U m a)).map (fun v => a+m*v)
  have Nd1 : selected.Nodup := List.Nodup.sublist
    (List.filter_sublist : selected.Sublist (List.range U)) List.nodup_range
  have Nd2 : repr.Nodup := mapped_indices_nodup m a _ hm
  have A : selected ⊆ repr := by
    intro x hx
    obtain ⟨R,S⟩ := List.mem_filter.mp hx
    have F : x%m=a := beq_iff_eq.mp S
    have E : a+m*(x/m)=x := by
      rw [Nat.add_comm,←F,Nat.div_add_mod]
    apply List.mem_map.mpr
    refine ⟨x/m,List.mem_range.mpr ?_,E⟩
    apply (class_index_exact U m a (x/m) hm).mp
    rw [E]
    exact List.mem_range.mp R
  have B : repr ⊆ selected := by
    intro x hx
    obtain ⟨j,hj,Ex⟩ := List.mem_map.mp hx
    apply List.mem_filter.mpr
    rw [←Ex]
    refine ⟨List.mem_range.mpr ((class_index_exact U m a j hm).mpr (List.mem_range.mp hj)),?_⟩
    rw [beq_iff_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  have eqL := Nat.le_antisymm (Nd1.length_le_of_subset A) (Nd2.length_le_of_subset B)
  simpa only [selected,repr,List.length_map,List.length_range] using eqL

end CubicWheelCRT
#print axioms CubicWheelCRT.crtChoice_small_and_matches
#print axioms CubicWheelCRT.crtChoice_iff
#print axioms CubicWheelCRT.class_index_exact
#print axioms CubicWheelCRT.class_prefix_count

namespace CubicWheelCRT
theorem class_segment_count (L W m a : Nat) (hm : 0<m) (ha : a<m) :
    (((List.range W).map (fun j=>L+j)).filter (fun x=>x%m==a)).length =
      below (L+W) m a-below L m a := by
  have E := class_prefix_count (L+W) m a hm ha
  rw [List.range_add,List.filter_append,List.length_append,class_prefix_count L m a hm ha] at E
  omega
end CubicWheelCRT
#print axioms CubicWheelCRT.class_segment_count

namespace CubicAllEvenQWheel
/-- Odd local order cannot give a universal rejection of every old m phase:
    m=3h+1 is an admissible residue with q^m=q mod ell. -/
theorem odd_period_has_allowed_phase {r q h : Nat} (hr : 1<r)
    (odd : h%2=1) (period : q^h%r=1) :
    (h*3+1)%6=4 ∧ q^(h*3+1)%r=q%r := by
  refine ⟨by omega, ?_⟩
  rw [Nat.pow_succ,Nat.mul_mod,Nat.pow_mul,Nat.pow_mod (q^h),
    period,Nat.one_pow,Nat.mod_eq_of_lt hr,Nat.one_mul,Nat.mod_mod]
end CubicAllEvenQWheel
#print axioms CubicAllEvenQWheel.odd_period_has_allowed_phase


namespace CubicAllEvenQWheel
open CubicTripleNonroot
def subMod (r v a : Nat) : Nat := (v%r+r-a%r)%r
theorem subMod_restore {r : Nat} (hr : 0<r) (v a : Nat) :
    (subMod r v a+a)%r=v%r := by
  unfold subMod
  rw [Nat.mod_add_mod,←Nat.add_mod_mod]
  have h : a%r≤v%r+r := by have Z := Nat.mod_lt a hr; omega
  rw [Nat.sub_add_cancel h,Nat.add_mod_right,Nat.mod_mod]

theorem period_reduction_checked {r q D : Nat} (r1 : 1<r)
    (per : q^D%r=1) (m : Nat) : q^m%r=q^(m%D)%r := by
  calc
    q^m%r = q^(m%D+D*(m/D))%r :=
      congrArg (fun k : Nat=>q^k%r) (Nat.mod_add_div m D).symm
    _ = (q^(m%D)*(q^D)^(m/D))%r := by rw [Nat.pow_add,Nat.pow_mul]
    _ = _ := by rw [Nat.mul_mod,Nat.pow_mod (q^D),per,Nat.one_pow,
      Nat.mod_eq_of_lt r1,Nat.mul_one,Nat.mod_mod]

structure PhaseFlag where
  ell : Nat
  base : Nat
  phasePeriod : Nat
  gen : Nat
  cuts : List Nat
  digits : List Bool
  marks : List (Nat×Vec)

def phaseReady (f : PhaseFlag) : Bool :=
  (sharedFermatReady f.ell f.gen f.cuts && checkList f.ell f.digits f.marks) &&
  ((decide (0<f.phasePeriod ∧ 6∣f.phasePeriod) && (f.base^f.phasePeriod%f.ell==1)) &&
  (List.range f.phasePeriod).all (fun e =>
    if e%6=2∨e%6=4 then (f.marks.map Prod.fst).contains (subMod f.ell (f.base^e) f.base)
    else true))

def phaseKill (f : PhaseFlag) (q : Nat) : Bool := q%f.ell==f.base

theorem every_registered_phase_excluded (f : PhaseFlag) (p q m : Nat)
    (R : phaseReady f=true) (K : phaseKill f q=true) (hm : m%6=2∨m%6=4) :
    p^3+q≠q^m+p := by
  intro H
  have ⟨A,B⟩ := Bool.and_eq_true_iff.mp R
  have ⟨F,C⟩ := Bool.and_eq_true_iff.mp A
  have ⟨D,E⟩ := Bool.and_eq_true_iff.mp B
  have ⟨D0,per⟩ := Bool.and_eq_true_iff.mp D
  have Q : q%f.ell=f.base := beq_iff_eq.mp K
  have hd : 0<f.phasePeriod ∧ 6∣f.phasePeriod := of_decide_eq_true D0
  have r1 : 1<f.ell := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp F).1).1
  have r0 : 0<f.ell := by omega
  have alt : f.base<f.ell := Q ▸ Nat.mod_lt q r0
  let e := m%f.phasePeriod
  have e6 : e%6=m%6 := Nat.mod_mod_of_dvd m hd.2
  have eh : e%6=2∨e%6=4 := by rwa [e6]
  have mark := (List.all_eq_true.mp E) e (List.mem_range.mpr (Nat.mod_lt _ hd.1))
  simp only [if_pos eh] at mark
  have powq : q^m%f.ell=f.base^e%f.ell := by
    rw [Nat.pow_mod q m f.ell,Q]
    exact period_reduction_checked r1 (beq_iff_eq.mp per) m
  let t := subMod f.ell (f.base^e) f.base
  obtain ⟨z,hz,zt⟩ := List.mem_map.mp (List.contains_iff_mem.mp mark)
  have hzn := nonroot_of_check r1 (sharedFermat_of_ready f.cuts F) f.digits z.2
    ((List.all_eq_true.mp C) z hz) p
  have same : subMod f.ell (q^m) q = t := by
    dsimp only [t]
    unfold subMod
    rw [powq,Q,Nat.mod_eq_of_lt alt]
  have Ht : (t+q)%f.ell=q^m%f.ell := same ▸ subMod_restore r0 (q^m) q
  have HI : M f.ell (p^3+q) (q^m+p) := congrArg (fun z : Nat=>z%f.ell) H
  have HJ : M f.ell (q^m+p) ((p+t)+q) := by
    rw [show p+t+q=t+q+p by ac_rfl]
    exact mAdd Ht.symm (rfl : M f.ell p p)
  have Land := mCancel r0 (HI.trans HJ)
  apply hzn
  rw [zt]
  exact Land

def allEvenWheel (ds : List Nat) (qs : List Flag) (fs : List PhaseFlag) (q : Nat) : Bool :=
  wheelReject ds qs q || fs.any (fun f=>phaseKill f q)

theorem allEvenWheel_keeps (ds : List Nat) (qs : List Flag) (fs : List PhaseFlag)
    (q p m : Nat) (Q : qs.all ready=true) (F : fs.all phaseReady=true)
    (hp : NoFactors q) (he : m%2=0) (hm : m%6=2∨m%6=4)
    (H : p^3+q=q^m+p) : allEvenWheel ds qs fs q=false := by
  have W := wheel_keeps_solution ds qs Q hp he H
  unfold allEvenWheel
  rw [W,Bool.false_or]
  cases Z : fs.any (fun f=>phaseKill f q) with
  | false => rfl
  | true =>
    obtain ⟨f,hf,HK⟩ := List.any_eq_true.mp Z
    exact False.elim ((every_registered_phase_excluded f p q m ((List.all_eq_true.mp F) f hf) HK hm) H)

def extraThreeFlags : List PhaseFlag := [
  ⟨17,4,12,3,[8],[true,false,false,false,true],[(12,⟨10,11,10⟩),(14,⟨16,3,4⟩)]⟩,
  ⟨17,13,12,3,[8],[true,false,false,false,true],[(3,⟨1,3,13⟩),(5,⟨7,11,7⟩)]⟩,
  ⟨31,26,6,3,[15,10,6],[true,true,true,true,true],[(30,⟨9,19,5⟩),(10,⟨1,28,28⟩)]⟩]
#time theorem extraThreeReady : extraThreeFlags.all phaseReady=true := by decide +kernel
#time theorem strong_early_prunes_on_same64 :
    (previouslyFactorKept64.filter
      (allEvenWheel wheelFactors sixFlags extraThreeFlags)).length=14 ∧
    (previouslyFactorKept64.filter
      (fun q => allEvenWheel wheelFactors sixFlags extraThreeFlags q &&
          !(wheelReject wheelFactors sixFlags q)))=[12457,12601,13417,13681] := by decide +kernel
theorem exceptional_old_coarse_still_not_cut :
    allEvenWheel wheelFactors sixFlags extraThreeFlags 12841=false := by decide

#print axioms subMod_restore
#print axioms period_reduction_checked
#print axioms every_registered_phase_excluded
#print axioms allEvenWheel_keeps
#print axioms extraThreeReady
#print axioms strong_early_prunes_on_same64
#print axioms exceptional_old_coarse_still_not_cut
end CubicAllEvenQWheel

namespace CubicAllEvenQWheel
open CubicTripleNonroot
theorem cube_gap_step {p a : Nat} (ha : a<p) : a^3+p≤p^3 := by
  let b := p-1
  have E : p=b+1 := by dsimp [b]; omega
  have L : a≤b := by dsimp [b]; omega
  have P := Nat.pow_le_pow_left L 3
  have B : (b+1)^3=b^3+(b+1)+(3*b*b+2*b) := by grind only
  rw [E,B]
  omega

theorem no_multiple_three_exponent {p q m : Nat} (hq : 0<q) (qp : q<p) (H : p^3+q=q^m+p) :
    m%3≠0 := by
  intro h
  obtain ⟨k,kH⟩ := Nat.dvd_of_mod_eq_zero h
  let a := q^k
  have Q : q^m=a^3 := by
    rw [kH,Nat.mul_comm 3 k,Nat.pow_mul]
  have C : p^3+q=a^3+p := H.trans (congrArg (fun x : Nat => x+p) Q)
  by_cases G : a<p
  · have B := cube_gap_step G
    omega
  · have P := Nat.pow_le_pow_left (Nat.le_of_not_gt G) 3
    omega

theorem all_even_solutions_in_registered_phases {p q m : Nat} (hq : 0<q) (qp : q<p)
    (he : m%2=0) (H : p^3+q=q^m+p) : m%6=2∨m%6=4 := by
  have E := no_multiple_three_exponent hq qp H
  omega

theorem odd_of_noFactors_large {a : Nat} (h : 2<a) (P : NoFactors a) :
    a%2=1 := by
  by_cases E : a%2=1
  · exact E
  · have Z : a%2=0 := by omega
    obtain ⟨v,V⟩ := Nat.dvd_of_mod_eq_zero Z
    have K := P 2 v V.symm
    rcases K with K|K <;> omega

theorem odd_cube_same_mod_eight {a : Nat} (h : a%2=1) : a^3%8=a%8 := by
  have E : a%8=1∨a%8=3∨a%8=5∨a%8=7 := by omega
  rw [Nat.pow_mod a]
  rcases E with H|H|H|H <;> rw [H] <;> decide

theorem odd_square_one_mod_eight {a : Nat} (h : a%2=1) : a^2%8=1 := by
  have E : a%8=1∨a%8=3∨a%8=5∨a%8=7 := by omega
  rw [Nat.pow_mod a]
  rcases E with H|H|H|H <;> rw [H] <;> decide

theorem cube_same_mod_three (a : Nat) : a^3%3=a%3 := by
  have E : a%3=0∨a%3=1∨a%3=2 := by have A := Nat.mod_lt a (by decide : 0<3); omega
  rw [Nat.pow_mod a]
  rcases E with H|H|H <;> rw [H] <;> decide

theorem square_one_mod_three {a : Nat} (h : a%3≠0) : a^2%3=1 := by
  have E : a%3=1∨a%3=2 := by have A := Nat.mod_lt a (by decide : 0<3); omega
  rw [Nat.pow_mod a]
  rcases E with H|H <;> rw [H] <;> decide

theorem even_from_square {r q m : Nat} (hr : 1<r) (sq : q^2%r=1) (he : m%2=0) :
    q^m%r=1 := by
  have H : m=2*(m/2) := by omega
  calc
    q^m%r = q^(2*(m/2))%r := congrArg (fun k : Nat=>q^k%r) H
    _ = 1 := by rw [Nat.pow_mul,Nat.pow_mod (q^2),sq,Nat.one_pow,Nat.mod_eq_of_lt hr]

theorem cancel_cubic_residue {r p q m : Nat} (hr : 0<r)
    (C : p^3%r=p%r) (P : q^m%r=1%r) (H : p^3+q=q^m+p) : q%r=1%r := by
  apply mCancel (c:=p) hr
  have E : M r (p^3+q) (q^m+p) := congrArg (fun v : Nat => v%r) H
  rw [Nat.add_comm q p]
  exact (mAdd C.symm (rfl : M r q q)).trans (E.trans (mAdd P (rfl : M r p p)))

/-- Existing global grid, now checked with the same Nat additive equation. -/
theorem all_even_solutions_q_grid {p q m : Nat} (P : NoFactors p) (Q : NoFactors q)
    (q1 : 1<q) (qo : q%2=1) (qp : q<p) (he : m%2=0)
    (H : p^3+q=q^m+p) : ∃ j : Nat, q=25+24*j := by
  have po := odd_of_noFactors_large (by omega : 2<p) P
  have q8 : q%8=1 := cancel_cubic_residue (by decide : 0<8)
    (odd_cube_same_mod_eight po) (even_from_square (by decide) (odd_square_one_mod_eight qo) he) H
  have nz3 : q%3≠0 := by
    intro Z
    obtain ⟨b,B⟩ := Nat.dvd_of_mod_eq_zero Z
    have Z' := Q 3 b B.symm
    rcases Z' with W|W
    · omega
    · simp only [W,Nat.mul_one] at B
      rw [B] at q8
      contradiction
  have q3 : q%3=1 := cancel_cubic_residue (by decide : 0<3)
    (cube_same_mod_three p) (even_from_square (by decide) (square_one_mod_three nz3) he) H
  have q24 : q%24=1 :=
    (CubicWheelCRT.crtChoice_iff (m:=8) (n:=3) (a:=1) (b:=1) (u:=2) q
      (by decide) (by decide) (by decide) (by decide) (by decide)).mpr ⟨q8,q3⟩
  have D := Nat.mod_add_div q 24
  rw [q24] at D
  exact ⟨q/24-1,by omega⟩
end CubicAllEvenQWheel
#print axioms CubicAllEvenQWheel.cube_gap_step
#print axioms CubicAllEvenQWheel.no_multiple_three_exponent
#print axioms CubicAllEvenQWheel.all_even_solutions_in_registered_phases
#print axioms CubicAllEvenQWheel.all_even_solutions_q_grid

namespace CubicPhaseTile

def widthMask (w : Nat) : Nat := 2^w-1

def tile (ell pattern : Nat) : Nat → Nat
  | 0 => pattern &&& widthMask ell
  | k+1 =>
     let u := tile ell pattern k
     u ||| (u <<< (ell * 2^k))

theorem tile_spec (ell pattern k j : Nat) :
    (tile ell pattern k).testBit j =
      (decide (j < ell * 2^k) && pattern.testBit (j%ell)) := by
  induction k generalizing j with
  | zero =>
      by_cases hj : j<ell
      · simp [tile,widthMask,hj,Nat.mod_eq_of_lt hj]
      · simp [tile,widthMask,hj]
  | succ k ih =>
      let f := ell*2^k
      change (tile ell pattern k ||| (tile ell pattern k <<< f)).testBit j = _
      have hc : ell*2^(k+1)=f+f := by
        change ell*2^(k+1)=ell*2^k+ell*2^k
        rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih j,ih (j-f),hc]
      change ((decide (j<f) && pattern.testBit (j%ell)) ||
        (decide (f≤j) && (decide (j-f<f) && pattern.testBit ((j-f)%ell)))) =
        (decide (j<f+f) && pattern.testBit (j%ell))
      by_cases hj : j<f
      · have hf := Nat.not_le_of_lt hj
        have hs := Nat.lt_of_lt_of_le hj (Nat.le_add_right f f)
        simp [hj,hf,hs]
      · have hf := Nat.le_of_not_lt hj
        have hs := Nat.sub_lt_iff_lt_add (b:=f) (c:=f) hf
        have hr : (j-f)%ell=j%ell := by
          calc
           (j-f)%ell = ((j-f)+ell*2^k)%ell :=
             (Nat.add_mul_mod_self_left _ _ _).symm
           _ = j%ell := by
             change ((j-f)+f)%ell=j%ell
             rw [Nat.sub_add_cancel hf]
        simp [hj,hf,hs,hr]

def shifted (ell pattern k J w : Nat) : Nat :=
  ((tile ell pattern k) >>> (J%ell)) &&& widthMask w

theorem shifted_spec (ell pattern k J w j : Nat) :
    (shifted ell pattern k J w).testBit j =
      ((decide (J%ell+j<ell*2^k) && pattern.testBit ((J+j)%ell)) &&
       decide (j<w)) := by
  simp only [shifted,widthMask,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,tile_spec,Nat.mod_add_mod]

theorem grid_mod_period (A B J j ell : Nat) :
    (A+B*(J+j))%ell=(A+B*((J+j)%ell))%ell := by
  let M := (J+j)%ell
  let Q := (J+j)/ell
  have decomp : J+j=M+ell*Q := (Nat.mod_add_div (J+j) ell).symm
  calc
    _ = ((A+B*M)+ell*(B*Q))%ell := by
      rw [decomp,Nat.mul_add,←Nat.add_assoc,Nat.mul_left_comm B ell]
    _ = _ := Nat.add_mul_mod_self_left _ _ _

theorem one_factor_mask (ell r k J w j : Nat)
    (root : (25+24*r)%ell=0)
    (hit : (shifted ell (2^r) k J w).testBit j=true) :
    ell ∣ (25+24*(J+j)) := by
  rw [shifted_spec] at hit
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
  have hr : r=(J+j)%ell := by
    rw [Nat.testBit_two_pow] at h
    exact of_decide_eq_true h
  apply Nat.dvd_of_mod_eq_zero
  rw [grid_mod_period,←hr,root]

theorem shifted_first_word :
    shifted 5 5 2 3 16=0x5294 := by decide +kernel

#print axioms tile_spec
#print axioms shifted_spec
#print axioms grid_mod_period
#print axioms one_factor_mask
#print axioms shifted_first_word

end CubicPhaseTile
namespace CubicInitPhaseRows
def bitsOf (f : Nat→Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun a w=>2^(f a) ||| w) 0

theorem bits_spec (f : Nat→Nat) (xs : List Nat) (j : Nat) :
    (bitsOf f xs).testBit j=true ↔ ∃ a, a∈xs ∧ f a=j := by
  induction xs with
  | nil => simp [bitsOf]
  | cons a xs ih =>
    change ((2^(f a)) ||| bitsOf f xs).testBit j=true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_iff,ih]
    constructor
    · rintro (h|⟨b,hb,z⟩)
      · exact ⟨a,List.mem_cons_self,h⟩
      · exact ⟨b,List.mem_cons_of_mem a hb,z⟩
    · rintro ⟨b,hb,z⟩
      rcases List.mem_cons.mp hb with h|h
      · exact Or.inl (h ▸ z)
      · exact Or.inr ⟨b,h,z⟩

end CubicInitPhaseRows


namespace CubicAllPhasePackedWheel
open CubicAllEvenQWheel CubicTripleNonroot CubicPhaseTile CubicInitPhaseRows

structure Rule where
  lane : Nat
  base : Nat
  phasePeriod : Nat
  marks : List (Nat×Vec)

structure Packet where
  ell : Nat
  gen : Nat
  cuts : List Nat
  digits : List Bool
  rules : List Rule

def asFlag (g : Packet) (u : Rule) : PhaseFlag :=
  ⟨g.ell,u.base,u.phasePeriod,g.gen,g.cuts,g.digits,u.marks⟩

def phaseLocal (f : PhaseFlag) : Bool :=
  checkList f.ell f.digits f.marks &&
  ((decide (0<f.phasePeriod ∧ 6∣f.phasePeriod) && (f.base^f.phasePeriod%f.ell==1)) &&
  (List.range f.phasePeriod).all (fun e =>
    if e%6=2∨e%6=4 then (f.marks.map Prod.fst).contains (subMod f.ell (f.base^e) f.base)
    else true))

theorem phaseReady_reassociate (f : PhaseFlag) :
    phaseReady f=(sharedFermatReady f.ell f.gen f.cuts && phaseLocal f) := by
  simp only [phaseReady,phaseLocal,Bool.and_assoc]

def ruleReady (g : Packet) (u : Rule) : Bool :=
  ((decide (u.lane<g.ell)) && ((25+24*u.lane)%g.ell==u.base)) &&
    phaseLocal (asFlag g u)

def packetReady (g : Packet) : Bool :=
  sharedFermatReady g.ell g.gen g.cuts && g.rules.all (ruleReady g)

theorem individual_flag_ready (g : Packet) (u : Rule) (H : packetReady g=true)
    (h : u∈g.rules) :
    (25+24*u.lane)%g.ell=u.base ∧ phaseReady (asFlag g u)=true := by
  have ⟨G,CH⟩ := Bool.and_eq_true_iff.mp H
  have ⟨A,B⟩ := Bool.and_eq_true_iff.mp ((List.all_eq_true.mp CH) u h)
  have E := (Bool.and_eq_true_iff.mp A).2
  refine ⟨beq_iff_eq.mp E,?_⟩
  rw [phaseReady_reassociate]
  exact Bool.and_eq_true_iff.mpr ⟨G,B⟩

def packetWord (J w fuel : Nat) (g : Packet) : Nat :=
  shifted g.ell (bitsOf id (g.rules.map Rule.lane)) fuel J w

theorem packetWord_sound (g : Packet) (p m J w fuel j : Nat) (h : packetReady g=true)
    (b : (packetWord J w fuel g).testBit j=true) (hm : m%6=2∨m%6=4) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  rw [packetWord,shifted_spec] at b
  have bit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).2
  obtain ⟨v,hv,eq⟩ := (bits_spec id (g.rules.map Rule.lane) ((J+j)%g.ell)).mp bit
  obtain ⟨u,hu,eqv⟩ := List.mem_map.mp hv
  have K : u.lane=(J+j)%g.ell := eqv.trans eq
  have ⟨Q,F⟩ := individual_flag_ready g u h hu
  have QR : (25+24*(J+j))%g.ell=u.base := by
    rw [grid_mod_period 25 24 J j g.ell,←K,Q]
  exact every_registered_phase_excluded (asFlag g u) p _ m F (beq_iff_eq.mpr QR) hm

def masterWord (J w fuel : Nat) (entries : List Packet) : Nat :=
  entries.foldr (fun g acc => packetWord J w fuel g ||| acc) 0

theorem masterSound (entries : List Packet) (p m J w fuel j : Nat)
    (h : entries.all packetReady=true) (b : (masterWord J w fuel entries).testBit j=true)
    (hm : m%6=2∨m%6=4) : p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  induction entries with
  | nil => simp [masterWord] at b
  | cons e es ih =>
    change (packetReady e && es.all packetReady)=true at h
    obtain ⟨H,T⟩ := Bool.and_eq_true_iff.mp h
    change (packetWord J w fuel e ||| masterWord J w fuel es).testBit j=true at b
    rw [Nat.testBit_or] at b
    rcases Bool.or_eq_true_iff.mp b with B|B
    · exact packetWord_sound e p m J w fuel j H B hm
    · exact ih T B

def packets199 : List Packet := [
 ⟨5,2,[2],[true,false,true],[⟨1,4,6,[(2,⟨4,2,3⟩)]⟩ ]⟩,
 ⟨7,3,[3,2],[true,true,true],[⟨3,6,6,[(2,⟨5,4,1⟩)]⟩ ]⟩,
 ⟨17,3,[8],[true,false,false,false,true],[⟨14,4,12,[(12,⟨10,11,10⟩),(14,⟨16,3,4⟩)]⟩,⟨8,13,12,[(3,⟨1,3,13⟩),(5,⟨7,11,7⟩)]⟩,⟨6,16,6,[(2,⟨2,10,13⟩)]⟩ ]⟩,
 ⟨31,3,[15,10,6],[true,true,true,true,true],[⟨22,26,6,[(30,⟨9,19,5⟩),(10,⟨1,28,28⟩)]⟩ ]⟩,
 ⟨37,2,[18,12],[true,false,false,true,false,true],[⟨2,36,6,[(2,⟨0,26,31⟩)]⟩ ]⟩,
 ⟨43,3,[21,14,6],[true,false,true,false,true,true],[⟨24,42,6,[(2,⟨10,36,24⟩)]⟩ ]⟩,
 ⟨47,5,[23,2],[true,false,true,true,true,true],[⟨42,46,6,[(2,⟨33,5,35⟩)]⟩ ]⟩,
 ⟨71,7,[35,14,10],[true,false,false,false,true,true,true],[⟨64,70,6,[(2,⟨46,13,49⟩)]⟩ ]⟩,
 ⟨73,5,[36,24],[true,false,false,true,false,false,true],[⟨48,9,6,[(72,⟨46,16,38⟩),(55,⟨38,50,62⟩)]⟩,⟨26,65,6,[(72,⟨46,16,38⟩),(16,⟨63,8,48⟩)]⟩ ]⟩,
 ⟨109,6,[54,36],[true,true,false,true,true,false,true],[⟨8,108,6,[(2,⟨97,43,88⟩)]⟩ ]⟩,
 ⟨131,2,[65,26,10],[true,false,false,false,false,false,true,true],[⟨119,130,6,[(2,⟨20,29,51⟩)]⟩ ]⟩,
 ⟨137,3,[68,8],[true,false,false,false,true,false,false,true],[⟨85,10,24,[(90,⟨110,53,8⟩),(126,⟨103,104,65⟩),(128,⟨101,91,123⟩),(27,⟨82,95,24⟩)]⟩,⟨107,127,24,[(110,⟨55,95,113⟩),(9,⟨36,91,14⟩),(11,⟨34,104,72⟩),(47,⟨27,53,129⟩)]⟩ ]⟩,
 ⟨139,2,[69,46,6],[true,false,false,false,true,false,true,true],[⟨105,43,6,[(138,⟨33,121,39⟩),(53,⟨115,5,82⟩)]⟩,⟨80,138,6,[(2,⟨71,127,105⟩)]⟩ ]⟩,
 ⟨151,6,[75,50,30],[true,false,false,true,false,true,true,true],[⟨101,33,6,[(150,⟨71,138,144⟩),(85,⟨105,43,78⟩)]⟩,⟨87,150,6,[(2,⟨124,16,137⟩)]⟩ ]⟩,
 ⟨163,2,[81,54],[true,false,true,false,false,false,true,true],[⟨15,59,6,[(162,⟨10,71,30⟩),(45,⟨80,126,141⟩)]⟩ ]⟩,
 ⟨173,2,[86,4],[true,false,true,false,true,true,false,true],[⟨96,80,12,[(92,⟨24,115,51⟩),(94,⟨141,3,168⟩)]⟩,⟨147,93,12,[(79,⟨32,3,5⟩),(81,⟨149,115,122⟩)]⟩ ]⟩,
 ⟨179,2,[89,2],[true,false,true,true,false,false,true,true],[⟨163,178,6,[(2,⟨2,136,13⟩)]⟩ ]⟩,
 ⟨181,2,[90,60,36],[true,false,true,true,false,true,false,true],[⟨45,19,12,[(161,⟨127,65,160⟩),(163,⟨44,55,113⟩)]⟩,⟨149,162,12,[(18,⟨137,55,68⟩),(20,⟨54,65,21⟩)]⟩ ]⟩,
 ⟨193,5,[96,64],[true,true,false,false,false,false,false,true],[⟨99,85,6,[(192,⟨3,126,40⟩),(23,⟨179,192,14⟩)]⟩ ]⟩,
 ⟨197,2,[98,28],[true,true,false,false,false,true,false,true],[⟨81,196,6,[(2,⟨86,108,139⟩)]⟩ ]⟩
]
#time theorem certifiedPackets199 : packets199.all packetReady=true := by decide +kernel
theorem exact_flag_count : packets199.length=20 ∧
    (packets199.flatMap Packet.rules).length=28 := by decide

theorem mask199_excludes_original_even_solution (p q m J w fuel j : Nat)
    (qq : q=25+24*(J+j)) (hq : 0<q) (qp : q<p)
    (he : m%2=0) (b : (masterWord J w fuel packets199).testBit j=true) :
    p^3+q≠q^m+p := by
  intro E
  have M := all_even_solutions_in_registered_phases hq qp he E
  exact masterSound packets199 p m J w fuel j certifiedPackets199 b M (qq ▸ E)

#time theorem exact_word_0_128 : masterWord 0 128 6 packets199=0xe6bade296af7168f2b3967d087e3cd4e := by decide +kernel
#time theorem exact_word_256_256 : masterWord 256 256 6 packets199=0x8d3b2cfe9b8f254d56b2c6ed6aeebcb4f159ebd6947b9e735585a79c4f70ece1 := by decide +kernel
#time theorem exact_word_512_64 : masterWord 512 64 6 packets199=0x8ecaf7e473a95755 := by decide +kernel
#time theorem old64_kept_primes_exactly_six_after_global :
    ((List.range 64).filter (fun j => !excludesFactor (qAt 512 j) (oldFactors64.getD j 0) &&
      !(masterWord 512 64 6 packets199).testBit j)).length=6 := by decide +kernel

#print axioms phaseReady_reassociate
#print axioms individual_flag_ready
#print axioms packetWord_sound
#print axioms masterSound
#print axioms certifiedPackets199
#print axioms exact_flag_count
#print axioms mask199_excludes_original_even_solution
#print axioms exact_word_0_128
#print axioms exact_word_256_256
#print axioms exact_word_512_64
#print axioms old64_kept_primes_exactly_six_after_global
end CubicAllPhasePackedWheel


namespace CubicJointPhaseWheel
open CubicAllEvenQWheel CubicPhaseTile CubicInitPhaseRows
def phases : List Nat := (List.range 120).filter (fun e=>decide (e%6=2∨e%6=4))
def phaseWord : Nat := bitsOf id phases

theorem both_even_phase_mem {m : Nat} (hm : m%6=2∨m%6=4) : m%120∈phases := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  change decide ((m%120)%6=2∨(m%120)%6=4)=true
  rw [Nat.mod_mod_of_dvd _ (by decide : 6∣120)]
  exact decide_eq_true hm

def reachable (r a e : Nat) : Bool :=
  (List.range r).any (fun x => decide ((x^3+a)%r=(a^e%r+x)%r))

def localWord (r D a : Nat) : Nat :=
  if (0<D ∧ 120∣D) ∧ a^D%r=1 then
    bitsOf id (phases.filter (fun e =>
      (List.range (D/120)).any (fun k=>reachable r a (e+120*k))))
  else phaseWord

theorem localWord_keeps {r D p q m : Nat} (hr : 1<r) (hm : m%6=2∨m%6=4)
    (H : p^3+q=q^m+p) : (localWord r D (q%r)).testBit (m%120)=true := by
  let e := m%120
  let fine := m%D
  have M : e∈phases := both_even_phase_mem hm
  unfold localWord
  by_cases C : (0<D ∧ 120∣D) ∧ (q%r)^D%r=1
  · rw [if_pos C]
    apply (bits_spec id _ e).mpr
    refine ⟨e,List.mem_filter.mpr ⟨M,?_⟩,rfl⟩
    have fine_mod : fine%120=e := Nat.mod_mod_of_dvd m C.1.2
    have fine_lt : fine<D := Nat.mod_lt m C.1.1
    have div0 : D%120=0 := Nat.mod_eq_zero_of_dvd C.1.2
    have D_e : 120*(D/120)=D := by
      have S := Nat.mod_add_div D 120
      rw [div0,Nat.zero_add] at S
      exact S
    have k_lt : fine/120 < D/120 := by omega
    have fineE : e+120*(fine/120)=fine := by
      have F := Nat.mod_add_div fine 120
      rwa [fine_mod] at F
    apply List.any_eq_true.mpr
    refine ⟨fine/120,List.mem_range.mpr k_lt,?_⟩
    rw [fineE]
    unfold reachable
    apply List.any_eq_true.mpr
    refine ⟨p%r,List.mem_range.mpr (Nat.mod_lt p (by omega)),?_⟩
    apply decide_eq_true
    have pwr : q^m%r=(q%r)^fine%r := by
      rw [Nat.pow_mod q m r]
      exact period_reduction_checked hr C.2 m
    rw [←pwr]
    calc
      ((p%r)^3+q%r)%r = (p^3+q)%r := by
        rw [Nat.add_mod_mod,←Nat.mod_add_mod ((p%r)^3) r q,←Nat.pow_mod p 3 r,Nat.mod_add_mod]
      _ = (q^m+p)%r := congrArg (fun v : Nat => v%r) H
      _ = (q^m%r+p%r)%r := Nat.add_mod _ _ _
  · rw [if_neg C]
    exact (bits_spec id _ e).mpr ⟨e,M,rfl⟩

structure TruthTable where
  ell : Nat
  phasePeriod : Nat
  words : Array Nat

def makeTable (r D : Nat) : Array Nat :=
  ((List.range r).map (fun a=>localWord r D a)).toArray
def tableReady (t : TruthTable) : Bool :=
  decide (1<t.ell ∧ t.words=makeTable t.ell t.phasePeriod)
def readTable (t : TruthTable) (q : Nat) : Nat :=
  (t.words[q%t.ell]?).getD phaseWord

theorem readTable_exact (t : TruthTable) (q : Nat) (H : tableReady t=true) :
    readTable t q=localWord t.ell t.phasePeriod (q%t.ell) := by
  obtain ⟨r1,E⟩ := of_decide_eq_true H
  unfold readTable
  rw [E,makeTable,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range (Nat.mod_lt _ (by omega : 0<t.ell))]
  rfl

def joint (ts : List TruthTable) (q : Nat) : Nat :=
  ts.foldr (fun t w => readTable t q &&& w) phaseWord

theorem joint_good_bit (ts : List TruthTable) (p q m : Nat)
    (ok : ts.all tableReady=true) (hm : m%6=2∨m%6=4) (H : p^3+q=q^m+p) :
    (joint ts q).testBit (m%120)=true := by
  induction ts with
  | nil =>
    exact (bits_spec id _ (m%120)).mpr ⟨m%120,both_even_phase_mem hm,rfl⟩
  | cons u us ih =>
    change (tableReady u && us.all tableReady)=true at ok
    obtain ⟨A,B⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨r1,_⟩ := of_decide_eq_true A
    change (readTable u q &&& joint us q).testBit (m%120)=true
    rw [Nat.testBit_and,readTable_exact u q A]
    exact Bool.and_eq_true_iff.mpr ⟨localWord_keeps r1 hm H,ih B⟩

theorem joint_periodic (ts : List TruthTable) (M q q' : Nat)
    (H : ∀ t∈ts, t.ell ∣ M) (E : q%M=q'%M) : joint ts q=joint ts q' := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have Dr : t.ell∣M := H t (by simp)
    have Rem : q%t.ell=q'%t.ell := by
       rw [←Nat.mod_mod_of_dvd q Dr,←Nat.mod_mod_of_dvd q' Dr,E]
    have J := ih (fun u hu => H u (List.mem_cons_of_mem _ hu))
    change readTable t q &&& joint ts q=readTable t q' &&& joint ts q'
    rw [J,readTable,readTable,Rem]

structure JoinPacket where
  modulus : Nat
  tables : List TruthTable
  killed : List Nat  -- grid lane indices at zero origin, modulo modulus

def packetReady (P : JoinPacket) : Bool :=
  (P.tables.all (fun t => decide (t.ell∣P.modulus))) &&
  (P.killed.all (fun j=>decide (j<P.modulus) && (joint P.tables (25+24*j)==0)))

def transfer (P : JoinPacket) (J w fuel : Nat) : Nat :=
  shifted P.modulus (bitsOf id P.killed) fuel J w

theorem joint_transfer_sound (P : JoinPacket) (p m J w fuel j : Nat)
    (tables : P.tables.all tableReady=true) (ok : packetReady P=true)
    (B : (transfer P J w fuel).testBit j=true) (hm : m%6=2∨m%6=4) :
    p^3+(25+24*(J+j))≠(25+24*(J+j))^m+p := by
  intro H
  have G := joint_good_bit P.tables p (25+24*(J+j)) m tables hm H
  obtain ⟨PD,PP⟩ := Bool.and_eq_true_iff.mp ok
  rw [transfer,shifted_spec] at B
  have bit := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp B).1).2
  obtain ⟨v,hv,EV⟩ := (bits_spec id P.killed ((J+j)%P.modulus)).mp bit
  have E := grid_mod_period 25 24 J j P.modulus
  rw [←EV] at E
  have EQ := joint_periodic P.tables P.modulus _ _
    (fun t h=>of_decide_eq_true ((List.all_eq_true.mp PD) t h)) E
  have Z := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp PP) v hv)).2
  rw [EQ,Z] at G
  contradiction

def t5 : TruthTable := ⟨5,120,#[0x514514514514514514514514514514,0x514514514514514514514514514514,0x110110110110110110110110110110,0x404404404404404404404404404404,0x0]⟩
#time theorem t5Ready : tableReady t5=true := by decide +kernel

def t7 : TruthTable := ⟨7,120,#[0x514514514514514514514514514514,0x514514514514514514514514514514,0x410410410410410410410410410410,0x514514514514514514514514514514,0x410410410410410410410410410410,0x514514514514514514514514514514,0x0]⟩
#time theorem t7Ready : tableReady t7=true := by decide +kernel

def t13 : TruthTable := ⟨13,120,#[0x514514514514514514514514514514,0x514514514514514514514514514514,0x504504504504504504504504504504,0x514514514514514514514514514514,0x410410410410410410410410410410,0x404404404404404404404404404404,0x510510510510510510510510510510,0x414414414414414414414414414414,0x110110110110110110110110110110,0x514514514514514514514514514514,0x410410410410410410410410410410,0x114114114114114114114114114114,0x514514514514514514514514514514]⟩
#time theorem t13Ready : tableReady t13=true := by decide +kernel

def t37 : TruthTable := ⟨37,360,#[0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x400400400400400400400400400400,0x514514514514514514514514514514,0x410410410410410410410410410410,0x104104104104104104104104104104,0x514514514514514514514514514514,0x514514514514514514514514514514,0x504504504504504504504504504504,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x504504504504504504504504504504,0x114114114114114114114114114114,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x114114114114114114114114114114,0x514514514514514514514514514514,0x514514514514514514514514514514,0x410410410410410410410410410410,0x514514514514514514514514514514,0x514514514514514514514514514514,0x10010010010010010010010010010,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x514514514514514514514514514514,0x0]⟩
#time theorem t37Ready : tableReady t37=true := by decide +kernel

def pairPacket : JoinPacket := ⟨65,[t5,t13],[2,23]⟩
#time theorem pairPacketReady : packetReady pairPacket=true := by decide +kernel

def triplePacket : JoinPacket := ⟨2405,[t5,t13,t37],[7,23,67,88,118,132,142,153,157,179,183,197,202,218,243,262,283,303,327,342,348,368,392,413,457,478,488,512,522,543,587,608,652,673,697,717,738,782,803,847,858,868,872,882,912,933,969,977,993,998,1002,1028,1042,1043,1057,1063,1067,1082,1107,1128,1172,1187,1188,1193,1213,1237,1252,1258,1302,1323,1353,1367,1413,1432,1437,1453,1474,1478,1497,1518,1538,1562,1583,1598,1622,1627,1632,1648,1692,1713,1757,1783,1797,1807,1822,1834,1843,1887,1908,1927,1952,1968,1973,1992,2019,2038,2082,2103,2147,2153,2163,2168,2212,2233,2264,2277,2298,2323,2338,2342,2362,2363]⟩
#time theorem triplePacketReady : packetReady triplePacket=true := by decide +kernel

def quadPacket : JoinPacket := ⟨16835,[t5,t7,t13,t37],[7,18,23,67,77,88,118,132,137,142,153,179,202,243,303,327,342,343,348,354,368,392,413,457,462,473,478,488,522,543,553,564,587,592,608,613,658,697,782,798,803,847,858,868,872,882,912,917,928,933,977,993,998,1028,1042,1043,1047,1057,1063,1082,1187,1188,1213,1237,1252,1253,1258,1302,1323,1353,1367,1372,1383,1413,1432,1437,1453,1474,1497,1502,1518,1538,1598,1622,1649,1663,1692,1708,1713,1757,1768,1783,1797,1822,1827,1834,1838,1843,1848,1887,1908,1927,1952,1953,1957,1973,1992,2093,2147,2153,2163,2167,2168,2212,2233,2277,2282,2293,2298,2323,2338,2342,2352,2363,2377,2412,2428,2482,2547,2562,2588,2602,2618,2623,2648,2667,2688,2708,2732,2737,2748,2753,2797,2818,2862,2867,2883,2893,2917,2958,3057,3063,3078,3122,3129,3143,3187,3192,3203,3208,3248,3252,3273,3287,3317,3322,3338,3374,3388,3407,3448,3462,3472,3512,3528,3533,3577,3593,3598,3618,3642,3647,3658,3663,3707,3728,3758,3772,3777,3842,3857,3883,3943,3962,3967,3983,3988,4003,4027,4032,4037,4053,4097,4102,4113,4118,4162,4188,4202,4212,4227,4232,4239,4248,4253,4284,4332,4358,4373,4424,4438,4443,4487,4498,4508,4552,4557,4568,4573,4617,4638,4669,4682,4683,4687,4703,4743,4757,4767,4877,4893,4898,4928,4942,4963,4967,4989,4993,5007,5012,5023,5028,5053,5072,5093,5137,5142,5152,5158,5178,5257,5298,5322,5332,5348,5353,5397,5418,5462,5467,5483,5507,5527,5534,5548,5579,5592,5597,5613,5653,5668,5682,5719,5733,5779,5787,5793,5803,5808,5812,5838,5852,5873,5877,5892,5917,5933,5938,5978,5982,5997,5998,6003,6047,6052,6062,6068,6223,6237,6242,6258,6262,6263,6284,6288,6307,6328,6348,6367,6372,6377,6388,6393,6432,6437,6442,6447,6458,6502,6507,6523,6552,6593,6607,6617,6689,6697,6713,6718,6762,6778,6783,6802,6829,6832,6843,6848,6892,6913,6957,6962,6963,6978,7014,7028,7074,7088,7133,7152,7168,7172,7173,7222,7238,7282,7287,7298,7303,7329,7333,7347,7357,7368,7394,7398,7412,7417,7433,7518,7532,7557,7583,7607,7623,7628,7662,7672,7693,7727,7737,7742,7753,7758,7802,7823,7847,7867,7872,7888,7912,7984,8062,8073,8078,8083,8087,8097,8124,8127,8138,8148,8192,8197,8208,8213,8217,8243,8257,8258,8272,8278,8297,8309,8322,8323,8343,8383,8402,8428,8467,8517,8533,8538,8568,8582,8624,8628,8642,8647,8652,8663,8668,8689,8693,8712,8733,8777,8782,8798,8813,8827,8847,8852,8957,8972,8988,9022,9037,9049,9058,9102,9107,9118,9123,9142,9167,9183,9188,9207,9237,9253,9368,9378,9419,9427,9433,9443,9448,9492,9513,9538,9553,9557,9562,9573,9578,9604,9618,9627,9643,9687,9692,9708,9723,9734,9762,9777,9799,9863,9882,9903,9923,9937,9947,9968,9988,10012,10017,10028,10033,10077,10098,10108,10122,10142,10147,10163,10252,10317,10332,10337,10353,10358,10402,10423,10437,10467,10472,10478,10483,10488,10492,10502,10532,10553,10589,10597,10602,10618,10654,10663,10677,10687,10702,10714,10728,10792,10807,10808,10813,10833,10857,10878,10899,10922,10927,10938,10943,10973,10987,11018,11029,11052,11057,11073,11094,11158,11218,11232,11242,11247,11263,11268,11312,11333,11377,11382,11393,11403,11417,11442,11454,11463,11507,11512,11528,11547,11612,11627,11639,11702,11718,11723,11767,11773,11783,11788,11832,11837,11848,11853,11884,11897,11918,11949,11958,11962,11967,11982,11983,12009,12023,12032,12128,12143,12157,12173,12178,12182,12194,12208,12222,12227,12243,12268,12287,12292,12308,12313,12352,12367,12373,12417,12422,12438,12453,12513,12527,12537,12612,12628,12633,12677,12698,12712,12737,12742,12758,12763,12807,12828,12842,12872,12877,12893,12907,12922,12994,13018,13027,13053,13059,13067,13068,13082,13083,13088,13092,13132,13153,13197,13202,13213,13218,13262,13277,13283,13304,13327,13332,13348,13423,13438,13489,13503,13522,13538,13543,13563,13587,13608,13647,13652,13657,13668,13673,13699,13717,13738,13748,13782,13787,13808,13822,13832,13859,13977,13993,13998,14032,14044,14063,14107,14112,14123,14128,14172,14188,14193,14217,14237,14242,14258,14289,14322,14348,14354,14363,14387,14448,14453,14497,14518,14548,14562,14567,14572,14578,14583,14587,14599,14609,14613,14627,14632,14648,14692,14697,14713,14718,14733,14772,14784,14798,14858,14887,14903,14908,14942,14952,14973,14994,15017,15022,15033,15038,15043,15082,15103,15117,15127,15147,15168,15288,15302,15327,15342,15358,15363,15399,15407,15423,15428,15432,15458,15472,15477,15488,15493,15497,15512,15537,15558,15602,15607,15617,15623,15643,15682,15783,15797,15813,15843,15862,15867,15883,15894,15904,15908,15927,15932,15943,15948,15992,16013,16028,16057,16062,16078,16079,16093,16104,16153,16198,16237,16252,16268,16273,16317,16338,16357,16382,16387,16398,16403,16422,16449,16468,16512,16517,16533,16583,16597,16622,16694,16707,16723,16727,16728,16753,16772,16792,16793,16807]⟩
#time theorem quadPacketReady : packetReady quadPacket=true := by decide +kernel

theorem pair_tables_ready : pairPacket.tables.all tableReady=true := by
  change (tableReady t5 && (tableReady t13 && true))=true
  rw [t5Ready,t13Ready]
  rfl
theorem triple_tables_ready : triplePacket.tables.all tableReady=true := by
  change (tableReady t5 && (tableReady t13 && (tableReady t37 && true)))=true
  rw [t5Ready,t13Ready,t37Ready]
  rfl
theorem quad_tables_ready : quadPacket.tables.all tableReady=true := by
  change (tableReady t5 && (tableReady t7 && (tableReady t13 && (tableReady t37 && true))))=true
  rw [t5Ready,t7Ready,t13Ready,t37Ready]
  rfl

theorem pair_fixed_classes : pairPacket.killed=[2,48] := by decide
theorem pair_packet_direct (p m j :Nat) (h : j%65∈pairPacket.killed)
    (hm : m%6=2∨m%6=4) : p^3+(25+24*j)≠(25+24*j)^m+p := by
  intro E
  have hq := joint_good_bit pairPacket.tables p (25+24*j) m pair_tables_ready hm E
  have H := (Bool.and_eq_true_iff.mp pairPacketReady).2
  have S := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ((List.all_eq_true.mp H) (j%65) h)).2
  have K := joint_periodic pairPacket.tables 65 (25+24*j) (25+24*(j%65)) (by
    intro t ht
    simp only [pairPacket,List.mem_cons,List.mem_singleton] at ht
    rcases ht with rfl|rfl <;> decide) (by
      simpa only [Nat.zero_add] using grid_mod_period 25 24 0 j 65)
  rw [K,S] at hq
  contradiction

#print axioms localWord_keeps
#print axioms readTable_exact
#print axioms joint_good_bit
#print axioms joint_periodic
#print axioms joint_transfer_sound
#print axioms t5Ready
#print axioms t7Ready
#print axioms t13Ready
#print axioms t37Ready
#print axioms pairPacketReady
#print axioms triplePacketReady
#print axioms quadPacketReady
#print axioms pair_tables_ready
#print axioms triple_tables_ready
#print axioms quad_tables_ready
#print axioms pair_fixed_classes
#print axioms pair_packet_direct
end CubicJointPhaseWheel
