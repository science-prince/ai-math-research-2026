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
