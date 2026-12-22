import Lean

namespace DeBruijnOptima

def capSum (xs : List (Nat × Nat)) : Nat := (xs.map Prod.fst).sum
def selSum (xs : List (Nat × Nat)) : Nat := (xs.map Prod.snd).sum
def bounded (xs : List (Nat × Nat)) : Prop := ∀ x ∈ xs, x.2 ≤ x.1
def saturated (xs : List (Nat × Nat)) : Prop := ∀ x ∈ xs, x.2 = x.1

inductive OneDown : List (Nat × Nat) → Prop
  | here {a b : Nat} {ys : List (Nat × Nat)} :
      a = b + 1 → saturated ys → OneDown ((a,b) :: ys)
  | later {a b : Nat} {ys : List (Nat × Nat)} :
      a = b → OneDown ys → OneDown ((a,b) :: ys)

theorem sumsBound (xs : List (Nat × Nat)) (h : bounded xs) :
    selSum xs ≤ capSum xs := by
  induction xs with
  | nil => decide
  | cons p ps ih =>
      have h1 : p.2 ≤ p.1 := h p (by simp)
      have h2 : bounded ps := fun x hx => h x (by simp [hx])
      have h3 := ih h2
      simp [selSum, capSum] at *
      omega

theorem satOfEqual (xs : List (Nat × Nat)) (h : bounded xs)
    (he : selSum xs = capSum xs) : saturated xs := by
  induction xs with
  | nil => simp [saturated]
  | cons p ps ih =>
      have h1 : p.2 ≤ p.1 := h p (by simp)
      have h2 : bounded ps := fun x hx => h x (by simp [hx])
      have h3 := sumsBound ps h2
      simp [selSum,capSum] at *
      have hp : p.2 = p.1 := by omega
      have hs := ih h2 (by omega)
      intro y hy
      simp at hy
      rcases hy with rfl | hy
      · exact hp
      · exact hs y hy

theorem oneDefect (xs : List (Nat × Nat)) (h : bounded xs)
    (he : selSum xs + 1 = capSum xs) : OneDown xs := by
  induction xs with
  | nil => simp [selSum,capSum] at he
  | cons p ps ih =>
      rcases p with ⟨a,b⟩
      have h1 : b ≤ a := h (a,b) (by simp)
      have h2 : bounded ps := fun x hx => h x (by simp [hx])
      have h3 := sumsBound ps h2
      change b + selSum ps + 1 = a + capSum ps at he
      by_cases e : a=b
      · exact OneDown.later e (ih h2 (by omega))
      · exact OneDown.here (by omega) (satOfEqual ps h2 (by omega))

theorem satSumEqual (xs : List (Nat × Nat)) (h : saturated xs) :
    selSum xs = capSum xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
      have hp := h p (by simp)
      have ht := ih (fun a ha => h a (by simp [ha]))
      simpa [selSum,capSum,hp] using congrArg (p.1 + ·) ht

theorem OneDown.sums {xs : List (Nat × Nat)} (h : OneDown xs) :
    selSum xs + 1 = capSum xs := by
  induction h with
  | here hab hy =>
      have e := satSumEqual _ hy
      simp [selSum,capSum,hab] at *
      omega
  | later hab _ ih =>
      simp [selSum,capSum,hab] at *
      omega

def flipWord : List Bool → List Bool := List.map not

def derive : List Bool → List Bool
  | [] => []
  | [_] => []
  | a::b::xs => (a ^^ b) :: derive (b::xs)

def lift (a : Bool) : List Bool → List Bool
  | [] => [a]
  | b::bs => a :: lift (a ^^ b) bs

theorem xorInvol (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

theorem xorSwap (a b : Bool) : (a ^^ (a ^^ b)) = ((a ^^ b) ^^ a) := by
  cases a <;> cases b <;> rfl

theorem xorFlipBoth (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem xorMoveNot (a b : Bool) : ((!a) ^^ b) = !(a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem deriveLift (a : Bool) (ds : List Bool) : derive (lift a ds) = ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons b bs ih =>
      cases bs with
      | nil =>
          change [a ^^ (a ^^ b)] = [b]
          rw [xorInvol]
      | cons c cs =>
          change (a ^^ (a ^^ b)) :: derive (lift (a ^^ b) (c::cs)) = b::c::cs
          rw [xorInvol,ih]

theorem liftDerive (a : Bool) (xs : List Bool) : lift a (derive (a::xs)) = a::xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
      change a :: lift (a ^^ (a ^^ b)) (derive (b::bs)) = a::b::bs
      rw [xorInvol, ih]

theorem liftFlip (a : Bool) (ds : List Bool) :
    lift (!a) ds = flipWord (lift a ds) := by
  induction ds generalizing a with
  | nil => rfl
  | cons b bs ih =>
      simp only [lift, flipWord, List.map_cons, xorMoveNot, List.cons.injEq, true_and]
      exact ih (a^^b)

theorem deriveFlip (xs : List Bool) : derive (flipWord xs) = derive xs := by
  induction xs with
  | nil => rfl
  | cons a ys ih =>
      cases ys with
      | nil => rfl
      | cons b bs =>
          change ((!a) ^^ (!b)) :: derive (flipWord (b::bs)) = (a^^b) :: derive (b::bs)
          rw [xorFlipBoth, ih]

theorem fiberTwo (a b : Bool) (xs ys : List Bool)
    (h : derive (a::xs) = derive (b::ys)) :
    (a::xs) = (b::ys) ∨ flipWord (a::xs) = (b::ys) := by
  by_cases e : a=b
  · left
    rw [← liftDerive a xs, ← liftDerive b ys,h,e]
  · right
    have ne : (!a) = b := by cases a <;> cases b <;> simp_all
    rw [← liftDerive a xs, ← liftFlip, h,ne,liftDerive]

theorem liftHead (a : Bool) (d : List Bool) : (lift a d).head? = some a := by
  cases d <;> rfl

theorem fiberDistinct (d : List Bool) : lift false d ≠ lift true d := by
  intro e
  have h := congrArg List.head? e
  rw [liftHead,liftHead] at h
  contradiction

theorem deriveAppendOne (xs : List Bool) (a b : Bool) :
    derive (xs ++ [a,b]) = derive (xs ++ [a]) ++ [a^^b] := by
  induction xs with
  | nil => rfl
  | cons x ys ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          change (x^^y) :: derive ((y::ys)++[a,b]) =
            (x^^y) :: (derive ((y::ys)++[a]) ++ [a^^b])
          rw [ih]

theorem deriveShift (mid : List Bool) (a b c : Bool) :
    derive (a::mid++[b]) = (a ^^ (mid++[b]).headD false) :: derive (mid++[b]) ∧
    derive (mid++[b,c]) = derive (mid++[b]) ++ [b^^c] := by
  constructor
  · cases mid <;> rfl
  · exact deriveAppendOne mid b c

def zipXor : List Bool → List Bool → List Bool
  | a::xs, b::ys => (a^^b)::zipXor xs ys
  | _,_ => []

theorem deriveZip (a : Bool) (xs : List Bool) :
    derive (a::xs) = zipXor (a::xs) xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [derive,zipXor,ih]

theorem zipFlip (xs : List Bool) : zipXor xs (flipWord xs) = List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      change (a ^^ !a) :: zipXor xs (flipWord xs) = true :: List.replicate xs.length true
      cases a <;> simp [ih]

theorem zipFlipPrefix (xs : List Bool) (a : Bool) :
    zipXor (xs ++ [a]) (flipWord xs) = List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change (x ^^ !x) :: zipXor (xs++[a]) (flipWord xs) = true :: List.replicate xs.length true
      cases x <;> simp [ih]

theorem alternatingNec (a b : Bool) (xs : List Bool) (h : xs ++ [b] = flipWord (a::xs)) :
    derive (a::xs) = List.replicate xs.length true := by
  have ht : xs = (flipWord (a::xs)).take xs.length := by
    rw [← h]
    simp
  rw [deriveZip]
  have e : zipXor (a::xs) (xs ++ [b]) = zipXor (a::xs) (flipWord (a::xs)) :=
    congrArg (zipXor (a::xs)) h
  rw [zipFlip] at e
  have refineZip (p q : List Bool) (z : Bool) (hh : p.length = q.length + 1) :
      zipXor p (q++[z]) = zipXor p q ++ [p.getLastD false ^^ z] := by
    induction q generalizing p with
    | nil =>
        cases p with
        | nil => simp at hh
        | cons u us =>
            have e : us=[] := by simpa using hh
            subst us
            rfl
    | cons u us ih =>
        cases p with
        | nil => simp at hh
        | cons v vs =>
            cases vs with
            | nil => simp at hh
            | cons w ws =>
                have hlen : (w::ws).length = us.length + 1 := by simp at hh ⊢; omega
                change (v^^u) :: zipXor (w::ws) (us++[z]) =
                  (v^^u)::(zipXor (w::ws) us ++ [List.getLastD (w::ws) false ^^ z])
                rw [ih _ hlen]
  rw [refineZip (a::xs) xs b (by simp)] at e
  have ee := congrArg (fun ys : List Bool => ys.take xs.length) e
  have lenzip (p q : List Bool) (h : q.length ≤ p.length) : (zipXor p q).length = q.length := by
    induction q generalizing p with
    | nil => cases p <;> rfl
    | cons x xs ih =>
        cases p with
        | nil => simp at h
        | cons y ys =>
            have hy : xs.length ≤ ys.length := by simp at h; omega
            simp [zipXor,ih _ hy]
  have hh := lenzip (a::xs) xs (by simp)
  simpa [hh] using ee


def walkOK (a : Bool) : List Bool → Prop
  | [] => True
  | b::bs => (a && b) = false ∧ walkOK b bs

def srcCount (a : Bool) : List Bool → Nat
  | [] => 0
  | b::bs => a.toNat + srcCount b bs

def tieCount (a : Bool) : List Bool → Nat
  | [] => 0
  | b::bs => (if a=b then 1 else 0) + tieCount b bs

def endpoint (a : Bool) : List Bool → Bool
  | [] => a
  | b::bs => endpoint b bs

theorem validEdgeCount (a b : Bool) (h : (a && b) = false) :
    2 * a.toNat + (if a=b then 1 else 0) + b.toNat = 1 + a.toNat := by
  cases a <;> cases b <;> simp_all [Bool.toNat]

theorem walkCount (a : Bool) (walk : List Bool) (h : walkOK a walk) :
    2 * srcCount a walk + tieCount a walk + (endpoint a walk).toNat =
      walk.length + a.toNat := by
  induction walk generalizing a with
  | nil => simp [srcCount,tieCount,endpoint]
  | cons b bs ih =>
      have v := validEdgeCount a b h.1
      have r := ih b h.2
      simp only [srcCount,tieCount,endpoint,List.length_cons]
      omega

theorem closedCount (a : Bool) (walk : List Bool) (h : walkOK a walk)
    (e : endpoint a walk = a) : 2 * srcCount a walk + tieCount a walk = walk.length := by
  have r := walkCount a walk h
  rw [e] at r
  omega

theorem saturatedOneTie (a : Bool) (walk : List Bool) (h : walkOK a walk)
    (e : endpoint a walk = a) (hs : 2 * srcCount a walk + 1 = walk.length) :
    tieCount a walk = 1 := by
  have := closedCount a walk h e
  omega

theorem defectThreeTies (a : Bool) (walk : List Bool) (h : walkOK a walk)
    (e : endpoint a walk = a) (hs : 2 * srcCount a walk + 3 = walk.length) :
    tieCount a walk = 3 := by
  have := closedCount a walk h e
  omega

theorem bothCandidateCaps (cap ar br : Nat)
    (h : ar + 1 = cap) (h2 : ar+1 = br) :
    br = cap := by omega

theorem fixedSheetSize (base u v : Nat)
    (hc : u = base) (hv : v = base - 1) (hb : base > 0) :
    u + v + 1 = 2 * base := by omega


/- Independent direct tiny checks, not the large-order counting engine. -/
def edge (n u v : Nat) : Bool :=
  decide (u ≠ v) && (decide (u % (2^(n-1)) = v / 2) || decide (v % (2^(n-1)) = u / 2))

def chosen (n mask : Nat) : List Nat :=
  (List.range (2^n)).filter (fun u => mask.testBit u)

def independent (n : Nat) (s : List Nat) : Bool :=
  s.all (fun u => s.all (fun v => !(edge n u v)))

def addSet (n : Nat) (acc : Nat × Nat) (mask : Nat) : Nat × Nat :=
  let s := chosen n mask
  if independent n s then
    if acc.1 < s.length then (s.length,1)
    else if acc.1 = s.length then (acc.1, acc.2+1) else acc
  else acc

def census (n : Nat) : Nat × Nat :=
  (List.range (2^(2^n))).foldl (addSet n) (0,0)

theorem small1 : census 1 = (1,2) := by decide
theorem small2 : census 2 = (2,1) := by decide
set_option maxRecDepth 4096 in
theorem small3 : census 3 = (3,6) := by decide

#print axioms sumsBound
#print axioms satOfEqual
#print axioms oneDefect
#print axioms satSumEqual
#print axioms OneDown.sums
#print axioms xorInvol
#print axioms xorSwap
#print axioms xorFlipBoth
#print axioms xorMoveNot
#print axioms deriveLift
#print axioms liftDerive
#print axioms liftFlip
#print axioms deriveFlip
#print axioms fiberTwo
#print axioms liftHead
#print axioms fiberDistinct
#print axioms deriveAppendOne
#print axioms deriveShift
#print axioms deriveZip
#print axioms zipFlip
#print axioms zipFlipPrefix
#print axioms alternatingNec
#print axioms validEdgeCount
#print axioms walkCount
#print axioms closedCount
#print axioms saturatedOneTie
#print axioms defectThreeTies
#print axioms bothCandidateCaps
#print axioms fixedSheetSize
#print axioms small1
#print axioms small2
#print axioms small3
end DeBruijnOptima
