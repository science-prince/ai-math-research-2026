import Init
set_option autoImplicit false
namespace A259544SevenK4V1
def layer : List Nat → Nat → Nat → Nat
  | [],k,_ => if k==0 then 1 else 0
  | _::_,0,_ => 1
  | x::a,k+1,d => layer a (k+1) d ||| (layer a k d <<< (x*d))

end A259544SevenK4V1
namespace A259544K4BucketV1
open A259544SevenK4V1 (layer)
def bucket (a : List Nat) (r u k : Nat) : Nat :=
  bif r≤k then (layer a (k-r) (12/k)) <<< (u*(12/k)) else 0

def packed4 (p q r s : Nat) : Nat :=
  let u:=r|||s
  let v:=q|||u
  bif ((r&&&s)|||(q&&&u)|||(p&&&v)) == 0 then p|||v else 0

def fastBlock (a : List Nat) (r u : Nat) : Nat :=
  packed4 (bucket a r u 1) (bucket a r u 2) (bucket a r u 3) (bucket a r u 4)


end A259544K4BucketV1
namespace A259544K4PlanV1
open A259544SevenK4V1 (layer)
open A259544K4BucketV1 (packed4 fastBlock)
def bit (q x : Nat) : Nat := 1 <<< (q*x)

structure Plan where
  base : Nat
  aa : Nat
  ab : Nat
  ac : Nat
  ba : Nat
  bb : Nat
  ca : Nat

def make (a : List Nat) : Plan :=
  ⟨fastBlock a 0 0, layer a 1 6, layer a 2 4, layer a 3 3, layer a 1 4,
    layer a 2 3, layer a 1 3⟩

def one (p : Plan) (u : Nat) : Nat :=
  packed4 (bit 12 u) (p.aa <<< (u*6)) (p.ab <<< (u*4)) (p.ac <<< (u*3))

def two (p : Plan) (u : Nat) : Nat :=
  packed4 0 (bit 6 u) (p.ba <<< (u*4)) (p.bb <<< (u*3))

def three (p : Plan) (u : Nat) : Nat :=
  packed4 0 0 (bit 4 u) (p.ca <<< (u*3))

def four (_p : Plan) (u : Nat) : Nat := bit 3 u


end A259544K4PlanV1
namespace A259544K4RowsFastV1
open A259544K4PlanV1 (Plan make one two three four)
def cmp (m u : Nat) : Bool := u != 0 && m&&&u == 0
structure Mark where
  coord : Nat
  bits : Nat

def vp (p : Plan) (x : Nat) : Mark := ⟨x,one p x⟩
def np (p : Plan) (c d : Nat) : Mark := ⟨d,one p d ||| two p (c+d)⟩
def tp (p : Plan) (c d x : Nat) : Mark :=
  ⟨x,one p x ||| two p (c+x) ||| two p (d+x) ||| three p (c+d+x)⟩
def mp1 (p : Plan) (c : Nat) : Nat := p.base ||| one p c
def mp2 (p : Plan) (c d : Nat) : Nat := mp1 p c ||| (np p c d).bits

def vertex (p : Plan) (x : Nat) : Option Mark :=
  let u:=one p x
  bif cmp p.base u then some ⟨x,u⟩ else none

def neighbor (p : Plan) (a : Mark) (m0 : Nat) (b : Mark) : Option Mark :=
  let v := m0|||b.bits
  bif m0&&&b.bits != 0 then none else
  let u := two p (a.coord+b.coord)
  bif cmp v u then some ⟨b.coord,b.bits|||u⟩ else none

def wedge (p : Plan) (a b : Mark) (m0 : Nat) (c : Mark) : Option Mark :=
  bif m0&&&c.bits != 0 then none else
  let u:=two p (b.coord+c.coord)
  let v:=m0|||c.bits
  bif !(cmp v u) then none else
  let t:=three p (a.coord+b.coord+c.coord)
  bif cmp (v|||u) t then some ⟨c.coord,c.bits|||u|||t⟩ else none

def bad (p : Plan) (a b : Mark) (m0 : Nat)
    (skip : Nat→Nat→Nat→Nat→Bool) (c d : Mark) : Bool :=
  bif c.bits&&&d.bits != 0 then true else
  let v:=m0|||c.bits|||d.bits
  let u:=two p (c.coord+d.coord)
  bif !(cmp v u) then true else
  let r:=three p (a.coord+c.coord+d.coord)
  let v:=v|||u
  bif !(cmp v r) then true else
  let s:=three p (b.coord+c.coord+d.coord)
  let v:=v|||r
  bif !(cmp v s) then true else
  let t:=four p (a.coord+b.coord+c.coord+d.coord)
  !(cmp (v|||s) t) || skip a.coord b.coord c.coord d.coord

def allAfter (f : Mark → List Mark → Bool) : List Mark → Bool
  | [] => true
  | a::t => f a t && allAfter f t

def row (w h b : Nat) (skip : Nat→Nat→Nat→Nat→Bool) : Bool :=
  let z := w-h
  let p := make [0,b,z,w]
  bif p.base==0 then true else
  let verts := (List.range' (b+1) (z-b-1)).filterMap (vertex p)
  allAfter (fun a as =>
    let m0:=p.base|||a.bits
    let ns:=as.filterMap (neighbor p a m0)
    allAfter (fun d ds =>
      let md:=m0|||d.bits
      let ts:=ds.filterMap (wedge p a d md)
      allAfter (fun x xs => xs.all (bad p a d md skip x)) ts) ns) verts


def lowerBand (w h : Nat) : Bool :=
  (List.range' 1 (min (h-1) (w-h-31))).all (fun b => row w h b (fun _ _ _ _ => false))
def width (w : Nat) : Bool :=
  (List.range' 2 (w-64)).all (lowerBand w)

end A259544K4RowsFastV1
