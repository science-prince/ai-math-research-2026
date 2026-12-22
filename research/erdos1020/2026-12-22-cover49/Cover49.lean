import Std
namespace Cover49
set_option maxHeartbeats 150000000
set_option maxRecDepth 50000

-- Exact integer arithmetic only. The graph deductions are separate.
def nc (n k : Nat) : Nat :=
  match k with
  | 0 => 1
  | 1 => n
  | 2 => n*(n-1)/2
  | 3 => n*(n-1)*(n-2)/6
  | 4 => n*(n-1)*(n-2)*(n-3)/24
  | 5 => n*(n-1)*(n-2)*(n-3)*(n-4)/120
  | _ => 0 -- certificate only uses k ≤ 5
def base : Nat := 44*2*360360
def den : Nat := base*nc 175 4
def wt (i : Nat) : Nat := base*nc 175 (5-i)
def w (i : Nat) : Nat := (base/44)*43*nc 175 (5-i)
def target : Nat := 387*den + 43*((List.range 4).map fun j =>
  (nc 9 (j+2))*wt (j+2)).sum

theorem peak :
    target*125425=den*53240643 ∧ 424*den<target ∧ target<425*den ∧
    nc 223 5-nc 183 5=2774119998 ∧ nc 204 5=2802350040 ∧
    nc 224 5-nc 184 5=2829198008 := by decide +kernel

theorem hall_square (B u : Int) (h0 : 1 ≤ u) (h1 : u ≤ B) :
    B ≤ u*(B+1-u) := by
  have p := Int.mul_nonneg (show 0 ≤ u-1 by omega) (show 0 ≤ B-u by omega)
  have e : u*(B+1-u)-B=(u-1)*(B-u) := by grind
  omega

theorem mixed_rank_reverse (a b : Nat) (h : a+b ≤ 5) : 2*nc a 2*nc b 2 ≤ 6 := by
  have ha : a < 6 := by omega
  have hb : b < 6 := by omega
  have htab : ∀ a b : Fin 6, a.val+b.val ≤ 5 → 2*nc a.val 2*nc b.val 2 ≤ 6 :=
    by decide +kernel
  exact htab ⟨a,ha⟩ ⟨b,hb⟩ h

theorem row_splice :
    2+5+6=13 ∧ 49-13=38-2 ∧ 9<36 ∧
    nc 4 2*nc 38 2*2*4^4=2159616 ∧
    10*24*25 < 2159616 := by decide +kernel

theorem incidence_pays (bad good links : Int)
    (a : 2159616*bad ≤ links) (b : links ≤ 24*good) (hb : 0 ≤ bad) :
    0 ≤ good-250*bad := by omega

-- When sizes u range from lo to columns, the worst Hall polynomial
-- is attained at an endpoint.  Verify it in the kernel symbolically.
theorem hall_concave (B lo u hi : Int) (h0 : lo ≤ u) (h1 : u ≤ hi) :
    min (lo*(B+1-lo)) (hi*(B+1-hi)) ≤ u*(B+1-u) := by
  by_cases h : 0 ≤ B+1-u-lo
  · have p := Int.mul_nonneg (show 0 ≤ u-lo by omega) h
    have e : u*(B+1-u)-lo*(B+1-lo)=(u-lo)*(B+1-u-lo) := by grind
    have f : lo*(B+1-lo) ≤ u*(B+1-u) := by omega
    omega
  · have p := Int.mul_nonneg (show 0 ≤ hi-u by omega) (show 0 ≤ hi+u-B-1 by omega)
    have e : u*(B+1-u)-hi*(B+1-hi)=(hi-u)*(hi+u-B-1) := by grind
    have f : hi*(B+1-hi) ≤ u*(B+1-u) := by omega
    omega

def hallFast (B c f d b : Nat) : Bool :=
  decide (c ≤ B) && (let lo := max 1 (b+2-d)
    decide (c < lo ∨ f < min (lo*(B+1-lo)) (c*(B+1-c))))

def split (v : Nat) : Nat :=
  nc v 3*w 3/2 + min (nc v 2*w 2) (nc v 4*w 4)

def inc (r c f pre prot b e q z j : Nat) : Nat := Id.run do
  let V := r-pre-prot
  let v := V-2*j
  let d := q-j
  let es := e-j
  let p0 := es*nc v 2*w 2
  let pair := if j ≤ 1 then max p0
    (min ((e-1)*nc V 2) (e*nc (V-2) 2)*w 2) else p0
  let amount := fun i : Nat =>
    if i*d ≤ v && 2*j+i*d ≤ z then
      let sample := min es (v/i)
      let m0 := es*(sample-d+1)*nc v i*w i/sample
      let m1 := if d==2 then
        max m0 (min ((es-1)*nc v i) (es*nc (v-i) i)*w i) else m0
      if i==5 then max m1 (43*wt i*nc v i*(v/i-d+1)/(v/i)) else m1
    else 0
  let drop := fun z' cd skip : Nat =>
    let rows := r-pre-2*j-z'
    let cols := c-cd
    decide (cd ≤ c ∧ z' ≤ v ∧ cols ≤ rows ∧ skip ≤ cols) &&
      hallFast rows (cols-skip) f (pre+2*j+z') b
  let normal0 := if drop (6*d) d 0 then (c-d+1)*split (v-6*(d-1)) else 0
  let cn := c-prot
  let normal1 := if decide (d==2 ∧ 2 ≤ cn ∧ 3 ≤ c ∧ f < 2*(c-2)) && drop 12 2 1 then
    let u := v-1
    let a := cn*(nc u 2*w 3 + min (nc u 1*w 2) (nc u 4*w 4) +
      min (nc u 2*w 2) (nc u 3*w 4))
    max normal0 (min ((cn-1)*split (v-6)) a)
    else normal0
  let mut absence := 0
  let mut score := none
  if d==2 then
    for i in [3,4,5] do
      if drop (i+6) 1 0 then
        let cand := absence+max normal1 (c*split (v-i))
        score := some (min (score.getD cand) cand)
        let charge := (if i==5 then 43*wt i else es*w i)*nc v i
        absence := absence+(charge-amount i)
  let normal := min (score.getD (absence+normal1)) (absence+normal1)
  return pair+amount 3+amount 4+amount 5+normal

def mode (t h E b k p : Nat) : Bool := Id.run do
  let r := 49-t
  let cp := 43-h
  let prior := (List.range p).foldl (fun a j =>
      let i := j+1
      min a ((k-p+i)*(r-min i b)+(p-i)*(r-b))) (k*r)
  if p<k && E<prior then return true
  let e := h-t+1+k-p
  let pre := if p<k then p else 0
  let prot := if p<k then 0 else k
  let c := if p<k then cp-k else cp
  let f := if p<k then E-prior else E
  let q := 41-(t+pre+c)
  let V := r-pre-prot
  let z := ((List.range (V+1)).find? fun d => let z := V-d
    decide (2*q ≤ z) && hallFast (r-pre-z) c f (pre+z) b).map (V-·)
  match z with
  | none => return false
  | some z =>
    return decide (1 ≤ q ∧ q ≤ e) && (List.range q).all fun j =>
      let sc := den*(r*h+E)+inc r c f pre prot b e q z j
      decide (25*target+den ≤ 25*sc) ||
      decide (t=0 ∧ h=5 ∧ b=0 ∧ k=0 ∧ p=0 ∧ j=1 ∧ E≤9 ∧ target < sc+10*den)

def single (t h E b : Nat) : Bool :=
  if t==39 then decide (b=49 ∧ h=42 ∧ E≤4 ∧ 25*target+den ≤
      25*(den*((49-t)*h+E)+h*nc 9 2*w 2))
  else decide (b < 49-t) &&
    mode t h E b 0 0 &&
    (List.range (min (43-h) (E/(49-t-b)))).all (fun k0 =>
      (List.range (k0+1)).all fun p0 => mode t h E b (k0+1) (p0+1))

abbrev Band := Nat × Nat × List (Nat × Nat)
def table : List Band := [
  (0,3,[(43,0),(41,6),(39,7),(13,8),(11,9),(8,8),(2,7),(28,6),(7,8),(34,7),(6,8),(38,9),(8,10)]),
  (0,4,[(37,0),(25,12),(2,10),(6,9),(10,8),(24,9),(2,8),(2,7),(18,6),(9,7),(2,6),(6,8),(35,7),(6,8),(38,9),(7,10)]),
  (0,5,[(39,0),(30,10),(2,9),(2,8),(9,7),(16,8),(25,7),(13,8),(38,9),(6,10)]),
  (0,6,[(40,0),(13,9),(27,8),(37,9),(14,10)]),
  (0,7,[(39,0),(37,10),(6,11)]),
  (0,8,[(33,0)]),
  (1,4,[(42,0),(40,6),(28,7),(2,6),(3,5),(14,4),(49,5),(4,6),(39,7),(6,8),(6,9)]),
  (1,5,[(40,0),(20,8),(2,7),(2,6),(20,5),(7,6),(35,5),(9,6),(39,7),(6,8),(5,9)]),
  (1,6,[(41,0),(14,7),(27,6),(38,7),(13,8),(4,9)]),
  (1,7,[(40,0),(38,8),(11,9)]),
  (1,8,[(38,0),(3,10)]),
  (2,5,[(41,0),(26,6),(2,5),(3,4),(14,3),(14,4),(29,3),(5,4),(40,5),(4,6),(12,7)]),
  (2,6,[(42,0),(7,5),(35,4),(39,5),(9,6),(11,7)]),
  (2,7,[(41,0),(39,6),(16,7)]),
  (2,8,[(39,0),(10,8)]),
  (2,9,[(2,0)]),
  (3,6,[(43,0),(16,3),(27,2),(40,3),(5,4),(18,5)]),
  (3,7,[(42,0),(40,4),(21,5)]),
  (3,8,[(40,0),(17,6)]),
  (3,9,[(11,0)]),
  (4,7,[(43,0),(41,2),(26,3)]),
  (4,8,[(41,0),(24,4)]),
  (4,9,[(20,0)]),
  (5,8,[(42,0),(31,2)]),
  (5,9,[(29,0)]),
  (6,9,[(38,0)]),
  (7,10,[(5,0)]),
  (39,42,[(5,49)])
]
def checkBand (row : Band) : Bool := Id.run do
  let (t,h,rs) := row
  let (coverage,result) := rs.foldl (fun (pos,ok) (len,b) =>
    (pos+len, ok && decide (0<len) && (List.range len).all fun d => single t h (pos+d) b))
    (0,true)
  return result && coverage == 425-(49-t)*h

def bandDomain : List (Nat × Nat) :=
  (List.range 40).flatMap fun t =>
    let h0 := 3+t
    (List.range (min 43 (424/(49-t))+1-h0)).map fun d => (t,h0+d)

theorem bands_complete : table.map (fun (t,h,_) => (t,h)) = bandDomain := by decide +kernel
theorem pure_hall_cert :
    (List.range 40).all (fun u => 41 < (u+1)*(42-u)) = true ∧
    (List.range 39).all (fun u => 40 < (u+1)*(41-u)) = true := by decide +kernel

def cut (t h pos len b : Nat) : Bool := (List.range len).all fun d => single t h (pos+d) b

abbrev Chunk := Nat × Nat × Nat × Nat × Nat
def chunkCheck (x : Chunk) : Bool :=
  let (t,h,pos,len,b) := x
  cut t h pos len b

def sections (row : Band) : List Chunk := Id.run do
  let (t,h,runs) := row
  let mut pos := 0
  let mut chunks := []
  for (len,b) in runs do
    for i in List.range ((len+11)/12) do
      let offset := 12*i
      chunks := chunks.concat (t,h,pos+offset,min 12 (len-offset),b)
    pos := pos+len
  return chunks

def manifest : List Chunk := table.flatMap sections

theorem coverage_complete :
    table.all (fun (t,h,runs) =>
      runs.all (fun a => decide (0 < a.1)) &&
      (runs.map Prod.fst).sum == 425-(49-t)*h) = true := by decide +kernel


#print axioms peak
#print axioms hall_square
#print axioms mixed_rank_reverse
#print axioms row_splice
#print axioms incidence_pays
#print axioms hall_concave
#print axioms bands_complete
#print axioms pure_hall_cert
#print axioms coverage_complete
end Cover49
