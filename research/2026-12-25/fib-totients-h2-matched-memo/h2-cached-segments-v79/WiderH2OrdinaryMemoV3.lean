import WiderH2AdaptiveDevCore

namespace WiderH2OrdinaryMemoV3

open WiderFrontRankCore WiderResidualData
open WiderOrdinaryWheelRankCounts WiderWheeledDyadicEuler WiderRankTailCore

def products (n : Nat) : List PrimeRankEntry → Nat → Nat → Nat × Nat
  | [], a, b => (a,b)
  | p :: ps, a, b =>
    if n % p.r == 0 then products n ps (a*(p.p-1)) (b*p.p)
    else products n ps a b

theorem products_spec (n : Nat) (ps : List PrimeRankEntry) (a b : Nat) :
    products n ps a b =
      (a * WiderEulerCore.numer ((ps.filter (fun p => n % p.r == 0)).map PrimeRankEntry.p),
       b * ((ps.filter (fun p => n % p.r == 0)).map PrimeRankEntry.p).prod) := by
  induction ps generalizing a b with
  | nil => simp [products,WiderEulerCore.numer]
  | cons p ps ih =>
    cases h : (n % p.r == 0) <;> simp [products,h,ih,WiderEulerCore.numer,Nat.mul_assoc]

def frontPair (n : Nat) : Nat × Nat := products n ranksTo1001 1 1

theorem frontPair_eq (n : Nat) :
    frontPair n =
      (WiderEulerCore.numer (WiderFrontBridge.front n),(WiderFrontBridge.front n).prod) := by
  simpa [frontPair,WiderFrontBridge.front,support1001] using products_spec n ranksTo1001 1 1

private theorem exactLog1002 : ((1002 : Nat) ^100).log2 = 996 := by decide +kernel

def basic (n : Nat) (forward : Bool) : Bool :=
  let r := WiderFrontBaseline.smallRow n forward
  let d := r.gapStep
  let c := 100*(7*r.lower/10)/996
  match frontPair r.lower, frontPair r.upper with
  | (l,pl),(u,pu) =>
    decide ((1001+d*c) * (r.smallHi*(u*pl))^d < 1001 * (r.smallLo*(l*pu))^d)

theorem basic_eq (n : Nat) (forward : Bool) :
    basic n forward = WiderFrontBaseline.cheap n forward := by
  have e : (WiderFrontBaseline.smallRow n forward).cap =
      100*(7*(WiderFrontBaseline.smallRow n forward).lower/10)/996 := by
    unfold Row.cap
    change 100*(7*(WiderFrontBaseline.smallRow n forward).lower/10)/((1002:Nat)^100).log2 = _
    rw [exactLog1002]
  simp only [basic,frontPair_eq,WiderFrontBaseline.cheap,Row.cheapGap,e]
  rfl

def keep (ds : List Nat) (r : Nat) : Bool :=
  !ds.any (fun z => decide (z < r ∧ z ∣ r))

def sumPair (f g : Nat → Nat) (test : Nat → Bool) : List Nat → Nat → Nat → Nat × Nat
  | [], a, b => (a,b)
  | r :: rs, a, b =>
    let c := g r
    sumPair f g test rs (a+min (f r) c) (b+(if test r then c else 0))

theorem sumPair_spec (f g : Nat → Nat) (test : Nat → Bool) (rs : List Nat) (a b : Nat) :
    sumPair f g test rs a b =
      (a+(rs.map (fun r => min (f r) (g r))).sum,b+((rs.filter test).map g).sum) := by
  induction rs generalizing a b with
  | nil => simp [sumPair]
  | cons r rs ih =>
    cases h : test r <;> simp [sumPair,h,ih,Nat.add_assoc]

def cachedBound (m W B x : Nat) (ranks : List Nat) : Nat :=
  match sumPair cap1001 (fun q => apCount m q W B x) (keep ranks) ranks 0 0 with
  | (p,q) => min (cap1001 m) (min p q)

theorem cachedBound_eq (m W B x : Nat) (rs : List Nat) :
    cachedBound m W B x rs = bound cap1001 m W B x rs := by
  simp only [cachedBound,bound,sumPair_spec,Nat.zero_add,WiderSmallDivisor.minimalCover]
  rfl

def cachedBudget (m W k : Nat) (rs : List Nat) : Nat :=
  cap1001 m + lowerBill (fun x => cachedBound m W 1001 x rs) (dyadicBins 1001 k)

theorem cachedBudget_eq (m W k : Nat) (rs : List Nat)
    (hr : rs = ranks m smooth1001) :
    cachedBudget m W k rs = totalBudget m W k := by
  subst rs
  simp only [cachedBudget,totalBudget,cachedBound_eq]
  rfl

def dyadic (n : Nat) (v : Bool) (W k : Nat) (rs : List Nat) : Bool :=
  let r := WiderFrontBaseline.smallRow n v
  let Q := 1001*2^k
  match frontPair r.lower, frontPair r.upper with
  | (l,pl),(u,pu) =>
    let U := r.smallHi*u*pl
    let L := r.smallLo*l*pu
    decide (Q*U + cachedBudget r.lower W k rs * L < Q*L)

theorem dyadic_eq (n : Nat) (v : Bool) (W k : Nat) (rs : List Nat)
    (hr : rs = ranks (WiderFrontBaseline.smallRow n v).lower smooth1001) :
    dyadic n v W k rs = WiderWheeledComparison.cheap n v W k := by
  simp only [dyadic,frontPair_eq,cachedBudget_eq _ _ _ _ hr]
  rfl

theorem dyadic_sound {n W k : Nat} {v : Bool} {rs : List Nat}
    (hn : 4501 ≤ n ∧ n ≤ 31504) (hW : 0 < W) (hDiv : W ∣ 30030)
    (hd : rs = ranks (WiderFrontBaseline.smallRow n v).lower smooth1001)
    (hc : dyadic n v W k rs = true) :
    (Nat.fib n).totient ≠ (Nat.fib (n+1)).totient :=
  WiderWheeledComparison.sound (v:=v) hn hW hDiv ((dyadic_eq n v W k rs hd).symm.trans hc)

theorem basic4501 : (Nat.fib 4501).totient ≠ (Nat.fib 4502).totient :=
  WiderFrontBaseline.cheap_sound (v:=true) (by decide) ((basic_eq 4501 true).symm.trans (by decide +kernel))

def demo4531Ranks : List Nat := [4532,2266,1133,412,206,103]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem known4531 : (Nat.fib 4531).totient ≠ (Nat.fib 4532).totient :=
  dyadic_sound (v:=true) (W:=30) (k:=5) (rs:=demo4531Ranks)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms products_spec
#print axioms frontPair_eq
#print axioms basic_eq
#print axioms sumPair_spec
#print axioms cachedBound_eq
#print axioms cachedBudget_eq
#print axioms dyadic_eq
#print axioms dyadic_sound
#print axioms basic4501
#print axioms known4531

end WiderH2OrdinaryMemoV3
