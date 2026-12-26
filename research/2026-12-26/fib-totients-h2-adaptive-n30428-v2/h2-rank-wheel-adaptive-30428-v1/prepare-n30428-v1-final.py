"""Regenerate one filtered rank-wheel proof using exact Fibonacci arithmetic and small AP slices."""
from hashlib import sha256
from math import gcd,isqrt,prod
from pathlib import Path
import json
P=Path(__file__).resolve().parent
B=P.parent
def digest(x):return sha256(x).hexdigest()
def exact(p,h):
    b=p.read_bytes();assert not p.is_symlink() and digest(b)==h,p
    return b
def rawdigest(z):
    return digest(z.to_bytes(max(1,(z.bit_length()+7)//8),'big'))
paperRaw=exact(B/'sweep-rank-wheel-adaptive-prefix-v1.actual.json','22a4edb9f8408b29a7a0c2289f8d79b1afc41c691fcf27007798d6dc3f166395')
j=json.loads(paperRaw)
rr,=[r for r in j['grid']['raw']['64']['items'] if r['n']==30428]
n=30428; m=n; other=n+1
assert rr['m']==n and rr['route']==255 and rr['possibleTailSize']==877 and rr['tested']==64 and rr['removedAmongEarly']==63
assert all(r['n']!=n for r in j['grid']['raw']['32']['items']) and rr['budgetBoundary']
boundary=rr['boundary']
assert boundary==44303167
route=exact(B/'h2-route-4501-31504-v1.bin','276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
assert route[n-4501]==255
ledger=exact(B/'h2-verified-prefix-ledger-13984-with-18151.actual.json','11af5eceb6136ab93948ddc1b8c91eb1956a26e7decf7bc6c57bfab2145a8110')
data=json.loads(ledger)
assert data['range']==[4501,18484] and data['verifiedUniqueCases']==13985 and [t['interval'] for t in data['disjointEvidence']]==[[29204,29204]]
assert [t['interval'] for t in data['absorbedDisjointEvidence']]==[[18151,18151]]
small=[q for q in range(2,1002) if all(q%x for x in range(2,isqrt(q)+1))]
assert len(small)==168
w=prod(small)
F=[0,1]
while len(F)<=n+1:F.append(F[-1]+F[-2])
L=[p for p in small if F[n]%p==0]
U=[p for p in small if F[n+1]%p==0]
assert L==[3] and U==[2,13,17,53,97,109,137,293,421,829]
d=[r for r in range(1,n+1) if n%r==0]
assert d==[1,2,4,7607,15214,30428] and n==4*7607
step=15214; anchors=(1,15213);chunks=73; width=40
size=chunks*width
assert boundary<step*size
univ=sorted(set(a+step*i for a in anchors for i in range(size) if 1001<a+step*i<=boundary and gcd(a+step*i,w)==1))
assert univ[-1]==boundary and len(univ)==941
tested=[(q,F[n]%q) for q in univ[:64]]
assert digest(json.dumps(tested,separators=(',',':')).encode())==rr['testedPrefixAndResidueSHA']
assert [q for q,r in tested if r==0]==[30427]
last=tested[-1][0]
assert last==3560077
def pred(q):return 1001<q<boundary and gcd(q,w)==1 and (q>last or F[n]%q==0)
cand=[q for q in univ if pred(q)]
assert len(cand)==877 and min(cand)==30427 and max(cand)==44272741
D=prod(cand);N=prod(q-1 for q in cand);e=7*n//10
assert e==21299 and F[n] < 2**e and D < 2**e < boundary*D
h=1618034*prod(q-1 for q in U)*prod(L); k=10**6*prod(q-1 for q in L)*prod(U)
assert F[n+1]*10**6<=F[n]*1618034 and N*k-h*D>0 and rawdigest(N*k-h*D)==rr['minimumCrossMarginSHA']
base=exact(B/'h2-rank-wheel-min-product-lean-v1/WiderRankWheel18151V5.lean','5e1503cec93575929b9ea8f3d752db390984e6f3050728b9b8749112d4fe88c4').decode()
name='WiderRankWheel30428AdaptiveV1'
inp=base[:base.index('private abbrev f')]
inp=inp.replace('WiderRankWheel18151V5',name)
inp+=r"""
private abbrev f := Nat.fib 30428
private abbrev g := Nat.fib 30429
private def boundary : ℕ := 44303167
private def prefixEnd : ℕ := 3560077
private def wheelFactors : List ℕ := WHEEL_LIST
private def wheel : ℕ := WHEEL_VALUE
private def L : List ℕ := LOWER_FACTORS
private def U : List ℕ := UPPER_FACTORS
private def T := f.primeFactors.filter (fun p => 1001 < p)

set_option maxRecDepth 12000 in
private theorem wheel_eq : wheelFactors.prod = wheel := by decide +kernel

set_option maxRecDepth 12000 in
private theorem wheel_gates : wheelFactors.all (fun p => decide (0 < p ∧ p ≤ 1001)) = true := by decide +kernel

private theorem coprime_factors {p : ℕ} (hp : p.Prime) (hbig : 1001 < p) (l : List ℕ)
    (hs : ∀ x ∈ l, 0 < x ∧ x ≤ 1001) : p.Coprime l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons]
    apply Nat.coprime_mul_iff_right.mpr
    have h := hs x (List.mem_cons_self ..)
    refine ⟨hp.coprime_iff_not_dvd.mpr ?_, ih ?_⟩
    · intro hdiv
      exact (not_le_of_gt hbig) ((Nat.le_of_dvd h.1 hdiv).trans h.2)
    · intro t ht
      exact hs t (List.mem_cons_of_mem x ht)

theorem coprimeWheel {p : ℕ} (hp : p.Prime) (hbig : 1001 < p) : p.Coprime wheel := by
  rw [← wheel_eq]
  apply coprime_factors hp hbig
  intro x hx
  exact of_decide_eq_true ((List.all_eq_true.mp wheel_gates) x hx)
#print axioms coprimeWheel

private def pass (q : ℕ) : Bool :=
  decide (1001 < q ∧ q < boundary) &&
  (decide (q.Coprime wheel) &&
    (if q ≤ prefixEnd then WiderRankFastCutoff.fastFib 30428 % q == 0 else true))

private def run (a : ℕ) : List ℕ :=
  ((List.range 2920).map (fun j => a + 15214*j)).filter pass
private def xs : List ℕ := run 1 ++ run 15213
private def Q := xs.toFinset

private theorem safePass {p : ℕ} (hp : 1001 < p) (hc : p < boundary)
    (hw : p.Coprime wheel) (hd : p ∣ f) : pass p = true := by
  unfold pass
  refine Bool.and_eq_true.mpr ⟨decide_eq_true_eq.mpr ⟨hp,hc⟩, Bool.and_eq_true.mpr ⟨decide_eq_true_eq.mpr hw,?_⟩⟩
  split
  · apply beq_iff_eq.mpr
    rw [WiderRankFastCutoff.fastFib_eq (by decide : 30428 < 2^15)]
    exact Nat.mod_eq_zero_of_dvd hd
  · rfl

private theorem passRange {q : ℕ} (h : pass q = true) : 1001 < q ∧ q < boundary :=
  of_decide_eq_true ((Bool.and_eq_true.mp h).1)

private theorem coversRun {a p : ℕ}
    (hp : pass p = true) (hc : p < boundary)
    (h : ∃ j, p = a+15214*j) : p ∈ run a := by
  obtain ⟨j,ej⟩ := h
  have hj : j < 2920 := by unfold boundary at hc; omega
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr hj,ej.symm⟩,hp⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankGate : (ranks 30428 smooth1001).all (fun r => decide (7607 ∣ r)) = true := by
  decide +kernel

theorem coverage (p : ℕ) (hp : p ∈ T) (hc : p < boundary) : p ∈ Q := by
  have h := Finset.mem_filter.mp hp
  have hpP := Nat.prime_of_mem_primeFactors h.1
  have hpD := Nat.dvd_of_mem_primeFactors h.1
  have h5 : 5 < p := by omega
  obtain ⟨r,hr0,hrM,hrP,hres⟩ :=
    WiderFibRankResidue.fib_prime_divisor_index (m:=30428) (by decide) hpP h5 hpD
  have hnS : r ∉ smooth1001 := fun hr => (Nat.not_le_of_gt h.2) (smooth_safe r hr p hpP hrP)
  have hd := (WiderSmallDivisor.divs178_spec (q:=r) (by decide : 0 < 30428) (by decide)).mpr ⟨hr0,hrM⟩
  have hR : r ∈ ranks 30428 smooth1001 := List.mem_filter.mpr ⟨hd,decide_eq_true_eq.mpr hnS⟩
  have hsmall := decide_eq_true_eq.mp ((List.all_eq_true.mp rankGate) r hR)
  have hres' : 7607 ∣ p-1 ∨ 7607 ∣ p+1 := hres.elim (fun h => Or.inl (hsmall.trans h)) (fun h => Or.inr (hsmall.trans h))
  have hpodd := Nat.odd_iff.mp (hpP.odd_of_ne_two (by omega))
  have hx := WiderRankPositiveAP.in_two_APs (m:=30428) (r:=7607)
    (by decide) (by decide) hpP.one_lt hpodd
    (fun he => False.elim ((by decide : 30428 % 2 ≠ 1) he)) hres'
  have hcheck := safePass h.2 hc (coprimeWheel hpP h.2) hpD
  apply List.mem_toFinset.mpr
  apply List.mem_append.mpr
  rcases hx with hpos | hneg
  · exact Or.inl (coversRun hcheck hc hpos)
  · exact Or.inr (coversRun hcheck hc hneg)

#print axioms coverage

private theorem xsRange (p : ℕ) (hp : p ∈ xs) : 1001 < p ∧ p < boundary := by
  have h : p ∈ run 1 ∨ p ∈ run 15213 := List.mem_append.mp hp
  have sub (a : ℕ) (ha : p ∈ run a) := passRange (List.mem_filter.mp ha).2
  exact h.elim (sub 1) (sub 15213)

"""
for a0,a1 in {"WHEEL_LIST":str(small),"WHEEL_VALUE":str(w),"LOWER_FACTORS":str(L),"UPPER_FACTORS":str(U)}.items():
    assert inp.count(a0)==1
    inp=inp.replace(a0,a1)
out=base[base.index('private theorem runForm'):base.index('private abbrev Stats')]
out=out.replace('4538','15214').replace('4537','15213').replace('810','2920')
out=out.replace('45','40').replace('0 18','0 73')
assert '45' not in out
inp+=out+base[base.index('private abbrev Stats'):base.index('private def boxL0')]
full=[]
triple=[]
setup='set_option maxRecDepth 24000 in\nset_option maxHeartbeats 5000000 in\n'
for a,label in zip(anchors,('L','R')):
    names=[];blocks=[]
    for i in range(chunks):
        lo=i*width
        sub=[a+step*j for j in range(lo,lo+width) if pred(a+step*j)]
        full+=sub
        nm=f'box{label}{i}';th=f'stats{label}{i}'
        names.append(nm);blocks.append(th)
        d0=prod(sub);n0=prod(q-1 for q in sub)
        triple.append([a,lo,width,len(sub),rawdigest(d0),rawdigest(n0)])
        inp+=f'private def {nm} : Stats := ({len(sub)},{d0},{n0})\n'+setup
        inp+=f'private theorem {th} : stats (runSlice {a} {lo} {width}) = {nm} := by decide +kernel\n\n'
    roll='(0,1,1)'
    for nm in reversed(names):roll='(merge '+nm+' '+roll+')'
    inp+=f"""private def summary{label} : Stats := {roll}
set_option maxRecDepth 60000 in
private theorem statsRun{label} : stats (run {a}) = summary{label} := by
  rw [run_eq_chunks]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,{','.join(blocks)},stats_nil,summary{label}]

"""
assert sorted(full)==cand and len(full)==len(set(full))==877
x=base[base.index('private def summary : Stats'):base.index('set_option maxRecDepth 60000 in\ntheorem comparison :')]
x=x.replace('= 622','= 877').replace('12706','21299').replace('18152','30428').replace('18151','30429')
x=x.replace('    1000000 * WiderEulerCore.numer U * L.prod * D <\n      1618033 * WiderEulerCore.numer L * U.prod * N','    1618034 * WiderEulerCore.numer U * L.prod * D <\n      1000000 * WiderEulerCore.numer L * U.prod * N')
assert '1618033' not in x
inp+=x+r"""
set_option maxRecDepth 60000 in
theorem comparison : (Nat.fib 30428).totient ≠ (Nat.fib 30429).totient := by
  change f.totient ≠ g.totient
  let r := WiderFrontBaseline.smallRow 30428 false
  have hr : 1000000*g ≤ 1618034*f := WiderResidualData.ratio_from_index r (by decide)
  exact Ne.symm (comparisonGeneric (Nat.fib_pos.mpr (by decide)) hr lower upper exactGap)
#print axioms comparison

end WiderRankWheel30428AdaptiveV1
"""
dst=P/(name+'.lean')
payload=inp.encode()
assert payload.count(b'#print axioms ')==8
if dst.exists():
    assert not dst.is_symlink() and dst.read_bytes()==payload
else:
    dst.open('xb').write(payload)
print(json.dumps(dict(scope='Independent exact arithmetic of adaptive low-candidate exclusions; Lean source not verified here.',
    n=n,lower=m,upper=other,frontL=L,frontU=U,rankDivisors=d,rankAnchor=7607,step=step,anchors=anchors,source=[dst.name,len(payload),digest(payload)],
    boundary=boundary,firstAndLast=[min(cand),max(cand)],numberRetained=len(cand),prefixChecked=64,prefixMaximum=last,prefixNondivisors=63,
    prefixRemainders=tested,onlyDividesAmongChecked=30427,budgetExponent=e,prefixProductSHA=rawdigest(D),prefixEulerNumeratorSHA=rawdigest(N),
    wheelFactors=small,wheelBinarySHA=rawdigest(w),crossMarginSHA=rawdigest(N*k-h*D),leastPositiveGapApprox=rr['normalizedGapApprox'],
    sliceWidth=width,sliceCount=len(triple),maxRetainedPerSlice=max(x[3] for x in triple),sliceDigests=triple,
    pinnedAdaptivePaperRawSHA=digest(paperRaw),priorLedgerSHA=digest(ledger),priorDistinct=13985),indent=2,sort_keys=True))
