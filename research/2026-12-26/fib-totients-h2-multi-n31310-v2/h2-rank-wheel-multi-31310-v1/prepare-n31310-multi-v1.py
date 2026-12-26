"""Exact four-progression disjoint covering proof source for the original n31310 case."""
from hashlib import sha256
from pathlib import Path
from math import gcd,isqrt,prod
import json
P=Path(__file__).resolve().parent; B=P.parent
def H(b):return sha256(b).hexdigest()
def get(p,h):
    b=p.read_bytes();assert not p.is_symlink() and H(b)==h,p;return b
def hashN(n):return H(n.to_bytes(max(1,(n.bit_length()+7)//8),'big'))
a=get(B/'sweep-rank-wheel-adaptive-prefix-v1.actual.json','22a4edb9f8408b29a7a0c2289f8d79b1afc41c691fcf27007798d6dc3f166395')
f1=json.loads(a)['grid']['raw']
j,=[w for w in f1['8']['items'] if w['n']==31310]
assert j['m']==31310 and j['route']==255 and j['tested']==j['removedAmongEarly']==8 and j['possibleTailSize']==1372
ledger=get(B/'h2-verified-prefix-ledger-14496-with-18151-and-30428.actual.json','cf5a8748a28c930ecd76b76196b15373280da147636e8366567aaf189df27bc3')
ld=json.loads(ledger);assert ld['range']==[4501,18996] and ld['verifiedUniqueCases']==14498
assert [q['interval'][0] for q in ld['disjointEvidence']]==[29204,30428]
b=get(B/'h2-rank-wheel-adaptive-30428-v1/WiderRankWheel30428AdaptiveV2.lean','10194addfa3c9490b9d519c8397242705e84dcb7cda6305baa607bc634570261').decode()
n=31310; boundary=j['boundary']; assert boundary==180667
F=[0,1]
while len(F)<=n+1:F.append(F[-1]+F[-2])
W=[p for p in range(2,1002) if all(p%d for d in range(2,isqrt(p)+1))]
wheel=prod(W);assert len(W)==168
L=[p for p in W if F[n]%p==0];U=[p for p in W if F[n+1]%p==0]
assert L==[5,11,311,557,809] and U==[2,13,17,97,293,421]
SM={1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,24,26,27,28,30,36,42,44,88}
dv=[r for r in range(1,n+1) if n%r==0]
assert all(r%31==0 or r%101==0 or r in SM for r in dv)
width=40
spec=[(62,1,73),(62,61,73),(202,1,23),(202,201,23)]
C=[set(a+s*k for k in range(c*width) if 1001<a+s*k<=boundary and gcd(a+s*k,wheel)==1) for s,a,c in spec]
assert [len(x) for x in C]==[542,541,152,169]
assert not C[0]&C[1] and not C[2]&C[3] and len((C[0]|C[1])&(C[2]|C[3]))==23
Pall=sorted(set.union(*C));assert Pall[-1]==boundary and len(Pall)==1381
tests=[(p,F[n]%p) for p in Pall[:8]]
assert all(r for p,r in tests) and H(json.dumps(tests,separators=(',',':')).encode())==j['testedPrefixAndResidueSHA']
last=tests[-1][0];assert last==1489
def keep(q):
    return 1001<q<boundary and gcd(q,wheel)==1 and (q>last or F[n]%q==0)
def early(q):return q%62 in (1,61)
def own(s,q):return keep(q) and (s==62 or not early(q))
X=[x for x in Pall if keep(x)];assert (len(X),min(X),max(X))==(1372,1549,180419)
D=prod(X);N=prod(x-1 for x in X);e=7*n//10;assert e==21917 and D<(1<<e)<D*boundary
H0=1618034*prod(p-1 for p in U)*prod(L);A=10**6*prod(p-1 for p in L)*prod(U)
assert F[n+1]*10**6<=F[n]*1618034 and F[n] < 2**e
assert N*A-H0*D>0 and hashN(N*A-H0*D)==j['minimumCrossMarginSHA']
name='WiderRankWheel31310MultiV1';old='WiderRankWheel30428AdaptiveV2'
top=b[:b.index('private def pass (q')]
for u,v in ((old,name),('30428','31310'),('30429','31311'),('44303167','180667'),('3560077','1489'),
            ('private def L : List ℕ := [3]','private def L : List ℕ := '+str(L)),
            ('private def U : List ℕ := [2, 13, 17, 53, 97, 109, 137, 293, 421, 829]','private def U : List ℕ := '+str(U))):
    assert u in top,u
    top=top.replace(u,v)
src=top+r"""
private abbrev early (p : ℕ) : Prop := p % 62 = 1 ∨ p % 62 = 61

private def basePass (q : ℕ) : Bool :=
  decide (1001 < q ∧ q < boundary) &&
  (decide (q.Coprime wheel) &&
    (if q ≤ prefixEnd then WiderRankFastCutoff.fastFib 31310 % q == 0 else true))

private def pass (s q : ℕ) : Bool :=
  basePass q && (if s = 62 then true else decide (¬ early q))

private def slots (s : ℕ) : ℕ := if s=62 then 2920 else 920
private def run (s a : ℕ) : List ℕ :=
  ((List.range (slots s)).map (fun j => a + s*j)).filter (pass s)
private def leftGroup : List ℕ := run 62 1 ++ run 62 61
private def rightGroup : List ℕ := run 202 1 ++ run 202 201
private def xs : List ℕ := leftGroup ++ rightGroup
private def Q := xs.toFinset

private theorem safeBase {p : ℕ} (hp : 1001 < p) (hc : p < boundary)
    (hw : p.Coprime wheel) (hd : p ∣ f) : basePass p = true := by
  unfold basePass
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true_eq.mpr ⟨hp,hc⟩, Bool.and_eq_true_iff.mpr ⟨decide_eq_true_eq.mpr hw,?_⟩⟩
  split
  · apply beq_iff_eq.mpr
    rw [WiderRankFastCutoff.fastFib_eq (by decide : 31310 < 2^15)]
    exact Nat.mod_eq_zero_of_dvd hd
  · rfl

private theorem coverAP {s a p : ℕ} (hs : s=62 ∨ s=202) (hc : p < boundary)
    (ht : pass s p = true) (h : ∃ j, p = a+s*j) : p ∈ run s a := by
  obtain ⟨j,hej⟩ := h
  have hj : j < slots s := by
    unfold boundary at hc
    rcases hs with rfl | rfl
    · change j<2920
      omega
    · change j<920
      omega
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr hj,hej.symm⟩,ht⟩

private theorem coverResidue {s a p : ℕ} (hs : s=62 ∨ s=202) (hc : p < boundary)
    (ht : pass s p = true) (he : p % s = a) : p ∈ run s a :=
  coverAP hs hc ht ⟨p/s, (Nat.mod_add_div p s).symm.trans (congrArg (fun x => x+s*(p/s)) he)⟩

private theorem apMod {s a p : ℕ} (ha : a<s) (h : ∃ j, p=a+s*j) : p%s=a := by
  obtain ⟨j,hej⟩ := h
  rw [hej,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem rankGate : (ranks 31310 smooth1001).all (fun r => decide (31 ∣ r ∨ 101 ∣ r)) = true := by
  decide +kernel

theorem coverage (p : ℕ) (hp : p ∈ T) (hc : p < boundary) : p ∈ Q := by
  have h := Finset.mem_filter.mp hp
  have hpP := Nat.prime_of_mem_primeFactors h.1
  have hpD := Nat.dvd_of_mem_primeFactors h.1
  have h5 : 5 < p := by omega
  obtain ⟨r,hr0,hrM,hrP,hres⟩ :=
    WiderFibRankResidue.fib_prime_divisor_index (m:=31310) (by decide) hpP h5 hpD
  have hnS : r ∉ smooth1001 := fun hr => (Nat.not_le_of_gt h.2) (smooth_safe r hr p hpP hrP)
  have hd := (WiderSmallDivisor.divs178_spec (q:=r) (by decide : 0 < 31310) (by decide)).mpr ⟨hr0,hrM⟩
  have hR : r ∈ ranks 31310 smooth1001 := List.mem_filter.mpr ⟨hd,decide_eq_true_eq.mpr hnS⟩
  have hsmall := decide_eq_true_eq.mp ((List.all_eq_true.mp rankGate) r hR)
  have transported {d : ℕ} (hd : d ∣ r) : d ∣ p-1 ∨ d ∣ p+1 :=
    hres.elim (fun q => Or.inl (hd.trans q)) (fun q => Or.inr (hd.trans q))
  have hpodd := Nat.odd_iff.mp (hpP.odd_of_ne_two (by omega))
  have noMod4 : 31310 % 2 = 1 → p % 4 = 1 := fun he => False.elim ((by decide : 31310 % 2 ≠ 1) he)
  have bpass := safeBase h.2 hc (coprimeWheel hpP h.2) hpD
  apply List.mem_toFinset.mpr
  apply List.mem_append.mpr
  by_cases hE : early p
  · left
    have hc0 : pass 62 p = true := by simp [pass,bpass]
    apply List.mem_append.mpr
    exact hE.elim
      (fun ha => Or.inl (coverResidue (Or.inl rfl) hc hc0 ha))
      (fun ha => Or.inr (coverResidue (Or.inl rfl) hc hc0 ha))
  · right
    have h101 : 101 ∣ r := by
      apply hsmall.resolve_left
      intro h31
      have x := WiderRankPositiveAP.in_two_APs (m:=31310) (r:=31)
        (by decide) (by decide) hpP.one_lt hpodd noMod4 (transported h31)
      change (∃ j, p=1+62*j) ∨ (∃ j, p=61+62*j) at x
      exact hE (x.elim (fun q => Or.inl (apMod (by decide) q)) (fun q => Or.inr (apMod (by decide) q)))
    have x := WiderRankPositiveAP.in_two_APs (m:=31310) (r:=101)
      (by decide) (by decide) hpP.one_lt hpodd noMod4 (transported h101)
    change (∃ j, p=1+202*j) ∨ (∃ j, p=201+202*j) at x
    have hpass : pass 202 p = true := by simp [pass,bpass,hE]
    apply List.mem_append.mpr
    exact x.elim
      (fun hp => Or.inl (coverAP (Or.inr rfl) hc hpass hp))
      (fun hp => Or.inr (coverAP (Or.inr rfl) hc hpass hp))
#print axioms coverage

private theorem runForm {s a p : ℕ} (h : p ∈ run s a) : ∃ j,p=a+s*j := by
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact ⟨j,hj.symm⟩

private theorem sameStepDisjoint {s a b : ℕ} (ha : a<s) (hb : b<s) (hab : a≠b) :
    List.Disjoint (run s a) (run s b) := by
  rw [List.disjoint_iff_ne]
  intro p hp q hq he
  subst q
  exact hab ((apMod ha (runForm hp)).symm.trans (apMod hb (runForm hq)))

private theorem leftEarly {p : ℕ} (hp : p ∈ leftGroup) : early p :=
  (List.mem_append.mp hp).elim
    (fun h => Or.inl (apMod (by decide) (runForm h)))
    (fun h => Or.inr (apMod (by decide) (runForm h)))

private theorem runNotEarly {a p : ℕ} (h : p ∈ run 202 a) : ¬ early p := by
  have ha := (List.mem_filter.mp h).2
  have he := (Bool.and_eq_true_iff.mp ha).2
  change decide (¬ early p) = true at he
  exact of_decide_eq_true he

private theorem twoGroupsDisjoint : List.Disjoint leftGroup rightGroup := by
  rw [List.disjoint_iff_ne]
  intro p hp q hq he
  subst q
  exact (List.mem_append.mp hq).elim (fun h => runNotEarly h (leftEarly hp))
                                      (fun h => runNotEarly h (leftEarly hp))
#print axioms twoGroupsDisjoint

private theorem runNodup {s : ℕ} (hs : s=62 ∨ s=202) (a : ℕ) : (run s a).Nodup := by
  unfold run
  apply List.Nodup.filter
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj hij
  rcases hs with rfl | rfl <;> omega

theorem nodupXs : xs.Nodup :=
  ((runNodup (Or.inl rfl) 1).append (runNodup (Or.inl rfl) 61)
    (sameStepDisjoint (by decide) (by decide) (by decide))).append
    ((runNodup (Or.inr rfl) 1).append (runNodup (Or.inr rfl) 201)
      (sameStepDisjoint (by decide) (by decide) (by decide))) twoGroupsDisjoint
#print axioms nodupXs

private theorem rangeRun {s a p : ℕ} (h : p ∈ run s a) : 1001 < p ∧ p < boundary := by
  have hp := (List.mem_filter.mp h).2
  have hb : basePass p = true := (Bool.and_eq_true_iff.mp hp).1
  unfold basePass at hb
  exact of_decide_eq_true ((Bool.and_eq_true_iff.mp hb).1)

private theorem xsRange (p : ℕ) (hp : p ∈ xs) : 1001 < p ∧ p < boundary :=
  (List.mem_append.mp hp).elim
    (fun h => (List.mem_append.mp h).elim rangeRun rangeRun)
    (fun h => (List.mem_append.mp h).elim rangeRun rangeRun)

private def runSlice (s a base len : ℕ) : List ℕ :=
  ((List.range' base len).map (fun j => a + s*j)).filter (pass s)

private theorem runSlice_join (s a base k l : ℕ) :
    runSlice s a base (k+l) = runSlice s a base k ++ runSlice s a (base+k) l := by
  unfold runSlice
  rw [← List.range'_append_1 (s:=base) (m:=k) (n:=l),List.map_append,List.filter_append]

private def runChunks (s a base : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => runSlice s a base 40 ++ runChunks s a (base+40) k

private theorem runChunks_eq_slice (s a base k : ℕ) :
    runChunks s a base k = runSlice s a base (40*k) := by
  induction k generalizing base with
  | zero => simp [runChunks,runSlice]
  | succ k ih =>
    rw [runChunks,ih,Nat.mul_succ,Nat.add_comm (40*k) 40,runSlice_join]

private theorem run62_eq (a : ℕ) : run 62 a = runChunks 62 a 0 73 := by
  rw [runChunks_eq_slice]
  simp only [run,runSlice,slots,if_pos rfl,List.range_eq_range']

private theorem run202_eq (a : ℕ) : run 202 a = runChunks 202 a 0 23 := by
  rw [runChunks_eq_slice]
  simp only [run,runSlice,slots,if_neg (by decide : (202:ℕ) ≠ 62),List.range_eq_range']

"""
src+=b[b.index('private abbrev Stats'):b.index('private def boxL0')]
xs=[];data=[];setup='set_option maxRecDepth 24000 in\nset_option maxHeartbeats 5000000 in\n'
for (step,a0,c),lab in zip(spec,'ABCD'):
    names=[];proof=[]
    for i in range(c):
        lo=i*width
        sub=[a0+step*k for k in range(lo,lo+width) if own(step,a0+step*k)]
        d=prod(sub);u=prod(q-1 for q in sub)
        xs+=sub;data.append([step,a0,lo,len(sub),hashN(d),hashN(u)])
        nm=f'box{lab}{i}';th=f'stats{lab}{i}'
        names.append(nm);proof.append(th)
        src+=f'private def {nm} : Stats := ({len(sub)},{d},{u})\n'+setup
        src+=f'private theorem {th} : stats (runSlice {step} {a0} {lo} 40) = {nm} := by decide +kernel\n\n'
    r='(0,1,1)'
    for nm in reversed(names):r='(merge '+nm+' '+r+')'
    src+=f"""private def summary{lab} : Stats := {r}
set_option maxRecDepth 60000 in
private theorem statsRun{lab} : stats (run {step} {a0}) = summary{lab} := by
  rw [run{step}_eq]
  simp only [runChunks,Nat.zero_add,Nat.reduceAdd,stats_append,{','.join(proof)},stats_nil,summary{lab}]

"""
assert len(xs)==len(set(xs))==1372 and sorted(xs)==X
src+=r"""private def summary : Stats := merge (merge summaryA summaryB) (merge summaryC summaryD)
private theorem exactStats : stats xs = summary := by
  simp only [xs,leftGroup,rightGroup,stats_append,statsRunA,statsRunB,statsRunC,statsRunD,summary]
"""
v=b[b.index('set_option maxRecDepth 60000 in\ntheorem candidate_count'):].replace(old,name).replace('30428','31310').replace('30429','31311')
v=v.replace('= 877','= 1372').replace('21299','21917')
src+=v
bs=src.encode();assert bs.count(b'#print axioms ')==9 and '30428' not in src and '30429' not in src
f=P/(name+'.lean')
f.open('xb').write(bs)
T=get(B/'h2-adaptive-minimum-cutoff-exact.table.json','e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37')
nr,B0,m,_,_,rs=next(z for z in json.loads(T) if z[0]==n);assert nr==n and m==n
apProbes=0
for r in rs:
    s=r*(2 if r%2 else 1)
    apProbes+=sum(gcd(a+s*z,30030)==1 for a in (1,s-1) for z in range(max(0,(1001-a)//s+1),max(0,(B0-a)//s+1)))
assert apProbes==590
print(json.dumps(dict(scope='Exact independent arithmetic/partition check only; Lean source not verified by this script.',
    n=n,frontL=L,frontU=U,rankDivisors=dv,rankMinima=[31,101],progressionSpecs=spec,oldResidualGcdProbes=apProbes,
    cutoffOriginal=B0,prefixRemainders=tests,prefixEnd=last,prefixNondivisors=8,
    rawFourCounts=[len(i) for i in C],duplicateCount=23,boundary=boundary,distinctRetained=len(xs),budgetExponent=e,
    perSlice=data,sliceWidth=40,sliceCount=len(data),maxRetainedPerSlice=max(t[3] for t in data),checkedGapSHA=hashN(N*A-H0*D),
    source=[f.name,len(bs),H(bs)],priorLedgerSHA=H(ledger),priorDistinct=ld['verifiedUniqueCases']),indent=2,sort_keys=True))
