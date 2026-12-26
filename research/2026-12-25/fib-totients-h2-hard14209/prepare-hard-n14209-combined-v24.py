"""Exact ordinary input row plus bounded modular certificate source; no Lean."""
from hashlib import sha256
from pathlib import Path
from math import gcd,lcm,isqrt,prod
import json,os,re,resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(100*2**20,)*2);resource.setrlimit(resource.RLIMIT_CPU,(5,5))
P=Path(__file__).resolve().parent;DD=P/'h2-cached-segments-v79'
sha=lambda b:sha256(b).hexdigest()
def get(path,h):
    f=P/path;b=f.read_bytes();assert sha(b)==h and not f.is_symlink(),path;return b
T=get('h2-adaptive-minimum-cutoff-exact.table.json','e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37')
CORE=get('h2-local-adaptive-core-v75/WiderH2AdaptiveDevCore.lean','20485ef28cd7e32835c4b043efb72535a082e683316b0d65be181fcaecd0f544')
V9=get('h2-cached-segments-v79/WiderHardPrime29204V9.lean','4e8451097d76580606575802f0bc8e7ccd0c677181941d366fb9c6b59ae5896e')
n,B,m,L,U,prior=next(z for z in json.loads(T) if z[0]==14209)
assert m==14210 and B==104905 and prior==[29,35,49] and B%4==1
F=[0,1]
while len(F)<=m: F.append(F[-1]+F[-2])
left,right=F[n],F[m]
es=[];C=right
def isp(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
assert L==sorted(set(L)) and U==sorted(set(U)) and all(isp(p) and p<=B for p in L+U)
for p in L:
    e=0
    while C%p==0:
        C//=p;e+=1
    assert 1<=e<=64
    es.append([p,e])
D=prod(p**e for p,e in es);LP=prod(L)
assert C*D==right and gcd(C,D)==1 and all(left%p==0 for p in U)
def modfib(bits,N):
    x,y=0,1
    for b in bin(bits)[2:]:
        z=x*(2*y-x)%N;w=(x*x+y*y)%N
        x,y=(z,w) if b=='0' else (w,(z+w)%N)
    return x
assert modfib(m,D)==0
def mod_cert(q):
    vp=modfib(m,D*q)
    assert vp==right%(D*q) and vp%D==0 and vp//D==C%q and gcd(vp//D,q)==1
    return [q.bit_length(),(D*q).bit_length(),sha(str(vp).encode())]
Q=int(re.search(rb'^def q1001 : Nat := (\d+)$',CORE,re.M)[1]);assert Q==lcm(*range(1,1002))
def pmaxpow(p):
    q=p
    while p*q<=1001:q*=p
    return q
sp=[pmaxpow(p) for p in range(2,1002) if isp(p)]
assert len(sp)==168 and prod(sp)==Q
blocks=[];u=1
for p in sp:
    if u>1 and (u*p).bit_length()>132:blocks.append(u);u=1
    u*=p
blocks += [u,LP]
assert prod(blocks)==Q*LP and gcd(C,Q)==1
dat=[mod_cert(k) for k in blocks];dc=mod_cert(D)
ds=[]
for d in range(1,179):
    if d*d<=m and m%d==0:ds.extend([d] if m//d==d else [d,m//d])
H=next(d for d in range(1,2**15) if F[d]>D)
rs0=[d for d in ds if gcd(C,F[d])>1]
rs1=[d for d in ds if d>=H or D%F[d]!=0]
assert rs0==rs1
ranks=[r for r in rs1 if not any(q<r and r%q==0 for q in rs1)]
assert sorted(ranks)==prior
cap=(100*(7*m//10))//(((B+1)**100).bit_length()-1)
X=prod(p-1 for p in U)*LP;Y=prod(p-1 for p in L)*prod(U)
assert 1618033*left<=1000000*right and right<(B+1)**(cap+1)
dd=4 if m%2 else 2
lg=(B+dd*cap)*(10**6*X)**dd;rg=B*(1618033*Y)**dd;assert lg<rg
st=[]
for r in ranks:
    step=(4 if m%2 else (2 if r%2 else 1))*r
    for a in (1,2*r-1 if m%2 else step-1):
        lo=max(0,(1001-a)//step+1);hi=max(0,(B-a)//step+1)
        delta=hi-lo;assert delta>0
        k=min(7,max(1,delta.bit_length()));w=2**k
        idx=[]
        for j in range(lo,hi,w):
            pts=[a+step*i for i in range(j,min(j+w,hi)) if gcd(a+step*i,30030)==1]
            assert all(gcd(C,p)==1 for p in pts)
            q=prod(pts);idx.append([j,len(pts),*mod_cert(q)])
        assert len(idx)==(delta+w-1)//w
        st.append(dict(rank=r,a=a,s=step,lo=lo,hi=hi,depth=k,width=w,cells=delta,admissible=sum(j[1] for j in idx),modularSlices=idx))
assert sum(s['admissible'] for s in st)==3984 and sum(s['cells'] for s in st)==8670
# Copy only the exactly verified trial-division proof idiom, without row-specific data.
vs=V9.decode()
trial=vs[vs.index('private def tdLoop'):vs.index('set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in\ntheorem exactTrialKeys')]
cs=CORE.decode();i=cs.index('private def tdLoop',cs.index('namespace WiderOneResidual'));j=cs.index('private def quickList',i)
assert trial.rstrip()==cs[i:j].rstrip()
rows=f"""import WiderWheelEligible29204V13

namespace WiderHardData14209V24
open WiderResidualData WiderModularStripGenericV4 WiderModularData29204V7
open WiderWheelSlices29204V11 WiderWheelEligible29204V13

def factors : Exponents := [{','.join('(%d,%d)' % tuple(z) for z in es)}]
def rowData : Row := ⟨{n},{B},true,{L},{U}⟩
abbrev C : Nat := WiderRankFastCutoff.fastFib {m} / powers factors
def ranksExact : List Nat := {ranks}

"""+trial
Dgate='set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in\n'
gate=lambda stmt:Dgate+'theorem '+stmt+' := by decide +kernel\n'
rows+=gate(f'exactTrialKeys : (keys factors).all isPrimeTD = true')
rows+="""
theorem keysPrime (p : Nat) (hp : p ∈ keys factors) : p.Prime :=
  prime_of_td ((List.all_eq_true.mp exactTrialKeys) p hp)

private theorem exBound (p : Nat × Nat) (hp : p ∈ factors) : p.2 ≤ 64 :=
  of_decide_eq_true ((List.all_eq_true.mp
    (show factors.all (fun z => decide (z.2 ≤ (64:Nat))) = true by decide)) p hp)

private theorem joinAll (f : Nat → Bool) (a b : List Nat)
    (h : a.all f = true) (g : b.all f = true) : (a++b).all f = true := by
  simp only [List.all_append,h,g,Bool.true_and]

"""
parts=[blocks[i:i+2] for i in range(0,len(blocks),2)]
test=f'fun q => decide (smallBlock {m} (powers factors) q)'
pattern=[f'part{i}' for i in range(len(parts))]
for i,val in enumerate(parts):
    rows+=f'def part{i} : List Nat := {val}\n'+gate(f'checkPart{i} : part{i}.all ({test}) = true')+f'#print axioms checkPart{i}\n\n'
rows+='def blocks : List Nat := '+' ++ '.join(pattern)+'\n\n'
rows+=gate('factorsExact : blocks.prod = WiderRankFastCutoff.q1001 * (keys factors).prod')
rows+=gate(f'dSmall : WiderFrontRankCore.resIter (powers factors) 15 {m} = 0')
tree=f'checkPart{len(parts)-1}'
for i in reversed(range(len(parts)-1)):
    tree=f'(@joinAll ({test}) part{i} ({" ++ ".join(pattern[i+1:])}) checkPart{i} {tree})'
rows+=f"""
theorem allGood : blocks.all ({test}) = true :=
  {tree}

theorem blocksGood (q : Nat) (hq : q ∈ blocks) : smallBlock {m} (powers factors) q :=
  of_decide_eq_true ((List.all_eq_true.mp allGood) q hq)

theorem oldPair : WiderRankStripped.stripMany 64 rowData.lowerPrimes (WiderRankFastCutoff.fastFib rowData.lower) = C ∧
    C.Coprime WiderRankFastCutoff.q1001 :=
  @directWithoutUnsplitResidue {m} 64 WiderRankFastCutoff.q1001 factors blocks
    (by decide) (by decide) (by decide) keysPrime exBound factorsExact dSmall blocksGood

theorem oldCofactor :
    WiderRankStripped.stripMany 64 rowData.lowerPrimes (WiderRankFastCutoff.fastFib rowData.lower) = C :=
  oldPair.1

theorem oldSmallGate : WiderResidualBatch.smallCoprime rowData :=
  Eq.mpr (congrArg (fun q : Nat => q.Coprime WiderRankFastCutoff.q1001) oldPair.1) oldPair.2

private theorem seqEq : ∀ n, WiderFrontRankCore.fibN n = Nat.fib n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [WiderFrontRankCore.fib_add_two,Nat.fib_add_two,seqEq n,seqEq (n+1)]

private theorem resEq (n Q : Nat) (hn : n < 2^15) :
    WiderFrontRankCore.resIter Q 15 n = WiderRankFastCutoff.fastFib n % Q := by
  rw [WiderFrontRankCore.resIter_eq _ _ _ hn,seqEq,WiderRankFastCutoff.fastFib_eq hn]

theorem cFactor : powers factors * C = WiderRankFastCutoff.fastFib {m} :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ((resEq {m} (powers factors) (by decide)).symm.trans dSmall))

theorem coprimeD : C.Coprime (powers factors) :=
  @quotientBlockSound {m} (powers factors) (powers factors) (by decide) (by decide +kernel)

"""
rows+=gate(f'eligibleLiteral : shortEligible {m} (powers factors) {H} = ranksExact')
rows+=f"""
theorem oldEligible : WiderRankFastCutoff.eligible rowData.lower 64 rowData.lowerPrimes = ranksExact :=
  Eq.trans (@exactEligibleBridge {m} 64 (powers factors) C {H} (keys factors)
    (by decide) (by decide) (by decide) coprimeD cFactor oldCofactor (by decide) (by decide +kernel))
    eligibleLiteral

"""
rows+=gate('oldGap : rowData.cheapGap')
rows+=gate('oldPrimes : WiderResidualBatch.primeLists rowData = true')
for key in ['exactTrialKeys','factorsExact','dSmall','allGood','blocksGood','oldPair','oldCofactor','oldSmallGate','cFactor','coprimeD','eligibleLiteral','oldEligible','oldGap','oldPrimes']:
    rows+='#print axioms '+key+'\n'
rows+='\nend WiderHardData14209V24\n'
text="""namespace WiderHardWheel14209V24
open WiderResidualData WiderModularStripGenericV4 WiderWheelSlices29204V11
open WiderRankAPWheel WiderRankCutoffWheel WiderHardData14209V24

def piece (a s h lo i : Nat) :=
  apWheelTree 30030 1001 104905 s a h (lo+2^h*i)

def test (a s h lo i : Nat) : Bool :=
  decide (smallBlock 14210 (powers factors) (piece a s h lo i))

def Claim (a s h lo l u : Nat) : Prop :=
  ∀ i, l ≤ i → i < u → smallBlock 14210 (powers factors) (piece a s h lo i)

theorem pack {a s h lo l k : Nat}
    (H : (List.range k).all (fun i => test a s h lo (l+i)) = true) :
    Claim a s h lo l (l+k) := by
  intro i hl hu
  have hi : i-l < k := by omega
  have T := (List.all_eq_true.mp H) (i-l) (List.mem_range.mpr hi)
  change test a s h lo (l+(i-l)) = true at T
  have e : l+(i-l)=i := Nat.add_sub_of_le hl
  rw [e] at T
  exact of_decide_eq_true T

theorem join {a s h lo l k u : Nat} (L : Claim a s h lo l k) (R : Claim a s h lo k u) :
    Claim a s h lo l u := by
  intro i hl hu
  by_cases hs : i < k
  · exact L i hl hs
  · exact R i (Nat.le_of_not_gt hs) hu

"""
checks=['pack','join']
d=['set_option maxRecDepth 60000 in','set_option maxHeartbeats 8000000 in']
ls=[rows,text]
def join(xs):
    if len(xs)==1:return xs[0]
    k=len(xs)//2
    return f'(join {join(xs[:k])} {join(xs[k:])})'
for i,v in enumerate(st):
    a,s,h,lo=[v[k] for k in ('a','s','depth','lo')]
    c=len(v['modularSlices']);parts=[];sfx=f'{a} {s} {h} {lo}'
    for j,h0 in enumerate(range(0,c,4)):
        k=min(4,c-h0);nm=f'checked{i}_{j}'
        ls+=d+[f'theorem {nm} : (List.range {k}).all (fun z => test {sfx} ({h0}+z)) = true := by',
                '  decide +kernel',f'#print axioms {nm}','',
                f'theorem part{i}_{j} : Claim {sfx} {h0} {h0+k} := @pack {sfx} {h0} {k} {nm}','']
        checks.append(nm);parts.append(f'part{i}_{j}')
    ls += [f'theorem stream{i} : Claim {sfx} 0 {c} := {join(parts)}',
           f'theorem original{i} : checkProgression C 30030 1001 104905 {a} {s} = true :=',
           f'  @exactOldProgressionBySlices 14210 (powers factors) 30030 1001 104905 {a} {s} {h} {c}',
           '    (by decide) (by decide) (by decide) (by decide)',
           f'    (fun z hz => stream{i} z (Nat.zero_le z) hz)',f'#print axioms original{i}','']
    checks.append(f'original{i}')
ls+=["theorem originalWheel : WiderResidualBatch.wheeled rowData = true := by",
     "  unfold WiderResidualBatch.wheeled WiderRankFastCutoff.checks",
     "  rw [oldEligible,oldCofactor]","  apply List.all_eq_true.mpr","  intro q hq",
     "  simp only [ranksExact,List.mem_cons,List.not_mem_nil,or_false] at hq",
     "  rcases hq with "+" | ".join(["rfl"]*len(ranks))]
for i in range(0,2*len(ranks),2):
    ls+=[f'  · exact Bool.and_eq_true_iff.mpr ⟨original{i},original{i+1}⟩']
ls+=['#print axioms originalWheel','',
     'theorem actualComparison : (Nat.fib 14209).totient ≠ (Nat.fib 14210).totient :=',
     '  WiderResidualBatch.certifiedRow rowData (by decide) (by decide) (by decide)',
     '    oldPrimes oldSmallGate originalWheel oldGap',
     '#print axioms actualComparison','#print axioms pack','#print axioms join','',
     'end WiderHardWheel14209V24','']
checks.extend(['originalWheel','actualComparison'])
src=('\n'.join(ls)).encode()
seg=DD/'WiderH2Segment13877.lean'
segment=seg.read_bytes()
manifest=json.loads(get('h2-cached-segments-v79/MANIFEST.json','f1eed047b9fcc4dd66dad522ab2e7478eaf06d804a2c92397d89118c34130d23'))
fixed=next(r for r in manifest['segments'] if r['range']==[13877,14388])
assert fixed['source']==[seg.name,len(segment),sha(segment)]
literal=re.search(r'⟨14209,104905,true,.*?⟩'.encode(),segment).group()
assert re.search(r'⟨14209,104905,true,.*?⟩'.encode(),src).group()==literal
route=get('h2-route-4501-31504-v1.bin','276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4')
assert route[14209-4501]>=66 and 14209 in sum(fixed['markerGroups'],[])
found=[]; active=None
for a in src.decode().splitlines():
    if a.startswith('namespace '):active=a.split()[1]
    elif a.startswith('#print axioms '):found.append(active+'.'+a.split()[2])
assert len(found)==len(set(found))==len(checks)+14+(len(dat)+1)//2
assert src.count(b'\nimport ')==0 and src.startswith(b'import WiderWheelEligible29204V13\n')
assert max(p[3] for t in st for p in t['modularSlices'])<2048
out=DD/'WiderHard14209V24.lean'
out.open('xb').write(src)
z=dict(scope='Exact numerical preparation plus unchanged typed original n14209 row candidate. No Lean, stock, or case credit yet.',
   caseIndex=n,lowerIndex=m,cutoff=B,direction='forward',gapExponent=dd,primeLengths=[len(L),len(U)],
   primeExponentPairs=es,divisorBits=D.bit_length(),fullFibBits=right.bit_length(),cofactorBits=C.bit_length(),
   threshold=H,eligibleRankOrder=ranks,modularSmalls=len(dat),smallModulusBits=max(r[1] for r in dat),
   coprimeDivisorBlock=dc,smallBlockAudit=dat,originalStreamTotals={'rawCells':sum(s['cells'] for s in st),
   'admissibleCells':sum(s['admissible'] for s in st),'slices':sum(len(s['modularSlices']) for s in st)},
   originalStreams=st,maxWheelModulusBits=max(q[3] for s in st for q in s['modularSlices']),
   hardMarkerSource=[seg.name,len(segment),sha(segment)],source=[out.name,len(src),sha(src)],
   exactOldRowLiteralSHA=sha(literal),expectedAudits=sorted(found),positiveGapMargin=rg-lg,verifiedCasesAdded=0)
print(json.dumps(z,sort_keys=True,indent=2))
