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
n,B,m,L,U,prior=next(z for z in json.loads(T) if z[0]==11570)
assert m==11571 and B==751805 and prior==[87,133,203,551] and B%4==1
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
lg=(B+4*cap)*(10**6*X)**4;rg=B*(1618033*Y)**4;assert lg<rg
st=[]
for r in ranks:
    step=4*r
    for a in (1,2*r-1):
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
assert sum(s['admissible'] for s in st)==4838 and sum(s['cells'] for s in st)==9669
# Copy only the exactly verified trial-division proof idiom, without row-specific data.
vs=V9.decode()
trial=vs[vs.index('private def tdLoop'):vs.index('set_option maxRecDepth 60000 in\nset_option maxHeartbeats 8000000 in\ntheorem exactTrialKeys')]
cs=CORE.decode();i=cs.index('private def tdLoop',cs.index('namespace WiderOneResidual'));j=cs.index('private def quickList',i)
assert trial.rstrip()==cs[i:j].rstrip()
rows=f"""import WiderWheelEligible29204V13

namespace WiderHardData11570V19
open WiderResidualData WiderModularStripGenericV4 WiderModularData29204V7
open WiderWheelSlices29204V11 WiderWheelEligible29204V13

def factors : Exponents := [{','.join('(%d,%d)' % tuple(z) for z in es)}]
def r11570 : Row := ⟨11570,{B},true,{L},{U}⟩
abbrev C : Nat := WiderRankFastCutoff.fastFib {m} / powers factors
def ranks11570 : List Nat := {ranks}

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
  rw [List.all_append,h,g]
  rfl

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

theorem oldPair : WiderRankStripped.stripMany 64 r11570.lowerPrimes (WiderRankFastCutoff.fastFib r11570.lower) = C ∧
    C.Coprime WiderRankFastCutoff.q1001 :=
  @directWithoutUnsplitResidue {m} 64 WiderRankFastCutoff.q1001 factors blocks
    (by decide) (by decide) (by decide) keysPrime exBound factorsExact dSmall blocksGood

theorem oldCofactor :
    WiderRankStripped.stripMany 64 r11570.lowerPrimes (WiderRankFastCutoff.fastFib r11570.lower) = C :=
  oldPair.1

theorem oldSmallGate : WiderResidualBatch.smallCoprime r11570 :=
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
rows+=gate(f'eligibleLiteral : shortEligible {m} (powers factors) {H} = ranks11570')
rows+=f"""
theorem oldEligible : WiderRankFastCutoff.eligible r11570.lower 64 r11570.lowerPrimes = ranks11570 :=
  Eq.trans (@exactEligibleBridge {m} 64 (powers factors) C {H} (keys factors)
    (by decide) (by decide) (by decide) coprimeD cFactor oldCofactor (by decide) (by decide +kernel))
    eligibleLiteral

"""
rows+=gate('oldGap : r11570.cheapGap')
rows+=gate('oldPrimes : WiderResidualBatch.primeLists r11570 = true')
for key in ['exactTrialKeys','factorsExact','dSmall','allGood','blocksGood','oldPair','oldCofactor','oldSmallGate','cFactor','coprimeD','eligibleLiteral','oldEligible','oldGap','oldPrimes']:
    rows+='#print axioms '+key+'\n'
rows+='\nend WiderHardData11570V19\n'
out1=DD/'WiderHardData11570V19.lean'
src=rows.encode()
assert not out1.exists()
out1.open('xb').write(src)
p=dict(scope='Exact independent arithmetic and staged prerequisite source only; no Lean validation or stock decision.',
    caseIndex=n,lowerIndex=m,cutoff=B,primeLengths=[len(L),len(U)],primeExponentPairs=es,
    divisorBits=D.bit_length(),fullFibBits=right.bit_length(),cofactorBits=C.bit_length(),threshold=H,eligibleRankOrder=ranks,
    modularSmalls=len(dat),smallModulusBits=max(r[1] for r in dat),coprimeDivisorBlock=dc,smallBlockAudit=dat,
    originalStreamTotals={'rawCells':sum(s['cells'] for s in st),'admissibleCells':sum(s['admissible'] for s in st),'slices':sum(len(s['modularSlices']) for s in st)},
    originalStreams=st,maxWheelModulusBits=max(q[3] for s in st for q in s['modularSlices']),
    source=[out1.name,len(src),sha(src)],regressionRoute='original hard input; no new local case',positiveGapMargin=rg-lg)
print(json.dumps(p,sort_keys=True,indent=2))
