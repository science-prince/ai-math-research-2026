"""Exact finite optimum over the previously certified unsigned progression spans."""
from hashlib import sha256
from pathlib import Path
from math import prod,gcd
from fractions import Fraction as F
import json,resource,os,sys
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(180*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(8,8))
sys.set_int_max_str_digits(200000)
D=Path(__file__).resolve().parent; P=D.parent
H=lambda z:sha256(z).hexdigest()
def read(p,h):
    b=p.read_bytes()
    assert not p.is_symlink() and H(b)==h,p
    return json.loads(b)
Jsha='990f82528c17f92c4a64d21a41e5de73eaf88c459e3492281695d9af9c306afd'
Vsha='d607b8c710bb7fa73ca2e8b3f671f525648e6c30ee62344fc1514629024b9007'
J=read(P/'h2-n23869-global-unsigned-v1/UNSIGNED-GLOBAL-GCD.actual.json',Jsha)
V=read(P/'h2-n23869-stripped-raw-ap-v2/STRIPPED-RAW-AP-V2.actual.json',Vsha)
assert V['inputSHA256']==Jsha and V['wholeProductGCD']==1 and V['rawExpandedSlots']==19594
Q=int(V['strippedQuotient']); G=V['lowerPowers']; U=J['knownUpper']; L=J['knownLower']; Z=10**6
assert list(map(lambda t:t[0],G))==L
w=lambda S:prod(F(p-1,p) for p in S)
def shN(n):return H(n.to_bytes(max(1,(n.bit_length()+7)//8),'big'))
ratio=F(1000000,1618033)*w(U)/w(L)
lossCap=((1-ratio)*Z).__floor__(); target=lossCap-100
assert (lossCap,target)==(2709,2609)
N=[]; witness=[]
for x in J['rankGroups']:
    r,C,B=x['rank'],x['boundary'],int(x['budget']); T=0 if C<=1002 else C//r+1; tab={}
    for t in range(T+1):
        c=r*t-1 if t else 1002
        if t and c<=1002:continue
        k=(B.bit_length()-1)//(c.bit_length()-1)
        while c**k>B:k-=1
        while c**(k+1)<=B:k+=1
        assert c**k<=B<c**(k+1)
        v=(Z*k+c-1)//c
        assert (v-1)*c < Z*k <= v*c
        if v>lossCap:continue
        if v not in tab or t<tab[v][0]:tab[v]=(t,c,k)
    frontier=[]; best=10**9
    for v,(t,c,k) in sorted(tab.items()):
        if t<best:frontier.append((v,t,c,k));best=t
    assert frontier
    N.append((r,C,T,frontier))
    witness.append([r,len(frontier),H(json.dumps(frontier,separators=(',',':')).encode())])
# Every allowed cutoff is bounded above by 1002 or r*t-1 for its stored phase length.
# Product cap count and rounded Euler loss are monotone for cuts with identical t.
# Integer loss DP prunes only a dominated option with >=cost and >=loss.
dp={0:(0,())}; frontierReceipts=[]
for i,(r,C,T,frontier) in enumerate(N):
    nu={}
    for u,(cost,prefix) in dp.items():
        for v,t,c,k in frontier:
            loss=u+v
            if loss>lossCap:break
            slots=cost+t
            if loss not in nu or slots<nu[loss][0]:nu[loss]=(slots,prefix+((r,t,c,k,v),))
    best=10**9;dp={}
    for loss,(slots,vec) in sorted(nu.items()):
        if slots<best:dp[loss]=(slots,vec);best=slots
    assert dp
    frontierReceipts.append([r,len(dp),H(json.dumps([(u,s) for u,(s,_) in dp.items()],separators=(',',':')).encode())])
size,loss,choice=min((v,u,p) for u,(v,p) in dp.items() if u<=target)
assert (2*size,loss,max(t for _,t,_,_,_ in choice))==(5884,2609,219)
assert all(v>=size for u,(v,_) in dp.items() if u<=target)
minStrict=min((v,u) for u,(v,_) in dp.items() if u<=lossCap)
assert minStrict[0]*2==5660
raw_old={(x['rank'],x['phase']):x for x in V['phases']}; ph=[]; full=1; A=[]; lenTotal=0
for i,((r,t,c,k,u),x) in enumerate(zip(choice,J['rankGroups'])):
    rr=dict(x); rr.update(boundary=c,maxResidualPrimeCount=k,roundedLoss=u,phaseWidth=t,
       originalCutoff=x['boundary'])
    A.append(rr)
    B=int(x['budget']);assert r==x['rank'] and c**k<=B<c**(k+1) and k*Z<=u*c
    if t==0:
        assert c==1002 and k==0
        continue
    assert c>1002 and c//r+1==t
    for sign,a in enumerate((1,r-1)):
        old=raw_old[r,sign]
        assert old['anchor']==a and t<=old['length']
        pts=[a+r*j for j in range(t)]
        p1=prod(pts); assert p1>1 and gcd(Q,p1)==1
        inv=pow(Q,-1,p1);assert 0<inv<p1 and Q*inv%p1==1
        full*=p1;lenTotal+=t
        ph.append(dict(rank=r,boundary=c,phase=sign,anchor=a,length=t,productSHA256=shN(p1),
            chunks=[dict(lo=0,width=t,inv=str(inv),productSHA256=shN(p1))]))
assert len(ph)==40 and lenTotal==5884 and gcd(Q,full)==1
low=F(Z-loss,Z)*w(L); up=F(1000000,1618033)*w(U); delta=low-up; rel=low/up-1
assert delta>0 and rel>F(1,10000)
v=dict(scope='Finite exact rounded-family optimum and independent arithmetic, no verified Lean or official verdict.',
  priorDataSHA=Jsha,priorExpandedSHA=Vsha,lowerPowers=G,knownUpper=U,strippedQuotient=str(Q),strippedQuotientSHA256=shN(Q),
  rankGroups=A,phases=ph,oldSlots=V['rawExpandedSlots'],newSlots=lenTotal,maxPhaseWidth=219,chunkCount=len(ph),newProductBits=full.bit_length(),
  newProductSHA256=shN(full),newProductGCD=gcd(Q,full),scale=Z,targetLoss=target,actualLoss=loss,uncushionedOptimalSlots=minStrict[0]*2,
  exactAbsoluteGapSHA256=[shN(delta.numerator),shN(delta.denominator)],
  exactRelativeGapSHA256=[shN(rel.numerator),shN(rel.denominator)],relativeGapApprox=float(rel),
  independentSearchOptionFrontiers=witness,globalParetoDPFrontiers=frontierReceipts)
print(json.dumps(v,indent=2,sort_keys=True))
