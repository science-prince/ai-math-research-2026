"""Exact count-based alternative proof search and independent replay for 12 frozen heavy rows."""
from math import gcd,isqrt,prod,lcm
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
from heapq import heapify,heappop,heappush
import json,os,resource
os.nice(19);os.sched_setaffinity(0,{max(os.sched_getaffinity(0))})
resource.setrlimit(resource.RLIMIT_AS,(160*2**20,)*2)
resource.setrlimit(resource.RLIMIT_CPU,(20,20))
P=Path(__file__).resolve().parent
def sh(z):return sha256(z).hexdigest()
def hn(x):return sh(x.to_bytes(max(1,(x.bit_length()+7)//8),'big'))
tab=(P/'h2-adaptive-minimum-cutoff-exact.table.json').read_bytes()
rt=(P/'h2-route-4501-31504-v1.bin').read_bytes()
assert sh(tab)=='e968dd4151ce69a0480a7fd4c69d2f7e5c6136473b8e3a5f957d77747f028e37'
assert sh(rt)=='276313c912520957919b71ad0a046fbbce4ff41e18979c644eaaa938a99bffe4'
v3=(P/'h2-7840-plus-complement-official-v1/candidate-v3-four-way/STATIC-MANIFEST.json').read_bytes()
m3=json.loads(v3)
assert m3['rowTableSHA256']==sh(tab) and m3['routeSHA256']==sh(rt)
selected=dict(sum([p['heaviestResidualRows'] for p in m3['intervalWorkProxies'][2:]],[]))
assert selected=={23869:11575,20929:4828,22868:3684,21305:3528,21163:3066,19550:2897,
                  29204:20982,29347:5365,29749:4521,26389:4260,30845:3542,28909:2725}
data={r[0]:r for r in json.loads(tab) if r[0] in selected}
F=[0,1]
while len(F)<=max(data)+1:F.append(F[-1]+F[-2])
def isprime(q):return q>=2 and all(q%p!=0 for p in range(2,isqrt(q)+1))
small=[p for p in range(2,1002) if isprime(p)]; wheel=prod(small)
assert len(small)==168
def dv(m):return sorted({x for a in range(1,isqrt(m)+1) if m%a==0 for x in (a,m//a)})
def wt(p):return Fraction(p-1,p)
def strip(x,sk):
    assert x>0
    D={}
    for p in sk:
        while x%p==0:x//=p;D[p]=D.get(p,0)+1
    return x,D
def ap(m,r,mode=False):
    if mode=='refined' and r%4==2:
        assert m==r
        return r,(1,)
    if mode=='refined' and r%4==0:
        assert m==r
        return 2*r,(1,r-1)
    d=(4 if m%2 else 2 if r%2 else 1)*r
    return d,(1,2*r-1 if m%2 else d-1)
def sign_ok(q,i,signed):
    return (not signed) or q%5 in ((1,4) if i==0 else (2,3))
def merged(r,L,signed):
    step,A=ap(r,r,signed)
    H=[(a+step*max(0,(1001-a)//step+1),i) for i,a in enumerate(A)]
    heapify(H);prev=0
    while H:
        q,i=heappop(H);heappush(H,(q+step,i))
        if q>prev and q not in L and gcd(q,wheel)==1 and sign_ok(q,i,signed):
            prev=q;yield q
def leastbudget(r,L):
    ds=dv(r)
    Z=lcm(*(F[t] for t in ds if t<r))
    assert Z==lcm(*(F[r//p] for p in ds if isprime(p))) and F[r]%Z==0
    B,D=strip(F[r]//Z,sorted(set(small)|L))
    assert Z*B*prod(p**v for p,v in D.items())==F[r]
    return B,Z,D
def oldCount(m,cut,rs):
    total=0
    for r in rs:
        step,A=ap(m,r)
        for a in A:
            u=max(0,(1001-a)//step+1);v=max(0,(cut-a)//step+1)
            total+=sum(gcd(a+step*j,30030)==1 for j in range(u,v))
    return total
def eval_r(r,B,L,signed,K):
    O={k:[1,1,0,0,0] for k in K}
    for j,q in enumerate(merged(r,L,signed),1):
        h=B%q if j<=K[-1] else None
        for k,t in O.items():
            if t[2]:continue
            if j<=k:
                t[3]+=1
                if h:continue
            if t[1]*q>B:t[2]=q
            else:t[0]*=q-1;t[1]*=q;t[4]+=1
        if all(t[2] for t in O.values()):break
    return {k:(Fraction(x,y),c,probe,n) for k,(x,y,c,probe,n) in O.items()}
def audit_hist(n,Bs,L,sg,choice,result):
    """Reproduce the prefix plus excluded terms by direct AP indexing, not the search merge."""
    J={}
    out=Fraction(1);naps=0
    for r,B in Bs.items():
        rchoice=choice[r]; factor,maxq,probes,count=result[r]
        step,aa=ap(r,r,sg)
        raw=[]
        for i,a in enumerate(aa):
            for j in range(max(0,(1001-a)//step+1),(maxq-a)//step+1):
                q=a+j*step
                if q not in L and all(q%p for p in small) and sign_ok(q,i,sg):
                    raw.append(q)
        Q=sorted(set(raw))
        assert Q and Q[-1]==maxq and probes==min(len(Q),rchoice)
        good=[q for i,q in enumerate(Q,1) if i>rchoice or B%q==0]
        assert good and good[-1]==maxq
        pre=good[:-1]; pr=prod(pre)
        z=prod(wt(p) for p in pre)
        assert len(pre)==count and pr<=B<pr*maxq and z==factor
        out*=z;naps+=probes
        J[r]=dict(testLimit=rchoice,probes=probes,primitiveBudgetSHA256=hn(B),
                  candidateBoundary=maxq,coveredCandidateCount=len(Q),prefixCount=count,
                  prefixProductSHA256=hn(pr),testedActualDivisors=[q for q in Q[:rchoice] if B%q==0])
    return out,naps,J
def numeric(g):
    assert g>0
    return dict(exactPositive=True,displayOnlyMargin=float(g),positiveMarginNumeratorSHA256=hn(g.numerator),
                marginDenominatorSHA256=hn(g.denominator))
def greedy(U,E):
    keys=list(E);K={r:0 for r in keys}
    cur=prod(E[r][0][0] for r in keys)
    while cur<=U:
        opts=[]
        for r in keys:
            old,_,x,_=E[r][K[r]]
            for j,(t,_,y,_) in E[r].items():
                if j>K[r] and t>old:
                    assert y>x
                    opts.append(((t/old-1)/(y-x),-r,-j,t/old))
        assert opts
        _,r,j,a=max(opts);K[-r]=-j;cur*=a
    for r in sorted(keys,key=lambda r:(-K[r],r)):
        base=cur/E[r][K[r]][0]
        for j in range(K[r]):
            if base*E[r][j][0]>U:
                K[r]=j;cur=base*E[r][j][0];break
    assert cur==prod(E[r][K[r]][0] for r in keys)
    return K,cur
G=[0,2,4,8,16,24,32,64,128]
out=[]
for n,rec in sorted(data.items(),key=lambda z:(-selected[z[0]],z[0])):
    _,cut,m,lower,upper,rs=rec;o=2*n+1-m
    assert rt[n-4501]==255 and oldCount(m,cut,rs)==selected[n]
    L=set(lower)|{p for p in small if not F[m]%p}
    U=set(upper)|{p for p in small if not F[o]%p}
    assert all(isprime(p) and F[m]%p==0 for p in L) and all(isprime(p) and F[o]%p==0 for p in U)
    assert not L&U
    a,b=(1000000,1618033) if m==n+1 else (1618034,1000000)
    assert b*F[o]<=a*F[m]
    ub=Fraction(a,b)*prod(wt(p) for p in sorted(U))/prod(wt(p) for p in sorted(L))
    Bs={r:z for r in dv(m) if (z:=leastbudget(r,L)[0])>1001}
    ans={}
    for name,signed in [('unsigned',False),('signed',True),('refined','refined')]:
        E={r:eval_r(r,B,L,signed,G) for r,B in Bs.items()}
        win=[k for k in G if prod(x[k][0] for x in E.values())>ub]
        assert win
        k=win[0]
        x,num,C=audit_hist(n,Bs,L,signed,{r:k for r in E},{r:E[r][k] for r in E})
        assert x==prod(v[k][0] for v in E.values())
        ans[name]=dict(numeric(x-ub),uniformK=k,probes=num,rankEvidence=C)
        if n==23869:
            H={r:eval_r(r,B,L,signed,list(range(65))) for r,B in Bs.items()}
            points,value=greedy(ub,H)
            ga,gcount,gaudit=audit_hist(n,Bs,L,signed,points,{r:H[r][k] for r,k in points.items()})
            assert ga==value and gcount<=num
            ans[name]['adaptiveLargestUnverified']=dict(numeric(ga-ub),probeLimits=points,probes=gcount,rankEvidence=gaudit)
    out.append(dict(n=n,originalCutoff=cut,oldAdmittedProbes=selected[n],lowerIndex=m,upperIndex=o,
                    exactKnownLower=sorted(L),exactKnownUpper=sorted(U),testedRanks=len(Bs),alternative=ans))
summ=dict(rows=len(out),originalAdmitted=sum(x['oldAdmittedProbes'] for x in out),
          uniformUnsignedEarly=sum(x['alternative']['unsigned']['probes'] for x in out),
          uniformSignedEarly=sum(x['alternative']['signed']['probes'] for x in out),
          uniformRefinedEarly=sum(x['alternative']['refined']['probes'] for x in out))
assert {k:v for k,v in summ.items() if k!='uniformRefinedEarly'}==dict(rows=12,originalAdmitted=70973,
    uniformUnsignedEarly=4746,uniformSignedEarly=2058)
assert all(x['alternative']['refined']['probes']<=x['alternative']['signed']['probes'] for x in out)
assert summ['uniformRefinedEarly'] < summ['uniformSignedEarly']
print(json.dumps(dict(scope='Numerical exact alternative only, not Lean or stock; counts are not timing.',
    exactOriginalRouteSHA=sh(rt),exactTableSHA=sh(tab),exactV3WorkPlanSHA=sh(v3),summary=summ,rows=out),indent=2,sort_keys=True))
