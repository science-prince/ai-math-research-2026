from fractions import Fraction as F
from itertools import product, combinations
from math import prod
import random

def run(d,k,seed,style,triangle_only=False):
    Q=8
    r=random.Random(seed)
    A=list(range(4))
    many=list(range(2*d))
    sites=r.sample(A,k)
    branches={}
    n=4
    for i in sites:
        nstep=2 if triangle_only else 1+(r.randrange(2))
        branches[i]=list(range(n,n+nstep))
        n+=nstep
    edges={}
    cap={(i,u):d*Q for i in range(n) for u in many}
    def key(i,u,j,v):
        return (i,u,j,v) if i<j else (j,v,i,u)
    def arm(arms,limit=None,unit=False):
        pairs=[(i,u,j,v) for i,j in arms for u in many for v in many]
        r.shuffle(pairs)
        if limit is not None:
            pairs=pairs[:limit]
        for i,u,j,v in pairs:
            a=min(cap[i,u],cap[j,v],Q)
            if a:
                b=a if unit else r.randrange(a+1)
                if b:
                    edges[key(i,u,j,v)]=b
                    cap[i,u]-=b
                    cap[j,v]-=b
    core=list(combinations(A,2))
    outside=[(i,j) for a,b in branches.items() for i,j in combinations([a]+b,2)]
    if style==0: arm(outside); arm(core)
    elif style==1: arm(core,unit=True); arm(outside)
    elif style==2: arm(core,limit=max(1,d*d)); arm(outside)
    else: arm(core); arm(outside)
    def edge(i,u,j,v):
        return edges.get(key(i,u,j,v),0)
    def normalized_local(inds,assign):
        return prod(Q-edge(i,u,j,v) for (i,u),(j,v) in combinations(zip(inds,assign),2))
    qroots={}
    spend={}
    msg={}
    for i in A:
        inds=[j for j in A if j!=i]
        for u in many:
            ts=[F(sum(edge(i,u,j,v) for v in many),d*Q) for j in inds]
            s=sum(ts)
            spend[i,u]=s
            if i in sites:
                B=branches[i]
                num=sum(normalized_local([i]+B,(u,)+b) for b in product(many,repeat=len(B)))
                msg[i,u]=F(num,d**len(B)*Q**((len(B)+1)*len(B)//2))
                t=F(sum(edge(i,u,j,v) for j in B for v in many),d*Q)
                assert s+t<=1 and msg[i,u]>=F(3,4)*(2-t)>=F(3,4)*(1+s)
            else:
                msg[i,u]=F(1)
    den=Q**6
    total=0
    joint=F(0)
    sum_weights={i:0 for i in A}
    root_counts={(i,u):0 for i in A for u in many}
    for cc in product(many,repeat=4):
        weight=normalized_local(A,cc)
        total+=weight
        joint+=weight*prod(msg[i,u] for i,u in zip(A,cc))
        for i,u in zip(A,cc):
            root_counts[i,u]+=weight
            sum_weights[i]+=weight*spend[i,u]
    for (i,u),raw in root_counts.items():
        s=spend[i,u]
        ts=[F(sum(edge(i,u,j,v) for v in many),d*Q) for j in A if j!=i]
        assert F(raw,d**3*den)>=2-2*s+s*s/2-prod(ts)>=F(25,54)
    C=F(total,d**4*den)
    ms={i:sum(spend[i,u] for u in many)/(2*d) for i in A}
    M=sum(ms[i] for i in sites)
    e=1-sum(ms.values())/4
    assert C>=max(2+10*e-8*e*e,16*e)
    for i in A:
        assert F(sum_weights[i],d**4*den)>=F(25,27)*ms[i]
    joint/=d**4*den
    lower=(F(3,4)**k)*(C+F(25,27)*M)
    if k==4:
        lower=max(lower,(F(3,4)**4)*F(50,27)*M)
    assert joint>=lower>= (F(2) if k==0 else F(4125,2048))
    if triangle_only:
        assert n==6
        brute=sum(normalized_local(list(range(n)),vv) for vv in product(many,repeat=n))
        assert joint==F(brute,d**n*Q**(n*(n-1)//2))
        assert joint>=F(131,54)
    quotient={tuple(sorted((i,j))) for i,u,j,v in edges}
    genuine=len(quotient.intersection(core))==6
    return joint,genuine

r=random.Random(0xD6A4)
mins={}
complete=0
trials=0
for d,k,style,rep in product((1,2,3),range(5),range(4),range(5)):
    val,genuine=run(d,k,r.getrandbits(64),style)
    trials+=1
    complete+=genuine
    mins[k]=min(mins.get(k,val),val)
whole=[]
for d,style,rep in product((1,2),range(4),range(5)):
    whole.append(run(d,1,r.getrandbits(64),style,True)[0])
print(f"{trials} exact weighted instances, {complete} with K4 quotient, {len(whole)} separate six-part brute cross-checks")
print("minimum normalized value by marks: "+str({k:str(v) for k,v in mins.items()}))
print("six-part minimum: "+str(min(whole)))
