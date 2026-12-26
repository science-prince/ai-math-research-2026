import functools,hashlib,itertools,json,math,resource,sys
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,100*1024**2))
endpoints=set()
D=10**15
P=3141592654
C=10**6
@functools.cache
def tick(a,b):
    if a>b: return tick(b,a)
    endpoints.add((a,b))
    if b-a>=2000: return 0
    q=(a*a+b*b-4000000)*720*D**6
    lo,hi=0,C
    while lo+1<hi:
        m=(lo+hi)//2
        y=(P*m)**2
        if 2*a*b*(720*D**6-360*D**4*y+30*D**2*y*y-y*y*y)>=q: lo=m
        else: hi=m
    return lo
def weights(L,H):
    W={}
    for i,j in itertools.combinations(range(7),2):
        W[i,j]=W[j,i]=min(tick(L[i],H[j]),tick(min(H[i],H[j]),H[j]))
    return W
def longest(word,W):
    score=-1
    path=None
    for i,a in enumerate(word):
        R=[None]*(len(word)-i)
        R[0]=(0,[a])
        for k,b in enumerate(word[i+1:],1):
            optimal=max((R[t][0]+W[word[i+t],b],R[t][1]+[b]) for t in range(k))
            R[k]=optimal
            val=optimal[0]+W[b,a]
            if val>score:
                score=val;path=optimal[1]
    return score,path
gaps=((0,2),(0,3),(1,0),(1,3),(1,4),(2,0),(2,4),(3,0),(3,1),(3,4),(4,1),(4,2))
labels=[]
for p in itertools.permutations(range(2,6)):
    j=p.index(5)
    if p.index(2)>j: continue
    for s in itertools.combinations(range(6),4):
        if any(s[i+2]-s[i]==2 for i in range(2)):continue
        if any(abs(s[k]-s[j])==1 for k in range(4) if k!=j):continue
        labels.append((6,*p))
words={}
for shape in set(labels):
    for p in itertools.product(range(5),repeat=2):
        if p in gaps: continue
        for rank in ([0,1],[1,0]) if p[0]==p[1] else ([0,1],):
            word=tuple(v for i,b in enumerate(shape)
                for v in ((b,)+tuple(a for a in rank if p[a]==i)))
            words[word]=(shape,p,rank)
assert len(labels)==18 and len(words)==216
def normalize(L,H):
    L=list(L);H=list(H)
    for i in range(6): L[i+1]=max(L[i+1],L[i])
    for i in range(5,-1,-1): H[i]=min(H[i],H[i+1])
    L[0]=max(L[0],math.isqrt(max(0,4000000-H[1]**2)))
    L[1]=max(L[1],math.isqrt(max(0,4000000-H[0]**2)),L[0])
    if any(a>b for a,b in zip(L,H)): return None
    return L,H
bands=[
 ([1000,1414,2193,2635,2828,3113,3740],[1960,1960,3034,3107,3195,3195,3785]),
 ([1000,1414,2193,2635,2828,3113,3785],[1960,1960,3031,3090,3183,3183,3793]),
 ([1000,1414,2193,2635,2828,3113,3793],[1960,1960,3030,3087,3181,3181,3796]),
]
import base64,gzip
summary=[]
outfile=[]
for L,H in bands:
    z0=normalize(L,H)
    assert z0==(L,H)
    mid=1480
    LH=H[:];LH[0]=mid
    RL=L[:];RL[0]=mid
    r0,r1=normalize(L,LH),normalize(RL,H)
    assert r0==(L,LH)
    assert r1==(RL[:1]+[1480]+RL[2:],H)
    def check(z,left):
        w=weights(*z);out=[];rest=[]
        for q in left:
            v,path=longest(q,w)
            if v>C:out.append([q,path,v-C])
            else:rest.append(q)
        return out,rest
    base,rest=check(z0,sorted(words))
    left,rL=check(r0,rest);right,rR=check(r1,rest)
    assert not rL and not rR
    counts=[len(base),len(left),len(right)]
    margin=min(t[2] for Ls in (base,left,right) for t in Ls)
    summary.append([L[6],counts,margin])
    outfile.append(dict(root=[*z0,base],left=[*r0,left],right=[*r1,right],split=mid))
assert summary==[[3740,[211,5,5],2839],[3785,[212,4,4],6258],[3793,[212,4,4],7086]]
queries=sorted((a,b,tick(a,b)) for (a,b) in endpoints)
raw=json.dumps(dict(bands=outfile,query_rows=queries),separators=(',',':')).encode()
frozen=json.loads(raw)
query={(i,j):k for i,j,k in frozen['query_rows']}
assert len(query)==96
# Independent check of integer sextic lower trigonometric inputs.
for (a,b),k in query.items():
    if k==0:continue
    y=k*P
    assert 0<a<=b and 0<k<=1000000
    assert (360*D**6*(b-a)**2+360*D**4*y**2*a*b+y**6*a*b
        <= 360*D**6*4000000+30*D**2*y**4*a*b)
verified=0
for f in frozen['bands']:
    R=set(words)
    verified_sets=[]
    for tag in ('root','left','right'):
        L,H,proof=f[tag]
        have=set()
        for x,Q,g in proof:
            x=tuple(x)
            assert x in R and x not in have and len(Q)>=2
            j=-1
            for q in Q:
                j=x.index(q,j+1)
            tot=0
            for a,b in zip(Q,Q[1:]+Q[:1]):
                i,j=sorted((a,b))
                p0=tuple(sorted((L[i],H[j])))
                p1=tuple(sorted((min(H[i],H[j]),H[j])))
                tot+=min(query[p0],query[p1])
            assert tot==1000000+g and g>0
            have.add(x);verified+=1
        verified_sets.append(have)
    head,l,r=verified_sets
    assert R==head|l==head|r
assert verified==661
print(json.dumps(dict(summary=summary,verified_records=verified,raw_bytes=len(raw),raw_sha256=hashlib.sha256(raw).hexdigest(),b64=base64.b64encode(gzip.compress(raw,mtime=0)).decode()),separators=(',',':')))
