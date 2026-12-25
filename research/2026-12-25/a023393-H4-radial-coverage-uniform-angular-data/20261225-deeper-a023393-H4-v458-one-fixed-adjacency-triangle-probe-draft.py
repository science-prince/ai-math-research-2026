import base64,gzip,hashlib,itertools,json,math,resource,sys
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,100*1024**2))
J=json.load(sys.stdin)
raw=gzip.decompress(base64.b64decode(J["raw"]))
assert hashlib.sha256(raw).hexdigest()=="6a0dabe11b52301fabbc6403c7bb421c4e612c2f47efe414fb664f2e6f0b4ed9"
W=J["boxes"]
assert hashlib.sha256(W.encode()).hexdigest()=="b035d9324c5858b5c35e32a33b9d86332a40807a3829d03439eb48fd0061c65f"
boxes=json.loads(W)["boxes"]
X=json.loads(raw)
S=[]
for p in itertools.permutations(range(2,6)):
    h=p.index(5)
    if p.index(2)>h:continue
    for s in itertools.combinations(range(6),4):
        if any(s[j+2]-s[j]==2 for j in range(2)):continue
        if any(abs(s[j]-s[h])==1 for j in range(4) if j!=h):continue
        S.append(((6,)+p,(0,)+s))
assert len(S)==18
D=10**15
cache={}
def tick(a,b):
    a,b=sorted((a,b))
    if (a,b) in cache:return cache[a,b]
    lo,hi=0,500001
    if (b-a)**2<=4000000:
        while lo+1<hi:
            k=(lo+hi)//2
            y=k*3141592654
            if 360*D**6*(b-a)**2+360*D**4*y**2*a*b+y**6*a*b<=360*D**6*4000000+30*D**2*y**4*a*b:lo=k
            else:hi=k
    cache[a,b]=lo
    return lo
def flat(L,H,a,b):
    a,b=sorted((a,b));u=H[b]
    return min(tick(L[a],u),tick(min(H[a],u),u))
def stable(L,H,a,b):
    return abs(L[a]-H[b])<=2000 and abs(H[a]-L[b])<=2000
def at(L,H,Z,a,b):
    if not stable(L,H,a,b):return flat(L,H,a,b)
    x,y=Z[a],Z[b]
    return 500000 if x*x+y*y<=4000000 else tick(x,y)
cuts=[];fails=[]
metric=dict(tags=0,passes=0,flat_passes=0,corner_samples=0,leaves=0,min_value=10**9)
def visit(node):
    if node[0]=="split":
        visit(node[3]);visit(node[4]);return
    assert node[0]=="all"
    leaf=metric["leaves"]
    metric["leaves"]+=1
    L,H=boxes[leaf]
    for i,case in enumerate(node[1]):
        if case[0]!="adj":continue
        metric["tags"]+=1
        b,s=S[i]
        adj=[(k,k+1) for k in range(1,4) if s[k+1]==s[k]+1]
        assert len(adj)==1
        u,v=adj[0]
        a,c=b[u],b[v]
        rec=[(6,7),(6,7),(a,7),(c,7),(a,c)]
        # Fixed cycle: marked anchor -> first of the adjacent slots
        # -> second adjacent slot -> marked anchor. No cycle search.
        constant=(s[u]+5-s[v])*127850-1000000
        assert constant==-488600
        F=constant+sum(flat(L,H,j,k) for j,k in rec)
        if F>0:metric["flat_passes"]+=1
        active=sorted({i for j,k in rec if stable(L,H,j,k) for i in (j,k) if L[i]!=H[i]})
        vals=[]
        for w in itertools.product((0,1),repeat=len(active)):
            z=L[:]
            for j,k in zip(active,w):
                if k:z[j]=H[j]
            vals.append(constant+sum(at(L,H,z,j,k) for j,k in rec))
        score=min(vals)
        metric["corner_samples"]+=len(vals)
        metric["min_value"]=min(metric["min_value"],score)
        if score>0:
            metric["passes"]+=1
            # Three vertices 0,u,v, selector 1 chooses the anchor
            # bracket at both anchored ends, selector 0 direct.
            code=64**3+(8*v+1)*64**2+8*u*64+1
            cuts.append([leaf,i,code,F,score])
        else:fails.append([leaf,i,a,c,F,score])
visit(X["tree"])
assert metric["tags"]==1644 and metric["leaves"]==168
tab=[(a,b,k) for (a,b),k in sorted(cache.items()) if k>0]
out=dict(metrics=metric,cuts=cuts,failures=fails,positive_trig_rows=tab,all_queries=len(cache))
print(json.dumps(out,separators=(',',':')))
