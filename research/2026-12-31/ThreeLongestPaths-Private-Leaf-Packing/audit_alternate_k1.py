import itertools as it, random, math, time

def solve(P):
    G={}
    for i,(a,b) in enumerate(z for row in P for z in zip(row,row[1:])):
        G.setdefault(a,[]).append((b,1<<i))
        G.setdefault(b,[]).append((a,1<<i))
    n=sum(len(p)-1 for p in P); full=(1<<n)-1
    tips=tuple(z for row in P for z in (row[0],row[-1]))
    pairpaths={}
    for i,s in enumerate(tips):
        opt={t:set() for t in tips[i+1:]}; todo=[(s,1<<s,0)]
        while todo:
            a,vis,mask=todo.pop()
            if a in opt:opt[a].add(mask)
            for b,e in G[a]:
                if not (vis>>b)&1:todo.append((b,vis|1<<b,mask|e))
        pairpaths.update({(s,t):tuple(ls) for t,ls in opt.items()})
    def rec(L):
        if not L:yield ();return
        x,*r=L
        for i,y in enumerate(r):
            for b in rec(r[:i]+r[i+1:]):yield ((x,y),)+b
    def good(A,B,C):
        table=[0]*n
        for i,v in enumerate(C):
            k=v
            while k:
                p=k&-k;k-=p;table[p.bit_length()-1]|=1<<i
        for a in A:
            for b in B:
                S=a|b;M=full^S
                choices=(1<<len(C))-1
                while M and choices:
                    p=M&-M;M-=p;choices &= table[p.bit_length()-1]
                if not choices:continue
                if a&b:return a,b,C[(choices&-choices).bit_length()-1]
                k=S
                while k:
                    p=k&-k;k-=p
                    w=choices&table[p.bit_length()-1]
                    if w:return a,b,C[(w&-w).bit_length()-1]
        return False
    for matching in rec(tips):
        ordm=sorted(matching,key=lambda side:len(pairpaths[side]))
        A,B,C=(pairpaths[side] for side in ordm)
        res=good(A,B,C) if A else None
        if res:return ordm,res
    return False

def mixes(A,B):
    for ids in it.combinations(range(len(A)+len(B)),len(A)):
        ids=set(ids); a=iter(A);b=iter(B)
        yield tuple(next(a) if j in ids else next(b) for j in range(len(A)+len(B)))
def run(p,q,r,trials):
    X=tuple(range(p));Y=tuple(range(p,p+q));Z=tuple(range(p+q,p+q+r))
    Ps=list(mixes(X,Z));Qs=list(mixes(X,Y));n=p+q+r
    if trials==0:
        iters=it.product(Ps,Qs,it.permutations(Y+Z))
    else:
        rand=random.Random(20261231)
        iters=((rand.choice(Ps),rand.choice(Qs),tuple(rand.sample(Y+Z,q+r))) for _ in range(trials))
    for i,(P,Q,R) in enumerate(iters):
        S=[(n+2*j,)+t+(n+2*j+1,) for j,t in enumerate((P,Q,R))]
        if not solve(S):
            print('FAIL k1',p,q,r,i,S,flush=True);return
    print('all pass k1',p,q,r,i+1,flush=True)

tests=[[[8,0,9,1,10,2,11,3,12,4,13,14,15,16,17,18,5,19,6,20,7,21],[22,0,23,1,24,2,25,3,26,27,28,29,30,31,4,32,5,33,6,34,7,35],[36,13,37,14,38,15,39,16,40,17,41,18,42,26,43,27,44,28,45,29,46,30,47,31,48]],[[8,0,9,1,10,2,11,3,12,4,13,14,15,16,17,5,18,6,19,7,20],[21,0,22,2,23,1,24,3,25,4,26,27,28,29,30,31,5,32,6,33,7,34],[35,13,36,14,37,15,38,16,39,17,40,10,41,26,42,27,43,28,44,29,45,30,46,31,47]]]
for i,paths in enumerate(tests,1):
    seen={}
    for p in paths:
        for v in p:seen[v]=seen.get(v,0)+1
    keep=set(v for v,n in seen.items() if n>=2)
    keep.update(v for p in paths for v in (p[0],p[-1]))
    index={v:j for j,v in enumerate(sorted(keep))}
    core=[tuple(index[v] for v in p if v in keep) for p in paths]
    print("START",i,len(keep),sum(len(p)-1 for p in core),flush=True)
    ans=solve(core)
    assert ans
    matching,masks=ans
    corridors=[]
    for p in paths:
        cuts=[j for j,v in enumerate(p) if v in keep]
        corridors.extend(tuple(p[a:b+1]) for a,b in zip(cuts,cuts[1:]))
    rev={j:v for v,j in index.items()}
    rows=[]
    for (left,right),msk in zip(matching,masks):
        u=rev[left];v=rev[right]
        rr=[u]
        pending=[corridors[i] for i in range(len(corridors)) if (msk>>i)&1]
        while pending:
            cand=[(i,a if a[0]==rr[-1] else a[::-1]) for i,a in enumerate(pending) if rr[-1] in (a[0],a[-1])]
            assert len(cand)==1
            j,segment=cand[0]
            pending.pop(j)
            rr+=segment[1:]
        assert rr[-1]==v and len(rr)==len(set(rr))
        rows.append(tuple(rr))
    from collections import Counter
    def cnt(L):return Counter(tuple(sorted((u,v))) for row in L for u,v in zip(row,row[1:]))
    orig,after=cnt(paths),cnt(rows)
    assert set(after)==set(orig) and all(after[e]>=orig[e] for e in orig)
    excess=after-orig
    assert excess
    print("actual alternate k=1 row lengths and surplus",i,[len(x)-1 for x in rows],sorted(excess.items()),flush=True)
    print("rows",tuple(rows),flush=True)
