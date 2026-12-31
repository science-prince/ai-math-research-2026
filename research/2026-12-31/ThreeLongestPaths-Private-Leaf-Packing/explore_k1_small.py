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
                if a&b:return True
                k=S
                while k:
                    p=k&-k;k-=p
                    if choices&table[p.bit_length()-1]:return True
        return False
    for matching in rec(tips):
        A,B,C=sorted((pairpaths[side] for side in matching),key=len)
        if A and good(A,B,C):return True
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
run(2,2,2,0)
run(3,3,3,2000)
run(4,4,4,500)
