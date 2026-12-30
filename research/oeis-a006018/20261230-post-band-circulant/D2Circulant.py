#!/usr/bin/env python3
"""Two-row circulant-strand characterization: exact examples and reachability checks."""
import json,sys
from math import isqrt
from hashlib import sha256

def swap(i):
    return 2 if i == 0 else 0 if i == 2 else i

def direct_anchor(k,J):
    d=8*k-1
    r=d+8
    used=[1<<swap(i) for i in range(r)]
    absolute=[{swap(i)} for i in range(min(r,31))]
    refl=[1<<swap(i) if swap(i)>0 else 0 for i in range(r)]
    for x in range(1,J):
        base=max(0,x-r)
        usedtop=1<<(swap(x)-base)
        refblock=1<<(swap(x)-x) if swap(x)>=x else 0
        aBlock={swap(x)}
        for i in range(1,r):
            blocked=used[i]|usedtop
            lo=(blocked+1)&~blocked
            a=base+lo.bit_length()-1
            used[i]|=lo
            usedtop|=lo
            w=refl[i]>>1
            assert bool(w&1)==(a<x)
            if not (w&1):
                v=w|refblock
                b=(v+1)&~v
                assert a>=x and (b.bit_length()-1)==a-x
                refblock|=b
                if b>1:
                    w|=b
            refl[i]=w
            if i<len(absolute) and x<=170:
                y=0
                while y in absolute[i] or y in aBlock: y+=1
                assert a==y
                absolute[i].add(y); aBlock.add(y)
        if x>=r: used=[u>>1 for u in used]
    floor=max(0,J-r)
    seed=tuple(u>>(J-floor) for u in used[d:d+8])
    assert seed==tuple(u>>1 for u in refl[d:d+8])
    return seed

ANCHORS=json.loads('{"1":[127,["1","e"]],"2":[243,["45","ba"]],"3":[6297,["203","dfc"]],"4":[9655,["bed6","4129"]],"5":[9655,["1d75","fe28a"]],"6":[8691,["9ffffd","600002"]],"7":[34888,["9393fff","6dfe000"]],"8":[580200,["affff29b","50000d64"]],"9":[580200,["ffaa38004","55c7ffb"]],"10":[76363,["39000096d6","c6ffff6929"]],"11":[196728,["435b0040002","fca4ffbfffc"]],"12":[196728,["b8d64f","ffffef4529b0"]],"13":[385201,["ba5f0fff4209","f45a1f584bff6"]],"14":[868704,["12010000835a4e","edfeffff7ca5b1"]],"15":[868704,["882000010378505","77dffffefc87afa"]],"16":[3988138,["c883000000040b27","377cfffffffbf4d8"]],"17":[3988339,["100008032e25b3b","ffeffff7fcd1da4c4"]],"18":[353912,["ec89b00017ab868aaf","137647ffa854797550"]],"19":[5926235,["30043b4ca8b1a767f7","fcffbc4b3574e589808"]],"20":[464861,["1dcb80cae9bef","ffffffec2347f3516410"]],"21":[2276015,["ffedb59fa888410000004","124a605777beffffffb"]],"22":[4097683,["865106a2c57b9b7","fffffff79aef95d3a84648"]],"23":[892502,["df4909bc490004000000046","20b6f643b6bedbeffffffb9"]],"24":[5605184,["ffffffe17d934b7ea2244914","1e826cb4815ddbb6eb"]],"25":[5605481,["f258a0000000000000302fc7e","da75fffffffffffffcfd0381"]]}')
def low(z): return (z+1)&~z

def pair_step(w,m):
    e=[]
    outs=[]
    b=(1<<m)-1
    for q in w:
        r=0
        if not (q&1):
            d=low(q|b)
            b|=d
            q|=d
            r=d.bit_length()-1
        e.append(q>>1);outs.append(r)
    return tuple(e),tuple(outs)

def least(seq):
    n=len(seq)
    divs=sorted({d for v in range(1,1+isqrt(n)) if n%v==0 for d in (v,n//v)})
    return next(d for d in divs if all(seq[i]==seq[i%d] for i in range(d,n)))

def make_graph(m,b):
    W,N=2*m,m+1
    assert len(b)==W and all(b[(x-m)%W] == 1-b[x] for x in range(W))
    pref=[0]
    for r in range(1,W): pref.append(pref[-1]+b[r])
    def lane(x):
        q,r=divmod(x,W)
        return (q-pref[r])%N
    def F(x): return x-m if b[x%W] else x+m
    def T(x): return F(x+N)
    a=min(sum(b[(x-d)%W] for d in range(N)) for x in range(W))
    jumps={sum(b[(x-d)%W] for d in range(N)) for x in range(W)}
    assert jumps==set(range(a,N-a+1)) and 1<=a<=N//2
    L=W*N
    direct_edges=set()
    for x in range(L):
        y=F(x)
        assert F(y)==x and T(x)>x and lane(T(x))==lane(x)
        assert lane(x+W)==(lane(x)+1)%N
        assert (lane(x-N)-lane(x))%N==sum(b[(x-d)%W] for d in range(N))
        direct_edges.add(tuple(sorted((lane(x),lane(y)))))
    oracle={(i,j) for i in range(N) for j in range(i+1,N) if a<=j-i<=N-a}
    assert oracle==direct_edges
    return a,oracle,lane,F

def real_case(k,J,s):
    m=4*k
    W,N=2*m,m+1
    if k<=5: assert s==direct_anchor(k,J)[:2]
    p0=s
    seen={}
    outputs=[]
    while s not in seen:
        assert len(outputs)<200000
        seen[s]=len(outputs)
        s,q=pair_step(s,m)
        outputs.append(q)
    burn=seen[s]
    A=outputs[burn:]
    assert W*N%len(A)==0
    B=[int(A[i%len(A)][0]!=0) for i in range(W)]
    a,edges,lane,F=make_graph(m,B)
    X={lane(t) for t in range(W*N) if A[t%len(A)][1]==N}
    assert all(not (i in X and j in X) for i,j in edges)
    assert len(X)%2==m%2 and len(X)<=a
    n_birth=0
    for x in range(W*N):
        p,q=A[x%len(A)]
        assert p==m*B[x%W]
        assert q in (0,m,N) and (q==N)==(lane(x) in X)
        n_birth+=q==N
    assert n_birth==W*len(X)
    true_multiplier=next(d for d in range(1,N+1) if {(i+d)%N for i in X}==X)
    assert (W*true_multiplier)%least([q for p,q in A])==0
    return dict(k=k,m=m,J=J,burn=burn,jointReturn=len(A),minWindow=a,
        graphEdges=len(edges),live=sorted(X),densityNumerator=len(X),densityDenominator=N,
        leastSecondBirth=least([q for p,q in A]),
        exactRelativeMultiplier=true_multiplier)

def constructed(m,b,live):
    W,N=2*m,m+1
    a,E,lane,F=make_graph(m,b)
    assert all(not (i in live and j in live) for i,j in E)
    assert len(live)%2==m%2
    f=lambda x:x+m if b[x%W] else x-m
    def g(x):
        if lane(x) in live: return x+N
        if lane(x-N) in live: return x-N
        return F(x)
    def mask(h,x): return sum(1<<d for d in range(N) if h(x+d)<x)
    seed=(mask(f,0),mask(g,0))
    assert seed[0].bit_count()%2==seed[1].bit_count()%2
    state=seed
    flags=[]
    for t in range(W*N):
        state,(p,q)=pair_step(state,m)
        assert f(f(t))==t and g(g(t))==t
        assert p==max(0,f(t)-t) and q==max(0,g(t)-t)
        assert state==(mask(f,t+1),mask(g,t+1))
        flags.append(q)
    assert state==seed and flags.count(N)==W*len(live)
    return dict(m=m,minWindow=a,graphEdges=len(E),live=sorted(live),seed=seed,
                density=[len(live),N],leastSecondBirth=least(flags))

if __name__=="__main__":
    picked=[int(x) for x in sys.argv[1:]] or list(range(1,26))
    output=[]
    for k in picked:
        J,hexes=ANCHORS[str(k)]
        R=real_case(k,J,tuple(int(h,16) for h in hexes))
        output.append(R)
        print(json.dumps(R,separators=(',',':')))
    ex=[constructed(8,[0]*8+[1]*8,set()),
        constructed(8,[0,1]*4+[1,0]*4,{0,1}),
        constructed(9,[0]*9+[1]*9,{0})]
    print("constructed",json.dumps(ex,separators=(',',':')))
    print("record SHA256",sha256(json.dumps([output,ex],separators=(',',':')).encode()).hexdigest())
