"""Exact finite regression for grafting rooted matching tracks into odd fibres."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from random import Random
import hashlib

def e(u,v): return tuple(sorted((u,v)))
def eds(P): return [e(u,v) for u,v in zip(P,P[1:])]
def wal(n):
    return [tuple(t % n for i in range(n//2) for t in (j+i,j-i-1)) for j in range(n//2)]
def star(n):
    return [(j,0,j+1) for j in range(1,n-1,2)]+[(0,n-1)]

@lru_cache(None)
def catalogue(n):
    E=list(combinations(range(n),2)); ix={p:i for i,p in enumerate(E)}
    options=[[] for _ in E]
    for k in range(n,1,-1):
        for P in permutations(range(n),k):
            I=[ix[p] for p in eds(P)]; mask=sum(1<<i for i in I)
            for i in I: options[i].append((mask,1<<P[0],P))
    return E,options

def split(n,M):
    E,O=catalogue(n)
    @lru_cache(None)
    def rec(left,used):
        if not left: return ()
        i=(left&-left).bit_length()-1
        for s,r,P in O[i]:
            if (s&left)==s and not (r&used):
                rest=rec(left^s,used|r)
                if rest is not None:return (P,)+rest
        return None
    Q=rec(M,0)
    assert Q is not None and len({P[0] for P in Q})==len(Q)
    assert Counter(ed for P in Q for ed in eds(P))==Counter({p:1 for i,p in enumerate(E) if M>>i&1})
    return Q

def graft(sizes,cores,basepaths,arc):
    attached={}
    for P in basepaths:
        tracks=[[(P[0],i)] for i in range(sizes[P[0]])]
        alive=tracks
        for u,v in zip(P,P[1:]):
            M=arc[u,v]
            assert set(M).issubset(p[-1][1] for p in alive)
            assert len(M)==len(set(M.values()))
            alive=[p for p in alive if p[-1][1] in M]
            for p in alive:p.append((v,M[p[-1][1]]))
        assert len(set(t for p in tracks for t in p))==sum(map(len,tracks))
        for p in tracks:
            assert p[0] not in attached
            attached[p[0]]=p[1:]
    output=[]
    for v,A in enumerate(cores):
        for P in A:
            p=[(v,i) for i in P]
            output.append(attached.get(p[0],[])[::-1]+p+attached.get(p[-1],[]))
    return output

def valid(sizes,cores,basepaths,arc,out):
    assert len(out)==sum(sizes)//2
    widths=list(enumerate(sizes))
    for (v,n),A in zip(widths,cores):
        assert sum(map(len,[p[::len(p)-1] for p in A]))==n
        assert {i for p in A for i in (p[0],p[-1])}==set(range(n))
    expected=Counter(e((v,i),(v,j)) for v,A in enumerate(cores) for P in A for i,j in eds(P))
    expected.update(e((u,i),(v,j)) for (u,v),M in arc.items() for i,j in M.items())
    assert all(x==1 for x in expected.values())
    assert all(len(p)>1 and len(p)==len(set(p)) and all(0<=i<sizes[u] for u,i in p) for p in out)
    assert Counter(ed for p in out for ed in eds(p))==expected
    return expected

def trial(n,B,variant,R):
    sizes=[4]*n if not variant else [2*R.randrange(1,6) for _ in range(n)]
    cores=[wal(k) if not variant or R.randrange(2) else star(k) for k in sizes]
    arc={}
    for P in B:
        active=list(range(sizes[P[0]]))
        for u,v in zip(P,P[1:]):
            m=min(len(active),sizes[v])
            k=m if not variant else R.randint(0,m)
            M=dict(zip(R.sample(active,k),R.sample(range(sizes[v]),k)))
            arc[u,v]=M;active=list(M.values())
    return len(valid(sizes,cores,B,arc,graft(sizes,cores,B,arc)))

def triangles(E):
    adj={}
    for u,v in E:
        adj.setdefault(u,set()).add(v);adj.setdefault(v,set()).add(u)
    return sum(len(adj[u]&adj[v]) for u,v in E)//3

def twisted(a):
    n=2*a; B=wal(6); cores=[wal(n)]*6;sizes=[n]*6
    def mat(twist):
        return {(u,v):{i:(i+(twist and e(u,v)==(0,1)))%n for i in range(n)}
                for P in B for u,v in zip(P,P[1:])}
    A=mat(True); out=graft(sizes,cores,B,A); E=valid(sizes,cores,B,A,out)
    E0=valid(sizes,cores,B,mat(False),graft(sizes,cores,B,mat(False)))
    assert triangles(E0)-triangles(E)==8*a
    assert len(E)==6*n*(n-1)//2+15*n
    return E,out,triangles(E),triangles(E0)
def nested(a):
    n=2*a;sizes=[n+2*u for u in range(6)];cores=list(map(wal,sizes));B=wal(6)
    A={(u,v):{i:i for i in range(n-j)}
       for P in B for j,(u,v) in enumerate(zip(P,P[1:]))}
    out=graft(sizes,cores,B,A); E=valid(sizes,cores,B,A,out)
    assert sum(map(len,A.values()))==30*a-30>sum(sizes)
    return len(E)

if __name__=="__main__":
    R=Random(58352); graphs=edges=0
    for n in range(1,7):
        total=1<<(n*(n-1)//2)
        masks=range(total) if n<6 else sorted(set(R.sample(range(total),1024)+[0,total-1]))
        for M in masks:
            B=split(n,M)
            edges+=trial(n,B,0,R)+trial(n,B,1,R); graphs+=1
    ls=[]
    for a in range(1,25):
        E,p,x,y=twisted(a)
        if a==1:
            body="\n".join(" ".join(f"{u}:{i}" for u,i in P) for P in p)+"\n"
            print("K6 fibre K2 fixture",len(p),len(E),x,y,hashlib.sha256(body.encode()).hexdigest())
            print(body,end="")
        if a>=4:ls.append(nested(a))
    print("bases",graphs,"lift procedures",2*graphs,"audited finite edges",edges)
    print("twisted fixtures",24,"nested unequal fixtures",len(ls),"nested edges",sum(ls))
