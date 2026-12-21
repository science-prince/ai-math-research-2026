from collections import deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import random

def graph_count(n,edges,q):
    # Literal resource menus. Reserve a unique resource id for each shared edge.
    menu=[[] for _ in range(n)]
    for e,(u,v) in enumerate(edges):
        menu[u].append(e); menu[v].append(e)
    p=len(edges)
    for i,L in enumerate(menu):
        missing=q-len(L); L.extend(range(p,p+missing)); p+=missing
    assert all(len(set(L))==q for L in menu)
    def count(i,used):
        if i==n:return 1
        return sum(count(i+1,used|{x}) for x in menu[i] if x not in used)
    return count(0,set()),menu

def match_table(n,edges,t):
    adjacent=[[] for _ in range(n)]
    for u,v in edges: adjacent[u].append(v); adjacent[v].append(u)
    @lru_cache(None)
    def p(mask):
        if not mask:return F(1)
        v=(mask&-mask).bit_length()-1
        rest=mask^(1<<v)
        return p(rest)-t*sum(p(rest^(1<<w)) for w in adjacent[v] if rest>>w&1)
    return p,adjacent

def pack(n,edges):
    available=set(range(len(edges)))
    result=[]
    for e,(u,v) in enumerate(edges):
        if e not in available:continue
        queue=deque([u]); path={u:()}
        while queue and v not in path:
            x=queue.popleft()
            for k in available-{e}:
                a,b=edges[k]
                if a==x:y=b
                elif b==x:y=a
                else:continue
                if y not in path:path[y]=path[x]+(k,);queue.append(y)
        if v in path:
            c=(e,)+path[v]; result.append(c);available.difference_update(c)
    return result

def audit(n,edges,q,check_literal=False):
    allv=(1<<n)-1
    cs=pack(n,edges)
    required={k:len(c) for c in cs for k in c}
    literal = graph_count(n,edges,q)[0] if check_literal else None
    for lam in (F(q-1,q),F(2*q-1,2*q)):
        t=lam*(1-lam)/(q-1)
        b=lam**2-t
        p,adj=match_table(n,edges,t)
        z=p(allv); assert z>0
        root=1-q*t/lam
        for mask in range(1,allv+1):
            for v in range(n):
                if not mask>>v&1:continue
                res=p(mask)/p(mask^(1<<v))
                deg=sum(mask>>w&1 for w in adj[v])
                assert 1-deg*t/lam <= res <= 1
                assert res>= (lam if deg<q else root)
        for k,(u,v) in enumerate(edges):
            delta=(1/b)-p(allv^(1<<u)^(1<<v))/z
            assert delta>=0
            if k in required: assert delta>=t**(required[k]-1)
        a2=lam**(2*q-2)*b**(2-q)
        assert z**q>=a2**len(edges)*(1+sum(t**len(c) for c in cs))**q
        if literal is not None and t==F(1,q*q):
            assert z==F(literal,q**n)
    return len(cs), sum(len(set(u for c in cs for e in c for u in edges[e]))<sum(len(c) for c in cs) for _ in (0,))

def circulant(n,ss):
    return sorted({tuple(sorted((i,(i+s)%n))) for i in range(n) for s in ss})

def fixture(n):
    assert n>=9
    a,b=circulant(n,(1,2)),circulant(n,(3,4))
    assert not set(a)&set(b)
    na,A=graph_count(n,a,4)
    nb,B=graph_count(n,b,4)
    verts=list((i,x,y) for i in range(n) for x in A[i] for y in B[i])
    adj=[[] for _ in verts]
    for u,v in combinations(range(len(verts)),2):
        (i,x,y),(j,z,w)=verts[u],verts[v]
        if i!=j and (x==z or y==w):
            adj[u].append(v);adj[v].append(u)
    assert all(len(L)==8 for L in adj)
    color={0:0};Q=deque([0]);odd=False
    while Q:
        u=Q.popleft()
        for v in adj[u]:
            if v not in color:color[v]=1-color[u];Q.append(v)
            elif color[u]==color[v]:odd=True
    assert odd and len(color)==len(verts)
    assert (na*nb)>=2*8**n
    return n,len(verts),na,nb,na*nb,tuple(map(len,pack(n,a))),tuple(map(len,pack(n,b)))

def main():
    n=4; pairs=list(combinations(range(n),2))
    tests=cycles=overlap=0
    for q in (3,4,5):
        for ms in product(range(3),repeat=len(pairs)):
            es=[p for p,m in zip(pairs,ms) for _ in range(m)]
            if any(sum(x in e for e in es)>q for x in range(n)):continue
            c,o=audit(n,es,q,True);tests+=1;cycles+=c;overlap+=o
    rng=random.Random(2026122176)
    for _ in range(90):
        q=rng.randrange(3,8);n=rng.randrange(5,9);es=[];deg=[0]*n
        for _ in range(rng.randrange(1,n*q)):
            A=[x for x in range(n) if deg[x]<q]
            if len(A)<2:break
            u,v=sorted(rng.sample(A,2));deg[u]+=1;deg[v]+=1;es.append((u,v))
        c,o=audit(n,es,q,False);tests+=1;cycles+=c;overlap+=o
    for n in range(1,11):
        path=[(i,i+1) for i in range(n-1)]
        assert graph_count(n,path,2)[0]==n+1
        if n>=2:assert graph_count(n,path+[(0,n-1)],2)[0]==2
    n=4
    a=[(0,1),(0,1),(2,3),(2,3),(0,2),(1,3),(0,3),(1,2)]
    b=[(0,2),(0,2),(1,3),(1,3),(0,1),(2,3),(0,3),(1,2)]
    na,A=graph_count(n,a,4);nb,B=graph_count(n,b,4)
    literal=sum(len({u[0] for u in row})==n and len({u[1] for u in row})==n for row in product(*(list(product(A[i],B[i])) for i in range(n))))
    assert literal==na*nb
    print("exact matching multigraphs",tests,"rational fugacities per graph",2,"packed cycles",cycles,"graphs with packed cycles sharing vertices",overlap)
    print("literal 2-option path/cycle cases",19,"four-part two-coordinate actual count",literal)
    print("nine-part regular connected literal fixture",fixture(9))
if __name__=='__main__':main()
