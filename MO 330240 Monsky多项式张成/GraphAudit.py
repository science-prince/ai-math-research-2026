"""Exact finite-field graph checks for (x+y)^3=x*y, no numerical tolerances."""
from collections import deque
import json

MODS=[0,3,7,11,19,37,67,131,0x11B,0x211,0x409,0x805,0x1053,0x201B,0x4443,0x8003]
def rem(a,b):
    while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return a
def mul(a,b,m,p):
    c=0
    for _ in range(m):
        if b&1:c^=a
        a<<=1
        if a>>m:a^=p
        b>>=1
    return c
def validate(m,p):
    assert p.bit_length()==m+1
    x,s=2,2
    for i in range(1,m+1):
        s=mul(s,s,m,p)
        if 2*i<=m:assert gcd(s^x,p)==1  # any proper factor of degree <=m/2 would appear.
    assert s==x
stats=[]
for m in range(2,16):
    q,p=(1<<m),MODS[m];validate(m,p)
    def M(a,b):return mul(a,b,m,p)
    def trace(a):
        s=0
        for _ in range(m):s^=a;a=M(a,a)
        assert s<2
        return s
    def inv(a):
        y,r,e=a,1,q-2
        while e:
            if e&1:r=M(r,y)
            y=M(y,y);e>>=1
        assert M(r,a)==1
        return r
    N=[set() for _ in range(q)]
    for v in range(2,q):
        sq=M(v,v);cube=M(sq,v);x,y=cube^v,cube^sq
        assert x and y and x!=y and y not in N[x]
        N[x].add(y)
        if m<=8:
            h=x^y
            assert M(M(h,h),h)==M(x,y)
            assert M(h,M(h,h)^x)==M(x,x) # h F_x'(y)=x^2
            assert M(v,h)==y and M(v^1,h)==x
    assert all(len(N[x]) in (0,1,3) for x in range(1,q))
    assert all(x in N[y] for x in range(1,q) for y in N[x])
    assert sum(map(len,N))==q-2
    # Full independent direct cubic condition for all pairs in fields through m=8.
    if m<=8:
        for x in range(1,q):
            direct={y for y in range(1,q) if M(M(x^y,x^y),x^y)==M(x,y)}
            assert direct==N[x]
        for v in range(2,q):
            x=M(M(v,v),v)^v
            assert (len(N[x])==3)==(trace(inv(v))==m%2)
    F={x for x in range(1,q) if len(N[x])==3}
    if m%2:assert all(len(N[x]&F) in (0,2) for x in F)
    alive=set(F)
    count=[len(a&alive) for a in N]
    waiting=deque(x for x in range(1,q) if count[x]==1)
    while waiting:
        r=waiting.popleft()
        if count[r]!=1:continue
        a,=N[r]&alive
        alive.remove(a)
        for s in N[a]:
            count[s]-=1
            if count[s]==1:waiting.append(s)
    assert not alive
    unseen=set(range(1,q)); cycles=complexc=0;maxsz=0
    while unseen:
        x=unseen.pop(); queue=[x]
        for a in queue:
            for b in N[a]&unseen:unseen.remove(b);queue.append(b)
        sz=len(queue);maxsz=max(maxsz,sz);edges=sum(len(N[a]) for a in queue)//2
        cycles+=edges==sz;complexc+=edges>sz
    stats.append([m,len(F),cycles,complexc,maxsz,len(alive)])
print(json.dumps({"fields":"GF(2^m), 2<=m<=15","direct_all_pairs_m_max":8,
    "columns":["m","full_degree_vertices","unicyclic_components","multicyclic_components","largest_component","peeling_survivors"],
    "rows":stats},separators=(",",":")))
