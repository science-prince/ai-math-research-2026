from itertools import product, permutations
from math import prod

E=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
sumv=lambda x,y:tuple(a+b for a,b in zip(x,y))
diff=lambda x,y:tuple(a-b for a,b in zip(x,y))
P=sumv
Q={P(x,y) for x in E for y in E}
L={diff(x,y) for x in Q for y in E}-set(E)
assert len(Q)==10 and len(L)==24

def blockedByFourAP(S):
    for u,v in product(S,repeat=2):
        if u==v: continue
        d=diff(v,u)
        if P(v,d) in S and P(P(v,d),d) in S:
            return True
    return False

# Ordered (a,b) include the reversed case if b, but not a, belongs to L.
cand=set(product(L,L))
cand.update((a,diff(c,a)) for a in L for c in Q)
cand |= {(b,a) for a,b in cand}
tally={}
tested=0
for a,b in cand:
    if a in E or b in E or a==b: continue
    S={P(r,s) for r in E+(a,) for s in E+(b,)}
    if len(S)!=16: continue
    tested+=1
    orbit=min(s for ip in permutations(range(4))
        for (l,r) in ((a,b),(b,a))
        for s in [(tuple(l[i] for i in ip),tuple(r[i] for i in ip))])
    bad=blockedByFourAP(S)
    n,status=tally.get(orbit,(0,bad))
    assert status==bad
    tally[orbit]=(n+1,bad)
assert tally=={
    ((-1,0,0,2),(-1,0,1,1)):(48,True),
    ((-1,0,0,2),(2,0,0,-1)):(12,True),
    ((-1,0,0,2),(1,0,1,-1)):(48,True),
    ((-1,0,1,1),(1,0,-1,1)):(24,True),
    ((-1,0,1,1),(-1,1,0,1)):(24,False),
    ((-1,0,1,1),(1,1,-1,0)):(24,False),
}
assert tested==180
for k,v in sorted(tally.items()): print(k,v)
B=100
S=(0,B,B*B,B**3)
def evalv(coeff):return sum(x*y for x,y in zip(coeff,S))
for (a,b),(n,bad) in tally.items():
    if bad:continue
    U={x+y for x,y in product(S+(evalv(a),),S+(evalv(b),))}
    assert len(U)==16 and all(2*t-s not in U or 3*t-2*s not in U for s,t in product(U,repeat=2) if t!=s)
    print("sharp AP4-free-only fixture",S+(evalv(a),),S+(evalv(b),))
for p in (5,7,11):
    q={i*i%p for i in range(p)}
    inp=q if p==7 else q-{0}
    k=pow(2,-1,p)
    cnt=[0,0]
    for x,y,z,w in product(inp,repeat=4):
        if x==y==z==w==0: continue
        V=[x,y,z,w]
        for i,(a,b,h) in enumerate(((z+w-x,y+w-x,w-x),(z+w-x,x+y-z,z-x))):
            if h%p==0:continue
            if all((i+j)*k%p in q for i,j in product(V+[a],V+[b])):
                cnt[i]+=1
                assert (x==y==z if i==0 else x==w and y==z)
    assert cnt=={5:[2,2],7:[6,6],11:[10,10]}[p]
    print("unit template stride modulo",p,"survivors",cnt)
