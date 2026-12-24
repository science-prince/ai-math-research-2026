from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
assert __debug__
J=json.loads(Path("witness-stress.json").read_text())
A=J["points"]; E=J["edges"]; mu=J["boundary"]; cycles=J["cycles"]
P=A+[[-x,-y] for x,y in A]
N=len(P);D=10**9;W=10**12
def sq(p):return sum(z*z for z in p)
assert len(A)==14 and len(set(tuple(p) for p in P))==28
r2=max(map(sq,P))
d2=min(sq([a-c,b-d]) for (a,b),(c,d) in combinations(P,2))
assert r2*10000000000 <= 501494**2*D**2
assert d2>=4*D**2
print("Exact antipodal witness: max center squared numerator",r2,"min separation squared numerator",d2)

# Verify the exact bound of 3.619 times sum of squared norms for a 5-cycle.
# The matrix (3.619 I - L(C5)) has diagonal 1.619 and +1 on the cycle edges.
A5=[[F(1619,1000) if i==j else F(1 if (i-j)%5 in (1,4) else 0) for j in range(5)] for i in range(5)]
for a in range(5):
    p=A5[a][a];assert p>0
    for i in range(a+1,5):
        for j in range(a+1,5):A5[i][j]-=A5[i][a]*A5[a][j]/p

Fnum=0
de=[0]*N; muv=[0]*N; vv=[[0,0] for _ in P];G=[F(0)]*N
cap={}
for i,j,w in E:
    assert 0<=i<j<N and w>0 and (i,j) not in cap
    cap[i,j]=w
    d=[P[i][0]-P[j][0],P[i][1]-P[j][1]]
    Fnum+=w*sq(d);de[i]+=w;de[j]+=w
    for q in (0,1):vv[i][q]+=w*d[q];vv[j][q]-=w*d[q]
for i,w in mu:
    assert 0<=i<N and w>0 and not muv[i]
    Fnum-=w*sq(P[i]);muv[i]=w
    for q in (0,1):vv[i][q]-=w*P[i][q]
for C,w in cycles:
    assert len(C) in (3,5) and len(C)==len(set(C)) and all(0<=i<N for i in C) and w>0
    for i,j in zip(C,C[1:]+C[:1]):
        e=tuple(sorted((i,j)))
        assert e in cap and cap[e]>=w
        cap[e]-=w
        G[i]+=w*(F(1) if len(C)==3 else F(381,1000))
margin=(4*sum(w for _,_,w in E)-25*sum(muv))*D*D-Fnum
vs=sum(abs(y) for v in vv for y in v)
sc=sum(max(0,2*a-b-c) for a,b,c in zip(de,muv,G))
e=F(79080,1000000)
rhs=2*e*vs*D+e*e*sc*D**2
assert margin>rhs
print("Exact rational stress: local exclusion radius",e,"with strict slack",(margin-rhs)/(W*D**2))
