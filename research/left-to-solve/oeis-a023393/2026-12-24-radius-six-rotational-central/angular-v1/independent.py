from __future__ import annotations
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
from hashlib import sha256
from math import factorial
import random
import sys

assert __debug__

# Independent max-plus Floyd-Warshall closure. Because edge costs all
# constrain differences, a positive diagonal is exact infeasibility.
def close(D):
    D=[row[:] for row in D]
    n=len(D)
    for a in range(n):
        for i in range(n):
            for j in range(n):
                D[i][j]=max(D[i][j],D[i][a]+D[a][j])
        if any(D[i][i]>0 for i in range(n)):
            return None
    return D

def matrix(W,P,C):
    return [[W[a][b]-C*(j<i) for j,b in enumerate(P)] for i,a in enumerate(P)]

def insert(D,W,P,x,g,C):
    n=len(P)
    L=[W[x][i]-C*(j>=g) for j,i in enumerate(P)]
    R=[W[x][i]-C*(j<g) for j,i in enumerate(P)]
    V=[max(d+l for d,l in zip(row,L)) for row in D]
    U=[max(R[j]+D[j][i] for j in range(n)) for i in range(n)]
    if any(u+v>0 for u,v in zip(U,V)):
        return None
    H=[[max(D[i][j],V[i]+U[j]) for j in range(n)]+[V[i]] for i in range(n)]
    H.append(U+[0])
    p=[*range(g),n,*range(g,n)]
    return [[H[i][j] for j in p] for i in p]

def slots(D,W,P,x,C):
    n=len(P)
    L,H=1,n
    bad=[0]*(n+2)
    for i in range(n):
        for j in range(i+1,n):
            s=W[P[i]][x]+W[P[j]][x]
            if D[j][i]+s>0:
                bad[i+1]+=1
                bad[j+1]-=1
            if D[i][j]+s>C:
                L,H=max(L,i+1),min(H,j)
    z=0
    out=[]
    for g in range(1,H+1):
        z+=bad[g]
        if g>=L and z==0:
            out.append(g)
    return out

def literal(W,P,C):
    # Enumerate ALL nondecreasing angle vectors in integer ticks.
    for dang in combinations_with_replacement(range(C+1),len(P)-1):
        ang=(0,*dang)
        if all(W[P[i]][P[j]]<=ang[j]-ang[i]<=C-W[P[i]][P[j]]
               for i in range(len(P)) for j in range(i+1,len(P))):
            return True
    return False

def random_tests():
    rng=random.Random(259544)
    dig=sha256()
    fields=[0,0,0,0,0]
    for trial in range(2600):
        n=rng.randrange(2,10)
        C=rng.randrange(8,41)
        W=[[0]*(n+1) for _ in range(n+1)]
        coords=[0,*sorted(rng.randrange(C+1) for i in range(n-1))]
        for i in range(n+1):
            for j in range(i+1,n+1):
                # Most incumbent systems are known feasible but extensions need not be.
                a=(C//2 if j==n or trial%4==0 else
                   min(coords[j]-coords[i],C-coords[j]+coords[i]))
                W[i][j]=W[j][i]=rng.randrange(a+1)
        P=list(range(n))
        D=close(matrix(W,P,C))
        if D is None:
            fields[4]+=1
            continue
        accept=[]
        for g in range(1,n+1):
            Q=P[:g]+[n]+P[g:]
            f=close(matrix(W,Q,C))
            v=insert(D,W,P,n,g,C)
            assert v==f
            if n<=4 and trial%3==0:
                assert literal(W,Q,C)==(f is not None)
                fields[3]+=1
            fields[1]+=1
            fields[2]+=f is not None
            if f is not None:
                accept.append(g)
        assert accept==slots(D,W,P,n,C)
        fields[0]+=1
        dig.update((str((C,W,accept))+'\n').encode())
    print("matrix fixtures, cuts, accepted, literal, rejected seeds:",fields)
    print("cut transcript SHA256:",dig.hexdigest())
    return fields,dig.hexdigest()

def audit_table(path):
    raw=Path(path).read_bytes()
    assert sha256(raw).hexdigest()=='af84c6ba29ee7f429630c2d1fc55f0c512e908552138455e85a03b403d4b4808'
    T=[list(map(int,j.split())) for j in raw.splitlines()]
    n,Q,S=101,20,10**6
    assert len(T)==n and all(len(r)==n for r in T)
    def arc_bounds(q):
        s=sum((F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(20)),F(0))
        return s,s+F(1,41*q**41)
    a,b=arc_bounds(5);c,d=arc_bounds(239)
    lo,hi=F(3141592653,10**9),F(3141592654,10**9)
    assert lo<16*a-4*d<=16*b-4*c<hi
    checked=0
    for p in range(n):
        for q in range(n):
            t=T[p][q]
            assert 0<=t<=S
            if not t: continue
            assert abs(p-q)<2*Q
            if p+q<=2*Q: continue
            x=t*hi/S
            assert x<lo
            y=x*x
            c=sum((F((-1)**j,factorial(2*j))*y**j for j in range(12)),F(0))
            assert 2*p*q*c>=p*p+q*q-4*Q*Q
            checked+=1
    assert all(T[i][100]<=T[i+1][100] for i in range(84))
    d=T[100][100]; ds=2*S-15*d
    rows=[]
    for l,h,u,t in [(68,69,65,62),(69,70,65,62),(70,71,64,62),
                    (69,70,65,61),(70,71,64,61)]:
        ah,am=T[l][100],T[t][100]
        e=ds+d-2*ah
        b,ba=T[u][u],min(T[t][h],T[u][h])
        assert 0<=e<2*T[u][100]-d
        assert b+2*am>2*d+e and ba+ah+am>d+ds
        if t==62:
            assert ba+ah+am>2*d+ds
        rows.append((l,h,u,t,ah,am,b,ba,e))
    print("ordinary rational angle table checks",checked)
    print("marker row values",rows)
    # literal subset benchmark for the new independent-path shape statement.
    shapes=[]
    for mask in range(2**14):
        if mask.bit_count()!=7 or mask & (mask<<1): continue
        z=tuple(j+1 for j in range(14) if mask>>j&1)
        assert z in [tuple(2*i+1+(i>=s) for i in range(7)) for s in range(8)]
        shapes.append(z)
    assert len(shapes)==8
    print("slot patterns",shapes)

if __name__=='__main__':
    random_tests()
    audit_table(sys.argv[1] if len(sys.argv)>1 else "T.txt")
