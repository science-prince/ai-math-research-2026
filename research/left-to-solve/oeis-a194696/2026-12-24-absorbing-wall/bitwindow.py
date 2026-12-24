"""Third (bitboard) implementation of the (8,16) local comparison.
The reference is only used to populate an exact time-40 seed and test witnesses.
Directions are counterclockwise from east.
"""
from itertools import product
from hashlib import sha256
from moving import fixture, cycle, tick, encode, normedge

D,E,R=8,16,23
V=((1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1))
W=tuple((x,u) for x,u in product(range(-D,1),range(-E,1)))
ALL=(1<<((D+5)*R))-1

def bit(x,u):return 1<<((x+D+2)*R+u+E+3)
def mask(pred):return sum(bit(x,u) for x,u in W if pred(x,u))
def offset(dx,dy):return dx*R+dx+dy
def shift(s,k):return s<<k if k>=0 else s>>-k
def pbit(p):return bit(p[0],p[0]+p[1])
def fromsets(s):
    occ=sum(pbit(p) for p in s[0])
    g=[0]*8;l=[0]*8
    for a,b in s[1]:
        d=V.index((b[0]-a[0],b[1]-a[1]))
        g[d]|=pbit(a);g[(d+4)%8]|=pbit(b)
    for a,d in s[2]:l[V.index(d)]|=pbit(a)
    return occ,tuple(g),tuple(l)

def tosets(s):
    O,G,L=s;occ=set();old=set();live=set()
    for x,u in W:
        p=x,u-x;b=bit(x,u)
        if O&b:occ.add(p)
        for d,(dx,dy) in enumerate(V):
            if G[d]&b:old.add(normedge(p,(p[0]+dx,p[1]+dy)))
            if L[d]&b:live.add((p,(dx,dy)))
    return frozenset(occ),frozenset(old),frozenset(live)

def advance(n,state,w=None):
    O,G,L=state
    inc=1+n%2; sh=-(R+inc)
    norm=lambda s,M:shift(s&M,sh)&ALL
    keep=mask(lambda x,u: bool(x>=-D+1 and u>=-E+inc))
    keep |= sum(bit(x,u) for x in range(-D+1,2) for u in range(-E+inc,inc+1) if x>0 or u>0)
    # Endpoint conditions shifted to the source. Ambient padding handles every nearest-cell
    # dependency without letting a row wrap into the graph.
    masks=[keep&shift(keep,-offset(dx,dy)) for dx,dy in V]
    raw=[]
    for d,(dx,dy) in enumerate(V):
        M=ALL if w is None else mask(lambda x,u:x<w and x+dx<=w)
        X=(L[(d+1)%8]|L[(d-1)%8])&M&~G[d]
        if d%2:X&=~shift(G[(-d)%8],-offset(0,dy))
        raw.append(X)
    B=[]
    for d,(dx,dy) in enumerate(V):
        X=raw[d]
        if d%2:X&=~(shift(raw[(-d)%8],-offset(0,dy))|shift(raw[(4-d)%8],-offset(dx,0)))
        B.append(X)
    A=[shift(X,offset(*V[d])) for d,X in enumerate(B)]
    union=0
    for a in A:union|=a
    g=[];l=[];born=[]
    for d,(dx,dy) in enumerate(V):
        X=B[d]|shift(B[(d+4)%8],-offset(dx,dy))
        born.append(norm(X,masks[d]))
        g.append(norm(G[d]|X,masks[d]))
        rivals=0
        for e,a in enumerate(A):
            if e!=d:rivals|=a
        active=norm(A[d]&~(O|rivals),keep)
        if w is not None:active&=mask(lambda x,u:x<w-1)
        l.append(active)
    return (norm(O|union,keep),tuple(g),tuple(l)),tuple(born)

def edge_sets(g):return tosets((0,g,(0,)*8))[1]

def main():
    n,S=fixture(8,16); j,p,T=cycle(n,S,8,16);assert j==40 and p==32
    K=fromsets(S);initial=K
    for N in range(40,72):
        s,b=tick(N,T[(N-40)%32],8,16)
        K,a=advance(N,K)
        assert tosets(K)==s and edge_sets(a)==b
    assert K==initial
    H=T[24];free=fold=fromsets(H);sha=sha256()
    for s in range(10):
        n=64+s
        F,A=advance(n,free)
        G,B=advance(n,fold,w=1-s)
        F2,A2=tick(n,tosets(free),8,16)
        G2,B2=tick(n,tosets(fold),8,16,1-s)
        assert tosets(F)==F2 and edge_sets(A)==A2 and tosets(G)==G2 and edge_sets(B)==B2
        print(s+1,len(A2-B2),len(B2-A2))
        sha.update(encode(F2)+encode(G2))
        free,fold=F,G
    print('bitboards verified all 32 transition states; after wall 20 transitions; state-trace hash',sha.hexdigest())

if __name__=='__main__':main()
