
#!/usr/bin/env python3
"""Recheck the Lean trees, and independently rebuild full angular exclusions."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from math import factorial
import re, sys

S = 100000
BUDGET = 209440
CONFIGS = ((9, 20, 40, 40, 102), (10, 20, 23, 40, 104))
WITNESSES = [[[[2934045,0],[4651308,905491],[2230463,1081445],[3638979,1901950],[2021987,2582375],[613470,1761871],[-23884,666824],[-136432,2832890],[-2083240,2566094]],96377653400176,16014389979196],[[[4884466,0],[4469252,1137804],[2564999,759202],[3294202,2082165],[1077974,1543411],[1559092,2672529],[-441086,2808526],[-922203,1679408]],95432046949696,16224774333424]]

def machin():
    def endpoints(q, n):
        a = sum((F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(n)), F(0))
        b = a + F((-1)**n, (2*n+1)*q**(2*n+1))
        return min(a, b), max(a, b)
    a, b = endpoints(5, 10), endpoints(239, 4)
    # tan(4 arctan(1/5))=120/119, and the subtraction gives tangent 1.
    t2 = 2*F(1,5)/(1-F(1,5)**2)
    t4 = 2*t2/(1-t2*t2)
    assert t4 == F(120,119)
    assert (t4-F(1,239))/(1+t4*F(1,239)) == 1
    low, high = 16*a[0]-4*b[1], 16*a[1]-4*b[0]
    assert 3 < low <= high < F(3927, 1250)  # 3.1416
    assert 2*high*S/3 < BUDGET

@lru_cache(None)
def angle(q, i, j, terms):
    if i > j:
        return angle(q, j, i, terms)
    if j-i >= 2*q:
        return 0
    D = factorial(2*terms)*S**(2*terms)
    coeffs = [(-1)**a * (D//(factorial(2*a)*S**(2*a))) for a in range(terms+1)]
    assert all(D % (factorial(2*a)*S**(2*a)) == 0 for a in range(terms+1))
    threshold = (i*i+j*j-4*q*q)*D
    def ok(u):
        if u == 0:
            return True
        z = u*u
        acc = coeffs[-1]
        for c in coeffs[-2::-1]:
            acc = acc*z+c
        return 2*i*j*acc >= threshold
    l,h=0,BUDGET+2
    for _ in range(18):
        if h<=l+1:
            break
        m=(l+h)//2
        if ok(m): l=m
        else: h=m
    assert l <= BUDGET+1 and ok(l)
    return l

def tested_sum(q,L,H,a,k,terms):
    # Work with every directed anti-diagonal term, rather than paired weights.
    total = 0
    for i in range(a,a+k):
        j=2*a+k-1-i
        if i==j:
            total+=angle(q,H[i],H[i],terms)
        else:
            u,v=sorted((i,j))
            total+=min(angle(q,L[u],H[v],terms),angle(q,H[u],H[v],terms))
    return total

def lean_tree(txt, name):
    src=txt.split(f'def {name} : Tree :=',1)[1].split('\n\n',1)[0]
    raw=re.findall(r'\.angle|\.empty|\.split|[0-9]+|[()]',src)
    def read(pos):
        assert raw[pos]=='('
        op=raw[pos+1]
        if op=='.empty':
            assert raw[pos+3]==')'
            return ('E',int(raw[pos+2])),pos+4
        i,k=int(raw[pos+2]),int(raw[pos+3])
        if op=='.angle':
            assert raw[pos+4]==')'
            return ('A',i,k),pos+5
        assert op=='.split'
        left,pos=read(pos+4)
        right,pos=read(pos)
        assert raw[pos]==')'
        return ('S',i,k,left,right),pos+1
    tree,pos=read(0)
    assert pos==len(raw)
    return tree

def replay_lean_tree(cfg,tree):
    n,q,b,o,r=cfg
    counts=[0,0,0]
    slack=10**9
    def go(L,H,t):
        nonlocal slack
        assert list(H)==sorted(H)
        counts[0]+=1
        if t[0]=='E':
            i=t[1]
            assert 0<=i<n and H[i]<=L[i]
            counts[1]+=1
        elif t[0]=='A':
            a,k=t[1:]
            assert 0<=a and 2<=k and a+k<=n
            z=tested_sum(q,L,H,a,k,3)-BUDGET
            assert z>0
            slack=min(slack,z)
            counts[2]+=1
        else:
            assert t[0]=='S'
            i,x,left,right=t[1:]
            assert 0<=i<n and L[i]<x<H[i]
            lH=H[:]; rL=L[:]
            for j in range(i+1):
                lH[j]=min(lH[j],x)
            for j in range(i,n):
                rL[j]=max(rL[j],x)
            go(L,lH,left)
            go(rL,H,right)
    go([b]+[o]*(n-1),[r]*n,tree)
    return tuple(counts),slack

def separate_search(cfg):
    """Second tree: fixed widest bisection, interval-order propagation,
    degree-ten lower cosine, search every contiguous reverse span."""
    n,q,b,o,r=cfg
    counts=[0,0,0]
    min_slack=10**9
    def search(L,H):
        nonlocal min_slack
        counts[0]+=1
        assert counts[0]<=30000, "no certified exclusion before node cap"
        for i in range(1,n):
            L[i]=max(L[i],L[i-1])
        for i in range(n-2,-1,-1):
            H[i]=min(H[i],H[i+1])
        if any(x>=y for x,y in zip(L,H)):
            counts[1]+=1
            return
        for k in range(2,n+1):
            for a in range(n-k+1):
                z=tested_sum(q,L,H,a,k,5)-BUDGET
                if z>0:
                    counts[2]+=1
                    min_slack=min(min_slack,z)
                    return
        i=max(range(n),key=lambda i:(H[i]-L[i],i))
        assert H[i]-L[i]>1, ("unexcluded leaf",L,H)
        m=(H[i]+L[i])//2
        HL=H[:];HL[i]=m
        LR=L[:];LR[i]=m
        search(L[:],HL)
        search(LR,H[:])
    search([b]+[o]*(n-1),[r]*n)
    return tuple(counts),min_slack

def compositions_and_distances(k,rep,mx,mn):
    # Generate with actual rational linear action on doubled coordinates,
    # independently of Core.lean's three closed integer formulas.
    U=2_000_000
    def R(p):
        x,y=p
        return ((-x-3*y)/2,(x-y)/2)
    def d(q):
        return q[0]**2+3*q[1]**2
    pts=[]
    for x,y in rep:
        p=(F(2*x),F(2*y))
        vals=[p,R(p),R(R(p))]
        assert R(vals[2])==p
        assert vals[0][0]+vals[1][0]+vals[2][0]==0
        assert vals[0][1]+vals[1][1]+vals[2][1]==0
        assert all(d(q)==d(p) for q in vals)
        for a,b in [(0,0),(5,-3),(-33,17),(937,133)]:
            assert sum(d((a+s,b+t)) for s,t in vals)==3*(d((a,b))+d(p))
        pts.extend(vals)
    if k==25:
        pts.append((F(0),F(0)))
    assert len(pts)==len(set(pts))==k
    d2=max(map(d,pts))
    lengths=[d((p[0]-q[0],p[1]-q[1])) for p,q in combinations(pts,2)]
    sep=min(lengths)
    assert d2==mx < (F(491,100)*U)**2
    assert sep==mn > (2*U)**2
    # Index conventions and endpoints match the literal Lean witness.
    return int(d2),int(sep),len(lengths)

def main():
    machin()
    assert 23*23*3 < 40*40 and 20*2==40
    source=Path(sys.argv[1]).read_text(encoding='utf-8')
    for z,(cfg,name) in enumerate(zip(CONFIGS,('centeredCertificate','noncenterCertificate'))):
        t=lean_tree(source,name)
        got=replay_lean_tree(cfg,t)
        exp=(((577,0,289),47), ((859,0,430),31))[z]
        assert got==exp,(z,got,exp)
        print("Lean-tree exact integer",cfg,got,flush=True)
        independent=separate_search(cfg)
        print("independent degree-ten bisection",cfg,independent,flush=True)
    for k,(rep,mx,mn) in zip((27,25),WITNESSES):
        print("exact rational witness",k,*compositions_and_distances(k,rep,mx,mn))
    print("all checks passed",angle.cache_info().currsize,"angular endpoint evaluations")
if __name__=='__main__':
    main()
