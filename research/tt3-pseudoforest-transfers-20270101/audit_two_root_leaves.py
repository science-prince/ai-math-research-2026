#!/usr/bin/env python3
"""Independent complete local profiles and literal 11-vertex leave certificates."""
from itertools import product
from collections import Counter
from pathlib import Path
import argparse
import json

def root_good(u,v,mask):
    return not ((mask >> u & 1) and not(mask >> v & 1))

def pivot_good(u, ma, mb, d):
    x,y=ma>>u&1,mb>>u&1
    return not (d==y==1-x)

def local(n, E, ma, mb, d, old):
    def best(pivot):
        maxv=old
        for cols in product(range(3),repeat=len(E)):
            R=[set(),set()]
            valid=True
            for (u,v),c in zip(E,cols):
                if c==0:continue
                c-=1
                if pivot in (u,v) or set((u,v))&R[c] or not root_good(u,v,(ma,mb)[c]):
                    valid=False
                    break
                R[c].update((u,v))
            if valid:maxv=max(maxv,sum(c!=0 for c in cols))
        return maxv
    best0=best(-1)
    best1=max([best(v) for v in range(n) if pivot_good(v,ma,mb,d)],default=-99)
    return best0,best1

def classify_local():
    C3=[(0,1),(1,2),(2,0)]
    C4=[(0,1),(1,2),(2,3),(3,0)]
    sums=Counter()
    for xy in (0,1):
        T=Counter()
        for dr,x,y in product(range(8),repeat=3):
            E=[e if dr>>i&1 else e[::-1] for i,e in enumerate(C3)]
            tx=set(i for i,(u,v) in enumerate(E) if root_good(u,v,x))
            ty=set(i for i,(u,v) in enumerate(E) if root_good(u,v,y))
            old=int(dr not in (0,7))
            bad=int(tx==ty and len(tx)==1)
            base,piv=local(3,E,x,y,xy,old)
            assert base==2-bad
            if bad:assert x==y and piv==1
            else: assert piv<=1
            T[base,piv,bad]+=1
        H=Counter()
        for x,y in product(range(16),repeat=2):
            X={i for i,(v,w) in enumerate(C4) if root_good(v,w,x)}
            Y={i for i,(v,w) in enumerate(C4) if root_good(v,w,y)}
            caps=4 if any(P<=X and Q<=Y or Q<=X and P<=Y for P,Q in [({0,2},{1,3})]) else (
                  2 if X==Y and len(X)==2 else 3)
            base,piv=local(4,C4,x,y,xy,0)
            assert base==caps
            if caps==2:assert x==y and x in (5,10) and piv==1
            H[base,piv]+=1
        for (A,a,ba), (B,b,bb), (C,c),x,y in product(T,T,H,range(2),range(2)):
            isolate=pivot_good(0,x,y,xy)
            best=max(A+B+C,1+max(a+B+C,A+b+C,A+B+c,A+B+C if isolate else -99))
            s=ba+bb
            predicate=(C-s>=3 or (C-s==2 and (s>0 or isolate)))
            assert (best>=7)==predicate
            sums["compressed_profiles"]+=1
            multiplicity=T[A,a,ba]*T[B,b,bb]*H[C,c]
            sums["expanded_oriented_patterns"]+=multiplicity
            sums["passing_patterns"]+=int(predicate)*multiplicity
            sums["failing_patterns"]+=int(not predicate)*multiplicity
    return sums

def bipartite(edges):
    X=[[] for i in range(11)]
    for p,q in edges:X[p].append(q);X[q].append(p)
    col={}
    for v in range(11):
        if v in col:continue
        Q=[v];col[v]=0
        while Q:
            u=Q.pop()
            for j in X[u]:
                if j not in col:col[j]=1-col[u];Q.append(j)
                elif col[j]==col[u]:return False
    return True

def check(f):
    E={tuple(sorted(e)):tuple(e) for e in f["arcs"]}
    assert len(E)==55 and len(f["arcs"])==55
    Q=[];I=set()
    for z in f["packings"]:
        used=set()
        assert len(z["triangles"])==15
        for t in z["triangles"]:
            pairs=[tuple(sorted((t[a],t[b]))) for a,b in ((0,1),(0,2),(1,2))]
            assert len(set(t))==3 and used.isdisjoint(pairs)
            out=[E[e][0] for e in pairs]
            assert sorted(out.count(v) for v in t)==[0,1,2]
            used.update(pairs)
        L=[d for e,d in E.items() if e not in used]
        assert len(L)==10
        nxt=dict(L)
        assert len(nxt)==10 and set(nxt.values())==set(nxt)
        assert set(nxt.values())==set(nxt)
        seen=set()
        cycles=[]
        for v in nxt:
            if v in seen:continue
            C=[];u=v
            while u not in seen:
                seen.add(u);C.append((u,nxt[u]));u=nxt[u]
            assert u==v;cycles.append(C)
        assert sorted(map(len,cycles))==[3,3,4]
        quad=next(c for c in cycles if len(c)==4)
        expect=lambda L:{tuple(sorted(e)) for e in L}
        assert expect(quad)==expect(z["quad"])
        I.add(z["isolated"])
        assert set(range(11))-set(nxt)=={z["isolated"]}
        Q.extend(quad)
    touched=bool(I&{v for e in Q for v in e})
    nonbip=not bipartite(Q)
    assert touched or nonbip
    return dict(k=f["k"],checked_packs=len(f["packings"]),isolated=sorted(I),
                defect_crosses=touched,cycle_union_nonbipartite=nonbip)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("fixture",nargs="?",default=Path(__file__).with_name("two-root-leaves.json"))
    args=p.parse_args()
    print(json.dumps(dict(classify_local()),sort_keys=True))
    sample=json.loads(Path(args.fixture).read_text())["fixtures"]
    assert sample
    for f in sample:print(json.dumps(check(f),sort_keys=True))
if __name__=="__main__":main()
