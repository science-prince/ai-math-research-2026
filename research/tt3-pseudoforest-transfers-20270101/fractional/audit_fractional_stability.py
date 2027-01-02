#!/usr/bin/env python3
"""Exact certificates for sampled fractional optima, and small-defect extraction checks."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import argparse
import json
import os
import random
import warnings
os.environ.setdefault("OPENBLAS_NUM_THREADS","1")
os.environ.setdefault("OMP_NUM_THREADS","1")
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

warnings.simplefilter('ignore',OptimizeWarning)

def enc(n,edges,orientation):
    return sum(1<<k for k,(a,b) in enumerate(edges) if orientation(a,b))

def problem(n,code):
    E=list(combinations(range(n),2))
    ID={e:i for i,e in enumerate(E)}
    def beat(a,b):
        if a<b:return bool(code>>ID[(a,b)]&1)
        return not beat(b,a)
    def cyc(a,b,c):
        return beat(a,b)==beat(b,c)==beat(c,a)
    def arc(i,j):return ID[tuple(sorted((i,j)))]
    TT=[tuple(arc(u,v) for u,v in combinations(t,2))
        for t in combinations(range(n),3) if not cyc(*t)]
    return E,beat,cyc,arc,TT

def balanced(n,beat,cyc):
    if n<=2:return True
    for a,b,c in combinations(range(n),3):
        if not cyc(a,b,c):continue
        S=[a,b,c] if beat(a,b) else [a,c,b]
        marks={v:i for i,v in enumerate(S)}
        for w in range(n):
            if w in marks:continue
            Q=[i for i in range(3) if beat(w,S[(i+1)%3]) and beat(S[(i+2)%3],w)]
            if len(Q)!=1:break
            marks[w]=Q[0]
        if len(marks)!=n:continue
        C=Counter(marks.values())
        if max(C.values())-min(C.values())>1:continue
        if all(marks[u]==marks[v] or (beat(u,v)==((marks[v]-marks[u])%3==1))
               for u,v in combinations(range(n),2)):
            return True
    return False

def lp_exact(n,E,TT,dual=False):
    m=len(E)
    if not TT:return ([F(1)]*m,[],[F(1)]*m) if dual else [F(1)]*m
    A=np.zeros((len(TT),m),dtype=np.float64)
    for i,t in enumerate(TT):
        for j in t:A[i,j]=1
    res=linprog(-np.ones(m),A_ub=A,b_ub=2*np.ones(len(TT)),bounds=(0,1),
        method="highs",options={"threads":1})
    assert res.success
    for limit in (64,512,2048,16384,131072,1048576,8388608):
        make=lambda a:[F(float(u)).limit_denominator(limit) for u in a]
        x=make(res.x)
        y=make(-res.ineqlin.marginals)
        z=make(-res.upper.marginals)
        if not all(0<=v<=1 for v in x):continue
        if not all(sum(x[i] for i in T)<=2 for T in TT):continue
        if not all(v>=0 for v in y+z):continue
        Y=z[:]
        for t,v in zip(TT,y):
            for j in t:Y[j]+=v
        if all(v>=1 for v in Y) and sum(x)==2*sum(y)+sum(z):return (x,y,z) if dual else x
    raise AssertionError(("LP rational reconstruction",n,len(TT),-res.fun,
                          max((1-v for v in Y)),sum(x)-2*sum(y)-sum(z)))

def extract(n,beat,cyc,arc,x):
    remaining=set(range(n)); levels=[]
    def xpair(u,v):return x[arc(u,v)]
    budget=F(n*n//3)-sum(x)
    assert 0<=budget<F(1,2)
    spent=F(0)
    origin={}
    while len(remaining)>=3:
        def wt(t):return sum(xpair(u,v) for u,v in combinations(t,2))
        Q=max(combinations(sorted(remaining),3),key=lambda q:(wt(q),q))
        a,b,c=Q;s=wt(Q)
        assert s>F(5,2) and cyc(*Q)
        S=[a,b,c] if beat(a,b) else [a,c,b]
        d={w:F(2)-sum(xpair(w,v) for v in S) for w in remaining-set(Q)}
        assert all(v>=0 for v in d.values())
        spent+=3-s+sum(d.values())
        P={v:i for i,v in enumerate(S)}
        for w,dw in d.items():
            ids=[i for i in range(3) if beat(w,S[(i+1)%3]) and beat(S[(i+2)%3],w)]
            assert len(ids)==1
            i=ids[0];P[w]=i
            assert all(1-xpair(w,S[j])<=dw+3-s for j in range(3) if j!=i)
        if not levels:
            origin=P.copy()
        else:
            perm={P[v]:origin[v] for v in S}
            assert len(set(perm.values()))==3
            assert all(origin[v]==perm[P[v]] for v in remaining)
        levels.append((S,d,F(3)-s))
        remaining.difference_update(Q)
    assert spent+(len(remaining)**2//3)-sum(xpair(a,b) for a,b in combinations(remaining,2))==budget
    if len(remaining)==2:
        u,v=sorted(remaining)
        assert origin[u]!=origin[v]
    if levels:
        D=Counter(origin.values())
        assert len(D)==3 and max(D.values())-min(D.values())<=1

def cases(raw):
    used=set()
    for line in raw.read_text().splitlines():
        n,C=json.loads(line)
        for c in C:
            yield n,c,"all_unlabelled"
    gen=random.Random(20270102)
    for n in range(8,16):
        E=list(combinations(range(n),2))
        for _ in range(50):
            yield n,gen.getrandbits(len(E)),"sample"
        for i in range(25):
            P=[u%3 for u in range(n)]
            if i%3==2:
                C=Counter(P)
                src=min(C,key=lambda j:(C[j],j))
                dst=max((j for j in C if j!=src),key=lambda j:(C[j],-j))
                P[P.index(src)]=dst
            within=gen.getrandbits(len(E))
            ED={e:j for j,e in enumerate(E)}
            c=enc(n,E,lambda a,b:((P[b]-P[a])%3==1) if P[a]!=P[b] else (within>>ED[a,b]&1))
            if i%3==1:
                j=gen.choice([j for j,(u,v) in enumerate(E) if P[u]!=P[v]])
                c^=1<<j
            yield n,c,("cyclic","single_flip","imbalanced")[i%3]

def main():
    p=argparse.ArgumentParser()
    p.add_argument("jsonl",type=Path)
    a=p.parse_args()
    total=Counter(); gaps=defaultdict(Counter); witness={}
    for n,c,k in cases(a.jsonl):
        E,beat,cyc,idx,TT=problem(n,c)
        try:x=lp_exact(n,E,TT)
        except AssertionError as e:raise AssertionError((n,c,k)) from e
        near=F(n*n//3)-sum(x)
        b=balanced(n,beat,cyc)
        assert (near==0)==b and (b or near>=F(1,2))
        total[k]+=1
        total["exact_optima"]+=1
        gaps[n][str(near)]+=1
        if near:
            if n not in witness or near<F(witness[n][0]):witness[n]=[str(near),c,k]
        if b and n>=3:
            for t in (F(1,8),F(49,100)):
                h=F(n*n//3)-F(2,3)*len(E)
                if h<=t:
                    continue
                z=(h-t)/h
                mix=[z*u+(1-z)*F(2,3) for u in x]
                assert F(n*n//3)-sum(mix)==t
                assert all(sum(mix[i] for i in U)<=2 for U in TT)
                extract(n,beat,cyc,idx,mix)
                total["exact_positive_defect_extractions"]+=1
    print(json.dumps(dict(totals=total,by_order={n:dict(a) for n,a in sorted(gaps.items())},
                          smallest_sample_gaps=witness),sort_keys=True))
if __name__=="__main__":main()
