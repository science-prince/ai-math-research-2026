#!/usr/bin/env python3
"""Independent whole-graph check of the degree-type/pointed correction.
Usage: python3 -B direct.py [max_core=9]; no dependencies besides census.py.
"""
from collections import Counter,defaultdict
from functools import lru_cache
import json,sys
from census import cantri,edge,tri,patches,configs,pedges,make_cores

def stellate(F,empty,patch,N):
    kill={i for ids,p in patch for i in ids}
    full=[f for i,f in enumerate(F) if i not in kill]
    pp=[f for f in full if f not in empty]+[p for ids,p in patch]
    m=N-len(pp)
    out=list(empty)
    for i,p in enumerate(pp):
        out.extend(tri(m+i,a,b) for a,b in pedges(p))
    assert len(out)==2*N-4
    return out

def mark_types(F,m,k):
    # Direct true independence count, not assumed from the exchange theorem.
    n=m+k; A=[0]*n
    for f in F:
        for a,b in pedges(f): A[a]|=1<<b;A[b]|=1<<a
    masks=[];R=(1<<n)-(1<<m)
    def loop(used,restr,rest):
        x=used| (R&~restr)
        c=x.bit_count()
        assert c<=k
        if c==k:
            typ=tuple(sorted(A[i].bit_count() for i in range(n) if x>>i&1 and A[i].bit_count()>3))
            masks.append(typ)
        # Store every one of the independent subsets of the m-vertex core exactly once.
        while rest:
            a=rest&-rest;rest-=a; j=a.bit_length()-1
            loop(used|a,restr|A[j],rest&~A[j])
    loop(0,0,(1<<m)-1)
    assert 1<=len(masks)<=2
    assert len(set(masks))==len(masks)
    typ={(): "TT",(4,):"QT",(4,4):"QQ",(5,):"P"}
    return tuple(sorted(typ[t] for t in masks))

def pointed_full(C,N):
    seen=set();m=(N+3)//3
    assert N==3*m-3
    for F in C:
        for f in F:
            for a,b in pedges(f):
                faces=list(F)
                for i,t in enumerate(g for g in F if g!=f):
                    faces.remove(t);faces.extend(tri(m+i,x,y) for x,y in pedges(t))
                faces.remove(f);y=N-2; x=N-1
                feet=[tri(y,a,b)]
                faces.extend(tri(y,u,v) for u,v in pedges(f))
                faces.remove(feet[0]);faces.extend(tri(x,u,v) for u,v in pedges(feet[0]))
                seen.add(cantri(faces,N))
    return seen

def hamilton(F,n,reverse=False):
    adj=[0]*n
    for f in F:
        for a,b in pedges(f):adj[a]|=1<<b;adj[b]|=1<<a
    start=min(range(n),key=lambda i:adj[i].bit_count()); todo=((1<<n)-1)^(1<<start)
    if not reverse:
        @lru_cache(None)
        def search(v,mask):
            if not mask:return bool(adj[v]>>start&1)
            nxt=adj[v]&mask
            while nxt:
                u=nxt&-nxt;nxt^=u
                if search(u.bit_length()-1,mask^u):return True
            return False
        return search(start,todo)
    # Second implementation: reachable-ending sets for subsets, iterating masks.
    E=[0]*(1<<n);E[1<<start]=1<<start
    for s in range(1<<n):
        x=E[s]
        while x:
            a=x&-x;x^=a
            z=adj[a.bit_length()-1]&~s
            while z:
                b=z&-z;z^=b
                E[s|b]|=b
    return bool(E[-1]&adj[start])

def run(mx):
    C=make_cores(mx)
    for m in range(6,mx+1):
        N=3*m-6;k=2*m-6
        db={};actual={};raw=0
        for F in C[m]:
            D,H=patches(F)
            for typ,s,v,p in configs(F,D,H,2):
                out=stellate(F,v,p,N); raw+=1
                code=cantri(out,N)
                if code not in db:
                    db[code]=set()
                    actual[code]=mark_types(out,m,k)
                db[code].add(typ)
        assert all(tuple(sorted(v))==actual[k] for k,v in db.items())
        dd={k for k,v in db.items() if len(v)==2}
        assert all(db[k]=={"TT","QT"} for k in dd)
        D=pointed_full(C[m-1],N)
        assert dd==D
        res={"N":N,"raw":raw,"classes":len(db),"double":len(dd),
             "type_sets":sorted((list(s),c) for s,c in Counter(actual.values()).items())}
        if N==12:
            a=[hamilton(f,N) for f in db]
            b=[hamilton(f,N,True) for f in db]
            assert a==b
            res["nonHamiltonian"]=len(a)-sum(a)
        print(json.dumps(res,sort_keys=True),flush=True)
if __name__=="__main__":run(int(sys.argv[1]) if len(sys.argv)>1 else 9)
