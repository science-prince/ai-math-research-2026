#!/usr/bin/env python3
from collections import defaultdict, Counter
D=((1,0),(1,1),(0,1),(-1,1),(-1,0),(-1,-1),(0,-1),(1,-1))
def e(p,q): return (p,q) if p<=q else (q,p)
def x(p,q): return e((p[0],q[1]),(q[0],p[1]))
def active(p): return p!=(0,0) and p[0]<=2*p[1] and p[1]<=2*p[0]
def dirs(u,p):
    d=p[0]-u[0],p[1]-u[1]
    i=D.index(d)
    return D[(i+1)%8],D[(i-1)%8]
def grow(T):
    init=e((0,0),(1,1))
    G={init}; neigh=defaultdict(set); frontier={(1,1)}
    neigh[(0,0)].add((1,1)); neigh[(1,1)].add((0,0))
    for t in range(1,T+1):
        free=set(); tips=defaultdict(list); stuck=[]
        for p in frontier:
            if not active(p) or len(neigh[p])!=1:continue
            u=next(iter(neigh[p]))
            for dx,dy in dirs(u,p):
                q=p[0]+dx,p[1]+dy
                if e(p,q) in G: raise AssertionError((t,u,p,q))
                if dx and dy and x(p,q) in G:
                    stuck.append((u,p,q));continue
                free.add(e(p,q));tips[p].append(q)
        new=set()
        for p,q in free:
            if p[0]!=q[0] and p[1]!=q[1] and x(p,q) in free: raise AssertionError(('simult',t,p,q))
            new.add((p,q))
        yield t,G,neigh,tips,stuck,new
        G|=new;frontier=set()
        for p,q in new:
            neigh[p].add(q); neigh[q].add(p);frontier.add(p);frontier.add(q)

def lf(a,j):return 0<=j<=a and a&j==j
stats=[0,0];sample=[[],[]]
for t,G,n,tip,stuck,new in grow(2048):
    a=t//2
    for p,opts in tip.items():
        top=(3*t+1)//2
        r=(top-sum(p))//2
        if not r:continue
        stats[t%2]+=1
        if not t%2:
            j=p[0]+r-a; bad=lf(a-1,j) or lf(a-1,j-1)
        else:
            j=p[0]+r-a-1; bad=lf(a,j)
        if bad and len(sample[t%2])<12:sample[t%2].append((t,p,r,j))
    if t in [256,512,1024,2048]:print('through',t,stats,sample,flush=True)
