#!/usr/bin/env python3
"""Exact private-pair tie parity from interlacement and literal retained cycles."""
from random import Random
from itertools import combinations, product
from json import dumps

def indices(w,r):
    p=[[i for i,x in enumerate(w) if x==j] for j in range(r)]
    assert all(len(a)==2 for a in p)
    return p

def interlace(w,modes):
    r=len(modes);p=indices(w,r);A=[0]*r
    for i,(a,b) in enumerate(p):
        for j,(c,d) in enumerate(p):
            if (i==j and modes[i]) or a<c<b<d or c<a<d<b:A[i]|=1<<j
    return A

def rank(A,S):
    A=[m&S for i,m in enumerate(A) if S>>i&1]
    piv={}
    for a in A:
        while a:
            t=a.bit_length()-1
            if t in piv:a^=piv[t]
            else:piv[t]=a;break
    return len(piv)

def rings(w,modes,S):
    # one retained ring interval survives between consecutive marked cuts,
    # and at each switch four distinct endpoints of two cuts interact.
    r=len(modes)
    n=4*r;parent=list(range(n))
    def root(x):
        while parent[x]!=x:x=parent[x]
        return x
    def e(a,b):parent[root(a)]=root(b)
    for i in range(2*r):e(2*i+1,(2*i+2)%n)
    for i,(a,b) in enumerate(indices(w,r)):
        a*=2;b*=2
        if not S>>i&1:e(a,a+1);e(b,b+1)
        elif modes[i]:e(a,b);e(a+1,b+1)
        else:e(a,b+1);e(a+1,b)
    return len(set(map(root,range(n))))

def audit(w,modes):
    r=len(modes);A=interlace(w,modes);N=1<<r
    cs=[]
    for S in range(N):
        c=rings(w,modes,S) if r else 1
        assert c==1+S.bit_count()-rank(A,S)
        if c==1:cs.append(S)
    assert len(cs)%2==int(rank([m^(1<<i) for i,m in enumerate(A)],N-1)==r)
    return cs

R=Random(58129); subsets=0;yes=0
for trial in range(256):
    r=1+R.randrange(9)
    w=list(range(r))*2;R.shuffle(w);m=[R.randrange(2) for _ in range(r)]
    subsets+=1<<r
    yes+=len(audit(w,m))%2
print(dumps({"sampledWords":256,"exactToggleAudits":subsets,"oddWords":yes}))

# Three four-edge switches. Every single switch disconnects, but the
# two pairs of adjacent interlacement labels preserve Hamiltonicity.
w=[0,1,0,2,1,2];modes=[0,0,0];ncore=18
assert audit(w,modes)==[0,3,6]
D={2*k for k in range(len(w))}
U=[0]
for j in range(ncore-1):U.append(U[-1]+1+(j in D))
M=[]
for a,b in indices(w,3):
    a*=2;b*=2
    M.extend([[U[a],U[b+1]],[U[a+1],U[b]]])
M.extend([[U[12+i],U[15+i]] for i in range(3)])
n=U[-1]+1
assert n==24
A=[[] for _ in U]
idx={p:i for i,p in enumerate(U)}
def append(i,j,h,w):
    A[i].append((j,h,w));A[j].append((i,h,w))
for i in range(ncore-1):
    append(i,i+1,-1,U[i+1]-U[i])
for h,(p,q) in enumerate(M):append(idx[p],idx[q],h,2)
res=[];best=[]
def visit(i,s,dist,path):
    global best
    if i==ncore-1:
        if s==(1<<ncore)-1:
            res.append(dist-(n-1))
            if len(path)>len(best):best=path[:]
        return
    for j,h,w in A[i]:
        if s>>j&1:continue
        if h>=0:seg=[n+h,U[j]]
        else:
            b=1 if j>i else -1
            seg=list(range(U[i]+b,U[j]+b,b))
        visit(j,s|1<<j,dist+w,path+seg)
visit(0,1,0,[0])
assert len(res)%2==0 and res.count(0)==3 and min(res)>=0 and max(res)>0
RROWS=[set(a) for a in M]
for j,row in enumerate(RROWS):
    q=next(x for x in range(2,n-2) if all(abs(x-y)>1 for y in row))
    row.add(q)
O=[x for x in range(n) if x not in U]
assert O==[1,4,7,10,13,16]
RROWS.extend([{1,7,13},{4,10,16},{0,3,23}])
assert all(len(row)==3 and all(y+1 not in row for y in row) for row in RROWS)
assert min(sum(p in row for row in RROWS)+(1 if p in [0,n-1] else 2) for p in range(n))==3
assert len(best)==len(set(best)) and best[0]==0 and best[-1]==n-1
adj=lambda a,b: abs(a-b)==1 if max(a,b)<n else (min(a,b)<n and min(a,b) in RROWS[max(a,b)-n])
assert all(adj(a,b) for a,b in zip(best,best[1:]))
print(dumps({"literalSpine":n,"switchWord":w,"D":sorted(D),"retained":U,"hubPairs":M,"rows":[sorted(r) for r in RROWS],
 "gains":sorted(res),"witness":best}))
