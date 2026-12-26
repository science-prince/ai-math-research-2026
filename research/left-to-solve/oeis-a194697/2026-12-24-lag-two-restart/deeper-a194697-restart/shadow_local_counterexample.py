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

def literal(G,t):
 n=defaultdict(set)
 for p,q in G:n[p].add(q);n[q].add(p)
 raw=defaultdict(list)
 for p,adj in n.items():
  if len(adj)!=1 or not active(p):continue
  u=next(iter(adj))
  for dx,dy in dirs(u,p):
   q=p[0]+dx,p[1]+dy; g=e(p,q)
   if g in G or (dx and dy and x(p,q) in G):continue
   raw[p].append(q)
 gg={e(p,q) for p,qs in raw.items() for q in qs}
 gg={g for g in gg if g[0][0]==g[1][0] or g[0][1]==g[1][1] or x(*g) not in gg}
 return dict(raw), gg, n
def bad(t,G,raw):
 H=(3*t+1)//2; hit={}
 occ={v for g in G for v in g}
 for p in raw:
  s=H-sum(p)
  if s<0 or s%2:return False
  if s and (q:=(p[0]+s//2,p[1]+s//2)) in occ:hit[p]=q
 return hit
count=0
for t,G,n,tip,stuck,new in grow(129):
 if t%2==0 or t<9:continue
 a=t//2; H=(3*t+1)//2
 for j in range(1,a):
  if (j&a)==j or a&(j+1)!=j+1:continue
  for r in range(1,min(j,a-j)+(a//4)+1):
   p=(a+1+j-r,2*a+1-j-r)
   if p in n or not active(p):continue
   u=(p[0]-1,p[1]-1)
   if u not in n or x(p,u) in G:continue
   q=(p[0]+1,p[1])
   if q in n or not active(q):continue
   count+=1
   gg=G|{e(p,u)}; rr,aa,b=literal(gg,t)
   assert not bad(t,gg,rr)
   ff=gg|aa; sr,ss,nn=literal(ff,t+1)
   wh=bad(t+1,ff,sr)
   if wh and q in wh:
    print('counterexample',t,'edge',e(p,u),'new tip',q,'shadow',wh[q],'blocked_old',tuple(nn[q]),'candidate next',sr[q], 'e shape',len(G),'orig count', len(tip), 'modified count',len(rr))
    raise SystemExit(0)
print('none',count)
