"""Exact integer replay; no official validation. Stage t means snapshot before offers born at t+1."""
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

def seed_reset(M,H):
 h=M//2
 for p,d in (((2*h,h),(1,0)),((h,2*h),(0,1))):
  u=p[0]-d[0],p[1]-d[1]
  yield p,u
def reset(M,H):
 seeds=list(seed_reset(M,H))
 G={e(p,u) for p,u in seeds}
 neigh=defaultdict(set)
 for p,u in seeds:
  neigh[p].add(u);neigh[u].add(p)
 front={p for p,u in seeds}
 for t in range(M,2*M+1):
  ad=defaultdict(list); free=set()
  for p in front:
   if not active(p) or (t>M and sum(p)<=H) or len(neigh[p])!=1:continue
   u=next(iter(neigh[p]))
   for dx,dy in dirs(u,p):
    q=p[0]+dx,p[1]+dy
    g=e(p,q)
    if g in G or (dx and dy and x(p,q) in G):continue
    free.add(g);ad[p].append(q)
  new={g for g in free if g[0][0]==g[1][0] or g[0][1]==g[1][1] or x(*g) not in free}
  yield t,new,ad
  G |= new
  front=set()
  for p,q in new:
   neigh[p].add(q);neigh[q].add(p);front.update((p,q))

def verify(T):
 checks=edges=zero=term=termE=pairs=0
 for t,G,n,tip,stuck,new in grow(T):
  if t < 2:continue
  M=1<<(t.bit_length()-1)
  H=3*(M//2)
  if t==M: 
   if t>2:
    pt,pnew,praw=next(old)
    assert pt==t and pnew==new and praw==tip
    assert set(praw)=={(M,M//2),(M//2,M)}
    term+=1;termE+=len(pnew)
   zero+=1
   old=reset(M,H)
  tt,nn,rr=next(old)
  assert t==tt and nn==new,(t,tt,nn^new)
  assert min(map(sum,[p for pq in nn for p in pq]))>=H-1
  assert tip==rr,(t,tip,rr)
  checks+=1;edges+=len(new)
  U=2*M
  if U>=16 and t==U-5:
   th=(3*t+1)//2
   a=t//2
   get=lambda j:(a+j,2*a-j)
   for q in range(U//8-1):
    p,p2=get(4*q+2),get(4*q+3)
    assert sum(p)==th-2 and sum(p2)==th-2
    assert p in tip and p2 in tip
    assert set(tip[p])==set(tip[p2])=={(p[0]+1,p[1]),(p[0],p[1]-1)}
    after={}
    for v in tip[p]:
     assert e(p,v) in new and e(p2,v) in new
    pairs+=1
 print('reset trials',zero,'stages',checks,'edges',edges)
 print('terminal trials',term,'terminal comparison edges',termE,'two-sided extinction pairs',pairs)
if __name__=='__main__':
 verify(2048)
