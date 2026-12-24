from itertools import groupby,product
from functools import lru_cache
def f(a):return tuple(len(list(g)) for _,g in groupby(a))
def R(a):return 0 if len(a)==1 else 1+R(f(a))
def reduceq(Q):
 d={}
 def find(x):
  if x not in d:d[x]=x
  if d[x]!=x:d[x]=find(d[x])
  return d[x]
 for x,y,h in Q:
  if h:d[find(x)]=find(y)
 if any(not h and find(x)==find(y) for x,y,h in Q):return None
 return tuple(sorted(set(tuple(sorted((x,y)))+(h,) for x,y,h in Q if x!=y)))
@lru_cache(50000)
def enc(x,a,m):
 i=0
 while i<len(x) and x[i]==a:i+=1
 return (m+i,)+f(x[i:])
def poss(Q):
 seen=set()
 def dfs(Q):
  Q=reduceq(Q)
  if Q is None or Q in seen:return False
  seen.add(Q)
  if all((R(x)==R(y))==h for x,y,h in Q):return True
  X={v for x,y,h in Q for v in (x,y)}
  N=max(map(len,X))
  for a in {v[0] for v in X}|{0}:
   for m in range(1,N+2):
    if dfs(tuple((enc(x,a,m),enc(y,a,m),h) for x,y,h in Q)):return True
  return False
 return dfs(Q)
def explore(T,Q,route):
 global visited
 visited+=1
 tracks.append(route)
 b=next((i for i,k in enumerate(route) if k!=1),len(route))
 assert len(route)<=7 and b<=2 and sum(k+1 for k in route[b:])<=[16,16,5][b]
 for k in (1,2,3,4):
  U=T[:-1]+(T[-1]+1,) if k==1 else T+(k-1,1)
  A=[T]+[T+(t,) for t in range(1,k+1)]
  Q1=Q+[(A[i-1],A[i],i==k) for i in range(1,k+1)]+[(A[-1],U,False)]
  if poss(Q1):explore(U,Q1,route+(k,))
for j in range(1,6):
 visited=0;tracks=[];explore((j,),[],())
 print(j,visited,max(map(len,tracks)),max((sum(k+1 for k in t),t) for t in tracks))
 for b in range(3):
  L=[t for t in tracks if (t+(0,)).index(next(x for x in t+(0,) if x!=1))==b]
  if L:print(b,max((sum(k+1 for k in t[b:]),t) for t in L))
def comp(n):
 if n==0:yield ()
 for i in range(1,n+1):
  for s in comp(n-i):yield s+(i,)
def length(T,d):
 t=0
 for _ in range(100):
  a=R(T)
  for k in (1,2,3,4):
   b=R(T+(k,))
   if a==b:break
   a=b
  else:raise ValueError
  if k==1:T=T[:-1]+(T[-1]+1,)
  else:T=T+(k-1,1);d=2
  if R(T)==a:return t+k
  t+=d+k-1
 raise ValueError
for e in range(9):
 for d in [max(11,19-e)]:
  L=[(length(f(P+(d,)),d),P,0) for P in comp(e)]
  L+=[(d-t+length(f(P+(d,d)),d),P,t) for t in range(1,e+1) for P in comp(e-t) if R(P+(d,t))!=R(P+(d,d))]
  print(e,d,len(L),max(L),3*(d+e)-18)
  assert max(L)[0]<=3*(d+e)-18
