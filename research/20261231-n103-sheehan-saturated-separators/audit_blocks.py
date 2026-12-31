from itertools import combinations
def graph(m,u,v):
 n=5*m
 V=lambda i,j:5*(i%m)+j
 E=lambda a,b:tuple(sorted((a,b)))
 R={E(i,(i+1)%n) for i in range(n)}
 L=set()
 for i in range(m):
  L|={E(V(i,1),V(i,3)),E(V(i,2),V(i,4)),E(V(i,4),V(i+u,1)),E(V(i+v,0),V(i,2)),E(V(i+v,0),V(i+u,3))}
 return n,R,L
def weak(n,R,L):
 G=[[] for _ in range(n)]
 for a,b in L:G[a]+=[b];G[b]+=[a]
 cl=[tuple([x+1 for x in range(n)])]
 for x,y in R:
  cl += [(-x-1,-y-1),(-x-1,*[v+1 for v in G[y]]),(-y-1,*[v+1 for v in G[x]])]
 nodes=0
 def dfs(pos,neg):
  nonlocal nodes
  nodes+=1
  while 1:
   grow=False; cand=None
   for c in cl:
    U=[]
    for v in c:
     z=1<<(abs(v)-1)
     if (v>0 and pos&z) or (v<0 and neg&z):break
     if not (pos|neg)&z:U.append(v)
    else:
     if not U:return None
     if len(U)==1:
      x=U[0];z=1<<(abs(x)-1)
      if x>0:pos|=z
      else:neg|=z
      grow=True
     elif cand is None or len(U)<len(cand):cand=U
   if not grow:break
  if cand is None:return pos
  v=cand[0];z=1<<(abs(v)-1)
  if v<0:
   a=dfs(pos,neg|z)
   return a if a is not None else dfs(pos|z,neg)
  a=dfs(pos|z,neg)
  return a if a is not None else dfs(pos,neg|z)
 return dfs(0,0), nodes
def connected(n,E,U):
 S=(1<<n)-1-U
 A=[0]*n
 for a,b in E:A[a]|=1<<b;A[b]|=1<<a
 q=S&-S; seen=q
 while q:
  t=q&-q;q-=t
  w=A[t.bit_length()-1]&S&~seen;seen|=w;q|=w
 return seen==S

def cycle_ok(n,Es,sequence):
 assert sorted(sequence)==list(range(n))
 E={tuple(sorted((a,b))) for a,b in zip(sequence,sequence[1:]+sequence[:1])}
 assert E<=Es and len(E)==n
 return frozenset(E)
for m in (3,4,5,6,7,8,9,11):
 n,R,L=graph(m,1,0)
 E=R|L
 assert not R&L and len(E)==2*n
 assert all(sum(x in e for e in E)==4 for x in range(n))
 # Independent weak-CID encoding in clauses and DPLL.
 w,num=weak(n,R,L)
 assert w is None
 for k in range(4):
  for X in combinations(range(n),k):
   assert connected(n,E,sum(1<<i for i in X))
 # Remove all 4 neighbours of one vertex -> exact upper bound on vertex connectivity.
 N={v if u==0 else u for u,v in E if 0 in (u,v)}
 assert len(N)==4 and not connected(n,E,sum(1<<i for i in N))
 # Check each exact green component, in independent order starting at anchors.
 for i in range(m):
  j=(i+1)%m
  seq=[5*i,5*i+2,5*i+4,5*j+1,5*j+3]
  assert {tuple(sorted(x)) for x in zip(seq,seq[1:]+seq[:1])}<=L
 SS=set(range(0,n,5))
 M={(5*i+1,5*i+3) for i in range(m)}|{(5*i+2,5*i+4) for i in range(m)}
 assert M<=L and sorted(v for e in M for v in e)==[v for v in range(n) if v not in SS]
 assert all(a//5==b//5 for a,b in M)
 cycles=set()
 for mask in range(1<<m):
  seq=[5*i+x for i in range(m) for x in ([0,1,3,2,4] if mask>>i&1 else [0,1,2,3,4])]
  cyc=cycle_ok(n,E,seq)
  assert cyc not in cycles;cycles.add(cyc)
 print(f"m={m}, n={n}, weak UNSAT in {num} nodes; all <=3 vertex deletions connected;"
       f" matching in red segments; {len(cycles)} explicit different edge sets")
print("PASS")
