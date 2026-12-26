
import json,sys
A=json.loads(sys.argv[1]); W=A["W"];L=A["L"];H=A["H"];root=A["node"];C=1000000;D=10**15;T=3141592654
rows=0
def ok(a,b,k):
 global rows
 if not k:return
 assert 0<a<=b and 0<k<C and k*T <3141592653*C
 z=(k*T)**2
 assert (360*D**4*z-30*D**2*z*z+z**3)*(a*b) <= 360*D**6*(4000000-(b-a)**2)
 rows+=1
ok(5013,5013,W[0][0])
for i in range(1,8):
 for j in range(i+1,9):
  v=0 if j==8 else j
  hi=H[j-1] if j<8 else 5013
  assert W[i][v]==W[v][i]>=0
  ok(L[i-1],hi,W[i][v])
  ok(min(H[i-1],hi),hi,W[i][v])
nodes=0;cuts=0;covered=0;minmargin=10**12;maxdepth=0
def run(P,R,N,d):
 global nodes,cuts,covered,minmargin,maxdepth
 nodes+=1;maxdepth=max(maxdepth,d)
 x,paths,K=N
 assert x in R and len(set(y for y,_ in K))==len(K)
 assert all(1<=g<=len(P) for g,_ in K)
 assert all(T and len(set(T))==len(T) and min(T)>=0 and max(T)<len(P) for T in paths)
 cuts+=len(paths)
 children=dict(K)
 for g in range(1,len(P)+1):
  Q=P[:g]+[x]+P[g:]
  if g in children:
   run(Q,[y for y in R if y!=x],children[g],d+1)
  else:
   M=[]
   for p in paths:
    t=[g]+[j+int(j>=g) for j in p]
    assert len(set(t))==len(t)
    g0=sum(W[Q[i]][Q[j]]-(C if i>j else 0) for i,j in zip(t,t[1:]+t[:1]))
    M.append(g0)
   assert M and max(M)>0
   minmargin=min(minmargin,max(M));covered+=1
run([0,7]+[0]*6,list(range(1,7)),root,0)
assert nodes==101 and cuts==438 and covered==982
print(json.dumps(dict(rows=rows,nodes=nodes,stored_paths=cuts,explicitly_covered_insertion_positions=covered,minimum_maximum_margin=minmargin,maxdepth=maxdepth),sort_keys=True))
