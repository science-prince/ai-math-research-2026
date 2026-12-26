
import json,sys,math,itertools,time
a=json.loads(sys.argv[1]);L=a['L']+[5013];H=a['H']+[5013];W=a['W'];Q=a['opt'];C=10**6
S=10**15;K=3141592653
def coscheck(a,b,u):
 if b-a>=2000:
  assert u==0
  return
 u0=(K*u)**2
 P=40320*S**8-20160*S**6*u0+1680*S**4*u0**2-56*S**2*u0**3+u0**4
 assert 2*a*b*P <=40320*S**8*(a*a+b*b-4000000), (a,b,u)
def sincheck(b,u):
 if u==500000:return
 X=K*u;Y=X*X
 z=X*(5040*S**6-840*S**4*Y+42*S**2*Y*Y-Y**3)
 assert b*z>=2000*5040*S**7
def lows(a,b,u):
 if not u:return
 z=(3141592654*u)**2
 assert (360*S**4*z-30*S**2*z*z+z**3)*a*b <= 360*S**6*(4*10**6-(b-a)**2)
coscheck(H[6],5013,a['up'])
for i,j in itertools.combinations(range(8),2):
 c,d=(i+1)%8,(j+1)%8
 assert W[c][d]==W[d][c]
 lows(L[i],H[j],W[c][d])
 lows(min(H[i],H[j]),H[j],W[c][d])
assert W[0][0]==127850
lows(5013,5013,W[0][0])
urows=0
for i in range(6):
 for j in range(i+1,8):
  q=Q[i][j]
  if H[j]**2-L[i]**2<=4000000 or L[j]-H[i]>2000:
   assert q==-1
  else:
   b=max(L[j],math.isqrt(4000000+L[i]**2))
   if b*b-H[i]**2>=4000000: coscheck(H[i],b,q)
   else: sincheck(b,q)
   urows+=1

nodes=0;leaves=0;contact_tries=0;blocked=[];witness_only=[];separate_both=[]
def close(A):
 D=[r.copy() for r in A];n=len(D)
 for k in range(n):
  row=D[k]
  for i in range(n):
   v=D[i][k]
   dr=D[i]
   for j in range(n):
    t=v+row[j]
    if t>dr[j]:dr[j]=t
   if dr[i]>0:return None
 return D
def matrix(P):
 A=[[0 if i==j else W[x][y]-(C if i>j else 0) for j,y in enumerate(P)] for i,x in enumerate(P)]
 A[P.index(7)][0]=max(A[P.index(7)][0],-a['up'])
 return A

def check_contacts(P,D):
 global contact_tries
 records=[]
 for i in range(6):
  f=P.index(i+1); opts=[]
  for j in range(i+1,8):
   q=Q[i][j]
   if q<0:continue
   for t,l in enumerate(P):
    if l!=(j+1)%8:continue
    u,v=sorted([f,t])
    if D[u][v]<=q:opts.append((v,u,-q,j))
    if D[v][u]<=q-C:opts.append((u,v,C-q,j))
  if not opts:
   blocked.append(i)
   return False
  records.append(opts)
 ix=sorted(range(6),key=lambda i:len(records[i]))
 def rec(k,D):
  global contact_tries
  contact_tries+=1
  if k==len(ix): return True
  for f,t,v,j in records[ix[k]]:
   if D[f][t]>=v:
    if rec(k+1,D):return True
   else:
    A=[r.copy() for r in D];A[f][t]=v
    Z=close(A)
    if Z is not None and rec(k+1,Z):return True
  return False
 v=rec(0,D)
 if not v:separate_both.append(P)
 return v

beg=time.monotonic()
def dfs(P,m):
 global nodes,leaves
 nodes+=1
 if time.monotonic()-beg>8:raise RuntimeError('independent pilot cap')
 D=close(matrix(P))
 if D is None:return False
 if m==7:
  leaves+=1
  return check_contacts(P,D)
 for i in range(1,len(P)+1):
  if dfs(P[:i]+[m]+P[i:],m+1):return True
 return False

Ans=dfs([0,7,0,0,0,0,0,0],1)
assert not Ans
assert leaves>0
print(json.dumps({'angular_insertions_fixed_rank':nodes,'pinned_relaxation_feasible_orders':leaves,'local_empty_blocker_ranks':blocked,'joint_vs_separate_failures':len(separate_both),'exact_contact_assignment_states':contact_tries,'upper_Taylor_checks':urows+1}))
