# Exact signed-XOR boundary quotient bridge; arbitrary integers, no word truncation.
import itertools,random,hashlib,json,time
REF={0:0,1:1}
for j in range(2,37):REF[j]=(REF[j-1]^j)-REF[j-2]
for j in range(-1,-14,-1):REF[j]=(REF[j+1]^(j+2))-REF[j+2]
assert [REF[j] for j in (-13,-12,-2,-1,0,36)]==[0]*6
assert max(map(abs,REF.values()))<128
def phys(B,M,X,Y):
 a={0:M*X,1:1+M*Y}
 for j in range(2,37):a[j]=(a[j-1]^(B+j))-a[j-2]
 for j in range(-1,-14,-1):a[j]=(a[j+1]^(B+j+2))-a[j+2]
 return a
def F(z,N,j,M):
 # j is index of incoming value, mask offset j+1; floor divisions are Euclidean for M>0.
 q=REF[j]//M;t=(j+1)//M
 return ((z+q)^(N+t))-(q^t)
def transfer(M,N,X,Y):
 w={0:X,1:Y}
 for j in range(2,37):w[j]=F(w[j-1],N,j-1,M)-w[j-2]
 for j in range(-1,-14,-1):w[j]=F(w[j+1],N,j+1,M)-w[j+2]
 return w
def closed_minus(N,Y):
 assert N&1
 if Y%2==0:return 0
 p=(N-1)//2;y=(Y-1)//2;T=(N^p)-y
 if T==0:return 2*N
 r=(T&-T).bit_length()-1;q=p% (1<<r);b=p>>r&1
 return 2*(1+2*q-b*(1<<(r+1)))
def root(M,N,Y,j):
 x=0
 for _ in range(N.bit_length()+1):x-=transfer(M,N,x,Y)[j]
 assert transfer(M,N,x,Y)[j]==0
 return x
def digestrec(M,N,X,Y):
 B=M*N;a=phys(B,M,X,Y);w=transfer(M,N,X,Y)
 assert all(a[j]==REF[j]+M*w[j] for j in REF)
 assert (a[-2]==0)==(Y==0)
 assert (a[-13]==0)==(a[-1]==0)==(a[2]==3)==(X==(Y^N))
 assert abs(w[36]-X)<=24*N and abs(w[-12]-X)<=8*N
 L=1<<N.bit_length();rx=X%L;ry=Y%L;low=transfer(M,N,rx,ry)
 for j in (-12,0,36):
  assert w[j]==low[j]+X-rx
  assert (a[j]==0)==(X==rx-low[j])
 rh=[root(M,N,Y,j) for j in (-12,0,36)]
 assert all((a[j]==0)==(X==rho) for j,rho in zip((-12,0,36),rh))
 assert abs(rh[0])<=8*N and abs(rh[2])<=24*N
 # Direct contraction test for all sign/size patterns, separate from fixed point conclusion.
 v=(abs(X)+abs(Y)+N)%16;sh=1<<v
 changed=transfer(M,N,X+sh,Y-3*sh)
 for j in (-12,0,36):assert (((X+sh)-changed[j])-(X-w[j]))%(2*sh)==0
 # sharper negative offset and adaptive valuation at odd high mask
 if N&1:
  V=(X^N)-Y;U=(V^N)-X
  assert (a[-12]==0)==(w[-3]==0)==(X==(V^N)-((V-1)^(N-1)))
  assert rh[0]==closed_minus(N,Y)
  assert (rh[0]==0)==(Y%2==0)
  if Y%2:assert rh[0]%4==2 and abs(rh[0])<=2*N
  assert rh[2]%8==4
 return [M,N,str(X),str(Y),[str(a[j]) for j in (-13,-12,-2,-1,0,1,2,36)],[str(rx-low[j]) for j in (-12,0,36)],[str(z) for z in rh]]
rows=[];s=time.monotonic()
# All combinations of small signed states and masks; then deterministic wide sign cases.
for M in (128,256,1024):
 for u in range(1,17):
  N=3*u
  for X,Y in itertools.product(range(-10,11),repeat=2):rows.append(digestrec(M,N,X,Y))
for i in range(1,1501):
 M=1<<(7+i%12);N=3*((i*7919)%(1<<27)+1)
 X=((i*1000000000037)%(1<<59))*(-1 if i&1 else 1);Y=((i*i*1000000000000037)%(1<<60))*(-1 if i&2 else 1)
 rows.append(digestrec(M,N,X,Y))
 # Construct exact boundary conditions, not just random nonzero cases.
 rows.append(digestrec(M,N,Y^N,Y))
 rows.append(digestrec(M,N,X,0))
table=[]
for N in (1,3,5,7):
 for Y in range(8):
  cc=[X for X in range(8) if transfer(256,N,X,Y)[36]%8==0]
  assert cc==[4];table.append([N,Y,cc[0]])
print('MOD8',len(table),'allRoot4','sha',hashlib.sha256(json.dumps(table,separators=(',',':')).encode()).hexdigest(),flush=True)
print('SYNTHETIC',len(rows),'sha',hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),'elapsed',time.monotonic()-s,'EXIT_OK')
# Genuine complete scan and actual R3 classes in the accessible range, no new universal claim.
p0={0,36,1179684,1966068,1966080,2359332,3375360,3538980,4161792,5505012,5505024,5898228,5898240,6291444}
p1={983038,1572862,2555902,3145726}
p2={49139,380915,933875,1413107,1622003,3145715}
LIMIT=3*(1<<22)
targets=[]
for n in range(3145729,LIMIT+1):
 r=n%6291456;s=n%3145728
 if r in p0:
  j=n%768
  if j==756:j=-12
  assert j in (-12,0,36)
  targets.append((n,0,n-j,j))
 elif s in p1:targets.append((n,1,n+2,-2))
 elif s in p2:targets.append((n,2,n+13,-13))
needed={n for n,_,_,_ in targets}|{B+i for _,_,B,_ in targets for i in (0,1)}
a,b=0,1;vals={};zeros=[0]
for n in range(2,max(needed)+1):
 a,b=b,(b^n)-a
 if n in needed:vals[n]=b
 if b==0:zeros.append(n)
actual=[]
for n,phase,B,j in targets:
 M=B&-B;assert B%(3*M)==0 and M>=256
 X=vals[B]//M;Y=(vals[B+1]-1)//M;assert vals[B]%M==0 and vals[B+1]%M==1
 N=B//M;w=transfer(M,N,X,Y)
 assert vals[n]==REF[j]+M*w[j]
 assert vals[n]!=0
 if phase==0:
  rho=root(M,N,Y,j);assert (vals[n]==0)==(X==rho)
  if j==-12:assert rho==closed_minus(N,Y) and (rho==0)==(Y%2==0) and abs(rho)<=2*N
  if j==36:assert rho%8==4
 elif phase==1:assert (vals[n]==0)==(Y==0)
 else:assert (vals[n]==0)==(X==(Y^N))
 actual.append([n,phase,B,j,M,str(X),str(Y),str(vals[n])])
print('GENUINE',len(actual),'phaseCounts',[sum(x[1]==i for x in actual) for i in range(3)],'zeros',zeros,'sha',hashlib.sha256(json.dumps(actual,separators=(',',':')).encode()).hexdigest(),'EXIT_OK')
for x in actual:print('ACTUAL',json.dumps(x,separators=(',',':')))
