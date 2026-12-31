
import random,time,json,hashlib,sys
from pathlib import Path
T=time.monotonic(); mixed=random.Random(77182367)
ref={-2:0,-1:0,0:0,1:1}
for i in range(2,39):ref[i]=(ref[i-1]^i)-ref[i-2]
for j in range(-3,-14,-1):ref[j]=(ref[j+1]^(j+2))-ref[j+2]
def true_local(N,X,Y):
 W={0:X,1:Y}
 for i in range(2,39):
  f=int(ref[i-1]<0)
  W[i]=((W[i-1]-f)^N)+f-W[i-2]
 for j in range(-1,-14,-1):
  i=j+2; q=ref[i-1]//128;tau=i//128
  W[j]=((W[j+1]+q)^(N+tau))-(q^tau)-W[j+2]
 return W
def image2(z,N):
  return (((z^N)-1)^N)+1-z
counts={}
digits = Path("ParityPoly.log").read_text() if len(sys.argv)==1 else sys.argv[1]
if digits.strip().startswith("TRIPLES "): digits=digits.strip().split()[1]
if len(digits)>513:
  vals={line.split()[1] for line in digits.splitlines() if line.startswith("TRIPLES ")}
  assert len(vals)==1
  digits=next(iter(vals))
assert len(digits)==513
for d in digits[21:]:counts[d]=counts.get(d,0)+1
assert counts=={'1':131,'2':138,'4':114,'7':109} and counts['1']+2*counts['2']==407
for i in range(10000):
 N=mixed.randrange(1,1<<100)|1; z=mixed.randrange(-(1<<110),1<<110)
 t=((N+1)&-(N+1)).bit_length()-1
 assert (image2(z,N)==2)==(z%(1<<t)!=(1<<t)-1)
 for typ in [1,2]:
  X=mixed.randrange(-(1<<25),1<<25)*2+(typ==1)
  Y=mixed.randrange(-(1<<25),1<<25)*2+(typ==2)
  W=true_local(N,X,Y)
  if typ==1:
   assert (W[-2]==0)==(W[4]==2)
  else:
   assert (W[-13]==0)==(W[38]==2) and (W[36]==0)==(W[21]==2)
 Q=true_local(N,2*N,(2*N)^N)
 assert Q[-12]==Q[-13]==0
 for delta in [2,4]:
  Q=true_local(N,2*N+delta,(2*N+delta)^N)
  assert Q[-13]==0 and Q[-12]!=0
for r in range(3,93):
 L=1<<r;N=L-1
 exact=true_local(N,4*N+8,5*N)
 assert exact[-13]==exact[36]==0
 for X in [4,4-4*L,4+12*L]:
  alt=true_local(N,X,X^N)
  assert alt[-13]==0 and alt[36]!=0
for t in range(2500):
 M=1<<mixed.randrange(1,9);R=1<<mixed.randrange(2,12)
 nend=mixed.randrange(M,min(R*M,1200))
 X=Y=0; qx=qy=0; J=[0,0]; h1=h2=0
 for n in range(nend):
  m=n//M;c=mixed.randrange(2)
  Q=(Y^m)-X-c;X,Y=Y,Q
  v=(qy^m)-qx-c; b=int(v<0)
  assert -R<=v<R
  qx,qy=qy,v+R*b;h1,h2=h2,h2-h1-b
  assert Y==qy+R*h2
  J.append(h2)
  if len(J)>6:assert abs(J[-1]-J[-7])<=2
print('CONSTANT_TARGET_AUDIT',counts,'407; jump=10000 parity_pairs=20000 collision=30000+360',
      'integer_cocycle=2500 seconds=%.3f'%(time.monotonic()-T))
