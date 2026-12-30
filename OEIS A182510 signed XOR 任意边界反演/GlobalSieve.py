# Complete modular period at w bits, exact residue list and intersection with registered R3 targets.
import sys,time,re,json,hashlib
W=int(sys.argv[1]);L=3*(1<<W)
def rep(x,span,length):
 while span<length:x|=x<<span;span*=2
 return x&((1<<length)-1)
def idxmask(k,n):
 M=1<<k
 if M>=n:return 0
 return rep(((1<<M)-1)<<M,2*M,n)
length=3;C=0;Z=7;tm=time.monotonic()
for k in range(W):
 newlen=2*length;mask=(1<<newlen)-1;C=rep(C,length,newlen);Z=rep(Z,length,newlen);E=idxmask(k,newlen)
 D=C^E;B=(D^(D<<1))&mask;s=3
 while s<newlen:B^=(B<<s)&mask;s*=2
 X=(B<<2)&mask;Y=((B<<1)^E)&mask;C=((X&C)|((X|C)&~Y))&mask;Z&=~B;length=newlen
 print('LEVEL',k+1,'period',length,'zeros',Z.bit_count(),'elapsed',time.monotonic()-tm,flush=True)
assert length==L
res=[]
blob=Z.to_bytes((L+7)//8,'little')
for e in re.finditer(rb'[^\x00]',blob):
 x=blob[e.start()]
 for j in range(8):
  if x>>j&1:res.append(8*e.start()+j)
assert len(res)==Z.bit_count()
sha=lambda x:hashlib.sha256(json.dumps(x,separators=(',',':')).encode()).hexdigest()
print('RESIDUES',len(res),'sha',sha(res),json.dumps(res,separators=(',',':')),flush=True)
if W>=21:
 p0={0,36,1179684,1966068,1966080,2359332,3375360,3538980,4161792,5505012,5505024,5898228,5898240,6291444}
 p1={983038,1572862,2555902,3145726}
 p2={49139,380915,933875,1413107,1622003,3145715}
 rr=[[n for n in res if n%6291456 in p0],[n for n in res if n%3145728 in p1],[n for n in res if n%3145728 in p2]]
 print('R3_RESIDUES',[len(x) for x in rr],'sha',sha(rr),json.dumps(rr,separators=(',',':')),flush=True)
print('EXIT_OK',time.monotonic()-tm)
