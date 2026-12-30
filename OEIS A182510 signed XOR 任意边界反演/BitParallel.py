# Exact period-aware bit-parallel sieve for signed XOR recurrence A182510.
# Optional modes: verify = scalar full prefix and measured time; audit = every carry/bit column direct.
import sys,time,hashlib,json
N=int(sys.argv[1]);W=int(sys.argv[2]) if len(sys.argv)>2 else max(1,(N*(N+1)//2).bit_length())
mode=sys.argv[3] if len(sys.argv)>3 else ''
assert N>=0 and W>=1
L=N+1;known=[i for i in (0,6,11,23,36,42,48,54) if i<=N]
# Known zero list verified locally, not assumed from the conjecture.
a=b=0;small=[]
for n in range(min(N,54)+1):
 a,b=b,(b^n)-a
 if b==0:small.append(n)
assert small==known
expected=sum(1<<i for i in known)
def rep(x,span,length):
 while span<length:
  x|=x<<span;span*=2
 return x&((1<<length)-1)
def idxmask(k,length):
 M=1<<k
 if M>=length:return 0
 return rep(((1<<M)-1)<<M,2*M,length)
def positions(v,cap=None):
 out=[]
 while v and (cap is None or len(out)<cap):
  lo=v&-v;out.append(lo.bit_length()-1);v-=lo
 return out
ref={-2:0,-1:0}
if mode=='audit':
 assert N<=20000
 for n in range(N+1):ref[n]=(ref[n-1]^n)-ref[n-2]
length=min(3,L);C=0;Z=(1<<length)-1;tm=time.monotonic();records=[];exact=False
for k in range(W):
 newlen=min(length*2,L);mask=(1<<newlen)-1
 C=rep(C,length,newlen);Z=rep(Z,length,newlen);E=idxmask(k,newlen)
 D=C^E;B=(D^(D<<1))&mask
 s=3
 while s<newlen:B^=(B<<s)&mask;s*=2
 X=(B<<2)&mask;Y=((B<<1)^E)&mask
 C=((X&C)|((X|C)&~Y))&mask
 Z&=~B;length=newlen
 if mode=='audit':
  rb=rc=rz=0;M=1<<(k+1)
  for n in range(length):
   v=ref[n];xb=(v>>k)&1
   r0,r1,r2=ref[n-2]%M,ref[n-1]%M,ref[n]%M
   raw=(r1^(n%M))-r0;borrow=(r2-raw)//M
   assert borrow in (0,1)
   rb|=xb<<n;rc|=borrow<<n
   if r2==0:rz|=1<<n
  assert (B,C,Z)==(rb,rc,rz),(k,'audit')
 count=Z.bit_count();records.append([k,length,count])
 if k<8 or k%8==7 or length==L:print('BIT',k,'stored',length,'modZeros',count,'elapsed',round(time.monotonic()-tm,3),flush=True)
 if length==L and Z==expected:
  exact=True;print('SIEVE_EXACT',k+1,'bits','elapsed',time.monotonic()-tm,flush=True);break
else:
 exact=length==L and (1<<W)>N*(N+1)//2
 print('END_PRECISION',W,'exact',exact,flush=True)
count=Z.bit_count();zeros=positions(Z,200)
print('SUMMARY',N,k+1,length,count,'EXACT',exact,'zeros',zeros,'elapsed',time.monotonic()-tm,'traceSHA',hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest(),flush=True)
if mode in ('verify','audit'):
 start=time.monotonic();a=b=0;check=[]
 for n in range(N+1):
  a,b=b,(b^n)-a
  if b==0:check.append(n)
 assert exact and count==len(check) and zeros==check
 print('LITERAL_COMPARE',len(check),'elapsed',time.monotonic()-start,'EXIT_OK',flush=True)
 if mode=='audit':print('FULL_BIT_AND_BORROW_AUDIT',len(records),'levels','EXIT_OK')
