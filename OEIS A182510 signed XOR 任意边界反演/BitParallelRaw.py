# Exact bit-parallel signed-XOR recurrence, using infinite two's-complement low bits.
# For prefix 0..N, reconstruct zero/nonzero without per-index integer states.
import sys,time,hashlib
N=int(sys.argv[1]);W=int(sys.argv[2]) if len(sys.argv)>2 else (N*(N+1)//2).bit_length()
L=N+1;mask=(1<<L)-1;C=0;nonzero=0;tm=time.monotonic()
def idxmask(k):
 M=1<<k
 if M>=L:return 0
 e=((1<<M)-1)<<M;s=2*M
 while s<L:e|=e<<s;s*=2
 return e&mask
def positions(v):
 out=[]
 while v:
  lo=v&-v;out.append(lo.bit_length()-1);v-=lo
 return out
for k in range(W):
 E=idxmask(k);D=C^E
 B=(D^(D<<1))&mask
 s=3
 while s<L:
  B^=(B<<s)&mask;s*=2
 X=(B<<2)&mask;Y=((B<<1)^E)&mask
 C=((X&C)|((X|C)&~Y))&mask
 nonzero|=B
 if k<8 or k%8==7 or k==W-1:print('BIT',k,'modZeros',(mask^nonzero).bit_count(),'elapsed',round(time.monotonic()-tm,3),flush=True)
zeros=positions(mask^nonzero)
exact=(1<<W)>N*(N+1)//2
print('N',N,'W',W,'EXACT_INTEGER_ZERO',exact,'zeros',zeros if len(zeros)<200 else zeros[:15],'count',len(zeros),'elapsed',time.monotonic()-tm,'sha',hashlib.sha256(str(zeros).encode()).hexdigest(),flush=True)
# independent direct comparison when requested
if len(sys.argv)>3:
 a=b=0;check=[]
 for n in range(N+1):
  a,b=b,(b^n)-a
  if b%(1<<W)==0:check.append(n)
 assert check==zeros
 print('LITERAL_COMPARE',len(check),'EXIT_OK')
