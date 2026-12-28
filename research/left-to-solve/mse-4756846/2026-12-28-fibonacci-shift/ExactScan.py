import sys,time,ctypes as C,ctypes.util,hashlib
from math import gcd,prod
from sympy import primerange
lib=C.CDLL(ctypes.util.find_library('gmp'))
class Z(C.Structure):
 _fields_=[('alloc',C.c_int),('size',C.c_int),('d',C.POINTER(C.c_ulong))]
ptr=C.POINTER(Z)
def func(n, a, r=None):
 f=getattr(lib,'__gmpz_'+n); f.argtypes=a; f.restype=r; return f
init=func('init',[ptr]);clear=func('clear',[ptr]);parse=func('set_str',[ptr,C.c_char_p,C.c_int],C.c_int);reduce=func('powm',[ptr,ptr,ptr,ptr]);judge=func('cmp_ui',[ptr,C.c_ulong],C.c_int);ensure=func('probab_prime_p',[ptr,C.c_int],C.c_int);getstr=func('get_str',[C.c_char_p,C.c_int,ptr],C.c_char_p);zsize=func('sizeinbase',[ptr,C.c_int],C.c_size_t);setui=func('set_ui',[ptr,C.c_ulong]);subui=func('sub_ui',[ptr,ptr,C.c_ulong]);fdivui=func('fdiv_ui',[ptr,C.c_ulong],C.c_ulong)
rs=[Z() for _ in range(4)]
for z in rs:init(z)
N,E,A,R=rs; setui(A,2)
P=(53,73,107,113); maxn=int(sys.argv[1]); bound=int(sys.argv[2])
start={53:451,73:2,107:2,113:2}
if len(sys.argv)>=7:start=dict(zip(P,map(int,sys.argv[3:7])))
t0=time.monotonic()
def mult(L):
 if len(L)<32:return prod(L)
 k=len(L)//2
 return mult(L[:k])*mult(L[k:])
prime=list(primerange(2,bound+1))
qpr={p:[p]+[ell for ell in prime if ell%(2*p)==1] for p in P}; del prime
Cprod={p:mult(qpr[p]) for p in P}
print('trial-limit',bound, 'list-lens',{p:len(qpr[p]) for p in P},'maxn',maxn,'start',start,'elapsed',round(time.monotonic()-t0,3),flush=True)
counts={p:[0,0,0] for p in P}; logs={p:hashlib.sha256() for p in P}; known={}
F=[0,1]
for i in range(maxn):F.append(F[-1]+F[-2])
for n in range(2,maxn+1):
 for p in P:
  if n<start[p] or p in known: continue
  a,b=F[n],F[n+1]
  q,rem=divmod(pow(a,p)+pow(b,p),a+b); assert rem==0
  g=gcd(q,Cprod[p])
  if g>1:
   if g==q:
    g=next(r for r in qpr[p] if not(q%r))
   assert 1<g<q and q%g==0
   counts[p][0]+=1
   logs[p].update(('%d D %d\n'%(n,g)).encode())
   continue
  assert parse(N,format(q,'x').encode(),16)==0
  subui(C.byref(E),C.byref(N),1)
  reduce(C.byref(R),C.byref(A),C.byref(E),C.byref(N))
  if judge(C.byref(R),1):
   counts[p][1]+=1
   s=int(fdivui(C.byref(R),1000000007))
   logs[p].update(('%d F %d\n'%(n,s)).encode())
  else:
   prob=ensure(C.byref(N),24)
   counts[p][2]+=1
   print('BASE2_PASS',p,n,q.bit_length(),int(zsize(C.byref(N),10)),prob,round(time.monotonic()-t0,2),flush=True)
   logs[p].update(('%d P %d\n'%(n,prob)).encode())
   if prob>0: known[p]=n
 if n%50==0:print('through',n,'counts',counts,'elapsed',round(time.monotonic()-t0,2),'candidate',known,flush=True)
print('final', maxn,counts,known,{p:l.hexdigest() for p,l in logs.items()}, 'elapsed',round(time.monotonic()-t0,3),flush=True)
for z in rs:clear(z)
