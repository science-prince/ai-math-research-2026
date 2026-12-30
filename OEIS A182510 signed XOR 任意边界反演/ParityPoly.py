# Exact weighted carry halving for dyadic boundary parities.
# All shift-phase parity triples s_l are computed recursively, not sampled from original orbit.
import sys,time,hashlib,json
K=int(sys.argv[1]);tm=time.monotonic()
def mask(n):return (1<<n)-1
def repeat(x,p,L):
 assert L>=p
 while p<L:x|=x<<p;p*=2
 return x&mask(L)
def code(bits):return sum(int(b)<<i for i,b in enumerate(bits))
def parity(x):return x.bit_count()&1
def bit(x,n):return (x>>n)&1
revtab=bytes(int(f'{i:08b}'[::-1],2) for i in range(256))
def reverse(x,L):
 n=(L+7)//8
 b=x.to_bytes(n,'little').translate(revtab)[::-1]
 return int.from_bytes(b,'little')>>(n*8-L)
def inv_prefix(D,L):
 B=(D^(D<<1))&mask(L);s=3
 while s<L:B^=(B<<s)&mask(L);s*=2
 return B
def rotate_right(x,s,L):
 return (x>>s)|((x&mask(s))<<(L-s))
def range_parity(x,Q,a,b):
 assert b>=a>=0
 # cumulative sum parity on periodic word; only one low mask per remainder.
 def pref(n):
  c,r=divmod(n,Q)
  return ((c&1)*parity(x))^parity(x&mask(r))
 return pref(a)^pref(b)
# Cached exact C_l full word. This is reached only near half the top level.
carry=[0] # C_0 length3 all0
def getcarry(k):
 while len(carry)<=k:
  l=len(carry)-1;M=1<<l;P=3*M;L=2*P
  C=repeat(carry[-1],P,L);E=repeat(mask(M)<<M,2*M,L)
  B=inv_prefix(C^E,L);X=(B<<2)&mask(L);Y=((B<<1)^E)&mask(L)
  carry.append(((X&C)|((X|C)&~Y))&mask(L))
 return carry[k]
slist=[]
def weighted(k,w,Q):
 # F_k(w), Q period dividing P_k; reduce to direct if weight cannot fold.
 acc=0;stats=[]
 while k:
  l=k-1;M=1<<l;P=3*M
  if P%(2*Q):
   break
  s=slist[l]
  A=repeat(code([s[(n-2)%3] for n in range(3)]),3,Q)
  D=repeat(code([s[(n-1)%3]^1 for n in range(3)]),3,Q)
  u=w&A;v=w&D
  t=rotate_right(u,1,Q)^rotate_right(v,2,Q)
  QQ=2*Q
  assert P%QQ==0
  t2=repeat(t,Q,QQ)
  tp=reverse(inv_prefix(reverse(t2,QQ),QQ),QQ)
  assert tp&3==0,('periodic adjoint boundary',k,Q)
  nw=repeat(w&(A^D),Q,QQ)^tp
  # Missing negative states are zero; extra wrap b(P-1),b(P-2) corrected.
  corr=( (bit(u,0)^bit(v,1))*s[2])^(bit(v,0)*s[1])
  # constants from e_l=1 exactly on [M,2M) within one old period.
  corr^=range_parity(u,Q,M,2*M)
  corr^=range_parity(w&A&~D,Q,0,P)
  corr^=range_parity(tp,QQ,M,2*M)
  acc^=corr
  while QQ>3 and (nw&mask(QQ//2))==(nw>>(QQ//2)):
   QQ//=2;nw&=mask(QQ)
  stats.append([k,Q,l,QQ,corr])
  k=l;Q=QQ;w=nw
  d=len(stats);assert Q<=3*(1<<d.bit_length()),('polynomial degree bound',d,Q)
  if not w:return acc,0,stats
 PP=3*(1<<k)
 assert PP%Q==0
 base=parity(getcarry(k)&repeat(w,Q,PP))
 return acc^base,k,stats
records=[]
for k in range(K+1):
 M=1<<k
 A,lowA,traceA=weighted(k,code([1,0,1]),3)
 B,lowB,traceB=weighted(k,code([1,1,0]),3)
 A^=range_parity(code([1,0,1]),3,M,2*M)^1
 B^=range_parity(code([1,1,0]),3,M,2*M)
 s=(A,B,A^B^1);slist.append(s)
 records.append([k,list(s),lowA,lowB,max(max((x[3]//3).bit_length()-1 for x in trace) if trace else 0 for trace in (traceA,traceB))])
 if k<=48 or k%32==0 or k==K:print('K',k,'s',s,'directFloor',lowA,lowB,'maxq',records[-1][-1],'carryCache',len(carry),'elapsed',round(time.monotonic()-tm,3),flush=True)
 # independent direct packed full period for k<=20 (compare computed bit at boundary)
 if k<=20:
  P=3*M;length=P+2;C=repeat(getcarry(k),P,length);E=repeat(mask(M)<<M,2*M,length)
  h=inv_prefix(C^E,length)
  assert (bit(h,P),bit(h,P+1)^(k==0))==(A,B),(k,'check')
print('SUMMARY',K,'maxDirectFloor',max(max(r[2:4]) for r in records),'maxq',max(r[4] for r in records),'sha',hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest(),'EXIT_OK',time.monotonic()-tm)
allone=[r[0] for r in records if r[0]>=21 and r[1]==[1,1,1]]
print('ALLONE_HIGH',len(allone),json.dumps(allone,separators=(',',':')),flush=True)
print('TRIPLES', ''.join(str(r[1][0]+2*r[1][1]+4*r[1][2]) for r in records))
