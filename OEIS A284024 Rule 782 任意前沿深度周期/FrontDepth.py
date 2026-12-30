# Exact moving-depth unary recurrence for actual Rule782, no growing grid except independent validation.
import sys,time,hashlib,json
D=int(sys.argv[1]);CAP=int(sys.argv[2]);rows=[];meta=[]
def get(d,t):
 if d<0:return 0
 assert t>=d
 a,T,P=rows[d]
 if t>=T:t=T+(t-T)%P
 return a[t-d]
def bit(d,t,y):
 if y<0:y=-y
 return (get(d,t)>>y)&1 if d>=y else 0
def nxt(d,t,g):
 # F_(t+1)(d,y); x=t+1-d>=1. Left neighbor is old same-depth g.
 c=get(d-1,t) if d else 0
 e=get(d-2,t) if d>=2 else 0
 n=c>>1;s=(c<<1)|((c>>1)&1)
 return (((e^g)&~(n|s))|((n^s)&~(e|g))|(e&g&n&s)|(c&~(e|g|n|s)))&((1<<(d+1))-1)
tm=time.monotonic()
for d in range(D+1):
 # From reflection/swap, F_d(d,y)=cell(d,y,0)=F_d(d-y,0), y>0; center always 1.
 g=1
 for y in range(1,d+1):g|=bit(d-y,d,0)<<y
 a=[g]
 T0=max([d]+[rows[z][1] for z in (d-1,d-2) if z>=0])
 P0=max([1]+[rows[z][2] for z in (d-1,d-2) if z>=0])
 if T0-d+3*P0>CAP:print('STOP_CAP',d,T0,P0);break
 for t in range(d,T0+2*P0):
  g=nxt(d,t,g);a.append(g)
 # Component-wise unary maps: after at most P0, applying 2 periods returns.
 # need generate third period for the exact return check
 for t in range(T0+2*P0,T0+3*P0):
  g=nxt(d,t,g);a.append(g)
 assert a[T0+P0-d]==a[T0+3*P0-d]
 T=T0+P0;P=2*P0
 # smallest period of the verified cycle, power of 2.
 while P>1 and all(a[t-d]==a[(t+P//2)-d] for t in range(T,T+P//2)):P//=2
 # Move transient threshold backwards through the actually generated prefix.
 while T>d and a[T-1-d]==a[T-1+P-d]:T-=1
 rows.append((a[:T+P-d],T,P))
 # Compare first/last cycle explicitly, and exact pairing consequence all y of d-y odd.
 for t in range(d,T+P):
  assert nxt(d,t,get(d,t))==get(d,t+1)
  if d:
   # when d-y odd, cell just copies lower layer at previous time (provided t>d)
   if t>d:
    mask=sum(1<<y for y in range(d+1) if (d-y)&1)
    assert ((get(d,t)^get(d-1,t-1))&mask)==0
 assert P>=1<<(d.bit_length())
 exact=hashlib.sha256(','.join(format(get(d,t),'x') for t in range(d,T+P)).encode()).hexdigest()
 meta.append([d,T,P,exact])
 assert all(get(d,t)>>(d)&1 == int((t&d)==d) for t in range(d,T+P))
 print('DEPTH',json.dumps(meta[-1],separators=(',',':')),flush=True)
print('SUMMARY',len(rows),max(x[1] for x in meta),max(x[2] for x in meta),'sha',hashlib.sha256(json.dumps(meta,separators=(',',':')).encode()).hexdigest(),'elapsed',time.monotonic()-tm)
# Independent literal full one-step cell update over finite square to check every transformed entry.
N=min(90,len(rows)-1);g={(0,0)};cnt=0
for t in range(N+1):
 for x in range(t+1):
  for y in range(t-x+1):
   assert bit(t-x,t,y)==int((x,y) in g),(t,x,y)
   cnt+=1
 if t==N:break
 cand=g|{(x+dx,y+dy) for x,y in g for dx,dy in [(0,1),(0,-1),(1,0),(-1,0)]}
 z=set()
 for x,y in cand:
  n=sum((x+dx,y+dy) in g for dx,dy in [(0,1),(0,-1),(1,0),(-1,0)])
  if n in (1,4) or n==0 and (x,y) in g:z.add((x,y))
 g=z
print('FULL_LITERAL_COMPARE',N,cnt,'EXIT_OK')
