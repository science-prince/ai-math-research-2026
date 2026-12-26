
import runpy,math,collections,time
from pathlib import Path
M=runpy.run_path(str(Path(__file__).with_name("ProofFence-prior.py")))
def count(w):
 return sum(y+w[y%len(w)]>=0 for y in range(-max(w),0))
cert=M['mask_certificate'](2,14); C,Us=M['direct_certificate'](2,cert)
real=[]
for i,(A,Q,p,E,T) in enumerate(cert):
 anchor=(A+p-1)//p*p
 real.append(tuple(C[i][anchor:anchor+p]))
def union(i):
 E,P=cert[i][3:]
 return tuple(sum(1<<v for v in Us[i][E+(x-E)%P] if v>0) for x in range(P))

auto_stats=collections.Counter()
def complete_auto(upper,radius):
    P=len(upper);width=(1<<(radius+1))-2
    seenStates=set()
    got=set()
    auto_stats['max_P']=max(auto_stats['max_P'],P)
    for initial in range(1<<radius):
        s=initial
        seen={}
        w=[]
        while True:
            i=len(w)
            assert i<((1<<radius)*P)+1
            if i%P==0:
                if s in seen:
                    a=seen[s];q=i-a;word=w[a:];out=word.copy()
                    for j,d in enumerate(word):
                        if d:
                            t=(j+d)%q
                            assert out[t]==0
                            out[t]=-d
                    assert all(out)
                    new=tuple(M['compress'](out))
                    auto_stats['max_steady']=max(auto_stats['max_steady'],q)
                    if new not in got:
                        got.add(new)
                        yield new
                    break
                if s in seenStates:break
                seen[s]=i
            if s&1:
                w.append(0);s>>=1;continue
            avail=width&~(s|upper[i%P])
            if not avail:break
            b=avail&-avail;w.append(b.bit_length()-1);s=(s|b)>>1
        auto_stats['max_path']=max(auto_stats['max_path'],len(w))
        seenStates.update(seen)

t0=time.monotonic()
for fixed in (6,):
 steps=collections.Counter()
 cache=set()
 def visit(rows,d,u,H):
  key=(d,u)
  if key in cache:return
  cache.add(key)
  assert time.monotonic()-t0<50
  limit={7:4,8:5,9:5,10:6,11:6,12:7,13:8}[d]
  for w in complete_auto(u,limit):
   if count(w)%2:
    if len(u)%2==0:continue
    shift=len(u)%len(w)
    w=w[shift:]+w[:shift]
    assert count(w)%2==0
   if d==12:
    # At radius 6 there is exactly one remaining short edge per vertex.
    # Read its positive offsets; use its involution to reconstruct negatives.
    P=len(u)
    F=[None]*P
    for x in range(P):
     hole=((1<<7)-2)&~u[x]
     assert hole.bit_count()<=1
     if hole:
      j=hole.bit_length()-1
      F[x]=j
      assert F[(x+j)%P] is None
      F[(x+j)%P]=-j
    assert all(v is not None for v in F)
    T=lambda x:x+7+F[(x+7)%P]
    num=sum(1 for x in range(-13,0) if T(x)>=0 and w[x%len(w)]==7)
    if num!=1:continue
   steps[d]+=1
   h=max(map(abs,w))
   if h>7:
    print("FOUND target",d,"genuine through",fixed,"width",h,"steps",steps,
          "periods",list(map(len,rows+[w])),flush=True)
    return rows+[w]
   if d<13:
    v=M['upd'](u,w)
    f=visit(rows+[w],d+1,v,max(H,h))
    if f:return f
 f=visit(real[:fixed+1],fixed+1,union(fixed),max(max(map(abs,w)) for w in real[:fixed+1]))
 print("done fixed",fixed,"visits",steps,"time",time.monotonic()-t0,flush=True)
 if f:
  # Independent verification of a two-sided tail for every phase.
  for d,w in enumerate(f):
   p=math.lcm(*map(len,f[:d+1]))
   for x in range(p):
    v=w[x%len(w)]
    assert w[(x+v)%len(w)]==-v
    used={q[x%len(q)] for q in f[:d]}
    assert len(used)==d and v not in used
    for k in range(-max(w),v):
     if k not in used:assert k+w[(x+k)%len(w)]<0
  print("EXACT", fixed,[max(map(abs,w)) for w in f], [count(w) for w in f],flush=True)
  print("WITNESS seed lists",[list(w) for w in f[fixed+1:]],flush=True)
  break

print('completed exact search diagnostics',dict(auto_stats),flush=True)
