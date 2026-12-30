# Native libz3 Horn reachability for Rule782 canonical patch (no external coding agent).
import ctypes,sys,time,random
R,T0,MS,goal,H=map(int,sys.argv[1:])
lib=ctypes.CDLL('libz3.so.4')
V=ctypes.c_void_p;B=ctypes.c_bool;I=ctypes.c_int;U=ctypes.c_uint;S=ctypes.c_char_p
def fn(name,out,*ins):
 f=getattr(lib,name);f.restype=out;f.argtypes=list(ins);return f
mkcfg=fn('Z3_mk_config',V);setcfg=fn('Z3_set_param_value',None,V,S,S);mkctx=fn('Z3_mk_context',V,V)

mkSolver=fn('Z3_mk_solver',V,V);sinc=fn('Z3_solver_inc_ref',None,V,V);sparse=fn('Z3_solver_from_string',None,V,V,S);check=fn('Z3_solver_check',I,V,V);reason=fn('Z3_solver_get_reason_unknown',S,V,V);getmodel=fn('Z3_solver_get_model',V,V,V);modelstr=fn('Z3_model_to_string',S,V,V)
cfg=mkcfg();setcfg(cfg,b'timeout',str(MS).encode());ctx=mkctx(cfg);sol=mkSolver(ctx);sinc(ctx,sol)
O=T0+2;a=[0]*(2*T0+5);a[O]=1<<O
for t in range(T0):
 z=[0]*len(a)
 for j in range(O-t-1,O+t+2):
  C=a[j];E=C>>1;W=C<<1;N=a[j+1];S0=a[j-1];z[j]=((E^W)&~(N|S0))|((N^S0)&~(E|W))|(E&W&N&S0)|(C&~(E|W|N|S0))
 a=z
def canon(x,y):return max(abs(x),abs(y)),min(abs(x),abs(y))
coords=[(1,0)]+[(x,y) for x in range(1,R+1) for y in range(1,x+1)];idx={u:i for i,u in enumerate(coords)};m=len(coords)
def bit(x,y):return a[O+y]>>(O+x)&1
vals=['true' if bit(*u) else 'false' for u in coords]

rules=[]
def n(t,i):return 'x'+str(t)+'_'+str(i)
def cell(t,x,y):u=canon(x,y);return n(t,idx[u]) if u in idx else ('true' if u==(0,0) else 'false') if u[1]==0 else 'e'+str(t)+'_'+str(u[1])
def ass(f):rules.append('(assert '+f+')')
for t in range(H+1):
 for i in range(m):rules.append('(declare-const '+n(t,i)+' Bool)')
 if t<H:
  for j in range(R+2):rules.append(f'(declare-const e{t}_{j} Bool)')
for i,v in enumerate(vals):ass('(= '+n(0,i)+' '+v+')')
bad=[]
for t in range(H+1):
 p=(T0+t)%4
 if goal in (0,2):bad.append(('(not '+n(t,0)+')') if p in (1,2) else n(t,0))
 if goal in (1,2) and p%2==0:
  a,b,c,l=[cell(t,*u) for u in [(4,4),(5,3),(6,2),(5,1)]]
  bad.append(f'(and (= {a} {b}) (or (and {a} {c}) (and {a} {l}) (and {c} {l})))')
 ys=[(1,0),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3)]
 codes=([8,11,18,34,40,43,50,66,88,91,98,136,139,146,162,168,171,178,194,216,219,226] if p%2==0 else [9,10,18,25,34,41,50,73,74,82,89,98,105,137,138,146,153,162,169,178,201,202,242])
 ass('(or '+' '.join('(and '+' '.join(cell(t,*u) if code>>i&1 else '(not '+cell(t,*u)+')' for i,u in enumerate(ys))+')' for code in codes)+')')
 if t==H:break
 for i,(x,y) in enumerate(coords):
  cellx=n(t,i)
  if (p-x-y)%2==0:f=cellx
  else:
   e,w,nn,ss=[cell(t,u,v) for u,v in [(x+1,y),(x-1,y),(x,y+1),(x,y-1)]]
   f=f'(or (and (xor {e} {w}) (not (or {nn} {ss}))) (and (xor {nn} {ss}) (not (or {e} {w}))) (and {e} {w} {nn} {ss}) (and {cellx} (not (or {e} {w} {nn} {ss}))))'
  ass('(= '+n(t+1,i)+' '+f+')')
ass('(or '+' '.join(bad)+')')
txt='\n'.join(rules);print('BMC',R,T0,MS,goal,H,m,len(txt),flush=True)
sparse(ctx,sol,txt.encode());q=time.monotonic();v=check(ctx,sol);print('VERDICT',v,'elapsed',time.monotonic()-q,flush=True)
if v==0:print('REASON',reason(ctx,sol).decode(),flush=True)
if v==1:
 model=modelstr(ctx,getmodel(ctx,sol)).decode()
 import re,hashlib
 md={k:v=='true' for k,v in re.findall(r'(\w+) -> (true|false)',model)}
 initial=[int(v=='true') for v in vals];s=initial[:];all_bad=[]
 extwords=[]
 for t in range(H+1):
  p=(T0+t)%4
  a,b,c,l=[s[idx[u]] for u in [(4,4),(5,3),(6,2),(5,1)]]
  assert all(bool(v)==md.get(n(t,i),bool(v)) for i,v in enumerate(s))
  ys=[(1,0),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2),(3,3)]
  code=sum((s[idx[u]] if u in idx else int(u==(0,0)))<<i for i,u in enumerate(ys))
  assert code in ([8,11,18,34,40,43,50,66,88,91,98,136,139,146,162,168,171,178,194,216,219,226] if p%2==0 else [9,10,18,25,34,41,50,73,74,82,89,98,105,137,138,146,153,162,169,178,201,202,242])
  if p%2==0 and a==b and a+c+l>1:all_bad.append((T0+t,'guard',(a,b,c,l)))
  if s[0]!=(p in (1,2)):all_bad.append((T0+t,'clock',s[0]))
  if t==H:break
  eword=sum(md.get(f'e{t}_{j}',False)<<j for j in range(R+2));extwords.append(eword)
  def vv(x,y):
   u=canon(x,y)
   return s[idx[u]] if u in idx else int(u==(0,0)) if u[1]==0 else (eword>>u[1])&1
  z=s[:]
  for i,(x,y) in enumerate(coords):
   if (p-x-y)%2==0:continue
   cnt=sum(vv(u,v) for u,v in [(x+1,y),(x-1,y),(x,y+1),(x,y-1)])
   if cnt:z[i]=int(cnt in (1,4))
  s=z
 print('BOUNDARY_WORDS',extwords,'BAD',all_bad,'MODEL_SHA',hashlib.sha256(model.encode()).hexdigest(),flush=True)
 assert all_bad
