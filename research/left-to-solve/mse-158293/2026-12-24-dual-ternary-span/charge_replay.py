import functools,hashlib,json,time,sys
B=15; N=(1<<21) if len(sys.argv)<2 else int(sys.argv[1])
@functools.lru_cache(maxsize=5*(1<<B))
def evolve(p,t):
 states=[]
 for _ in range(t):
  sv=p%5
  assert sv in (1,4) and p>=0
  is_plus=(p%2==0)
  d=0 if is_plus else (1 if sv==1 else 5)
  e=0 if sv==1 else (1 if is_plus else -1)
  states.append((d,e))
  p=(3*p-d)//2
 return states,p
t=9; m5=4; m9=0
err=bytearray(); sig=bytearray()
hist9=[0]*9; debt_hist=[0,0,0]; hidx={0:0,1:1,5:2}
direct=0; modular=0; prev=None; h=0; oriG=0
start=time.monotonic()
for i in range(0,N,B):
 length=min(B,N-i); radix=1<<length
 hi,lo=t>>length,t&(radix-1)
 tail=((m5-lo)*pow(radix,-1,5))%5
 dw,tt=evolve(lo+tail*radix,length)
 for j,(d,e) in enumerate(dw):
  k=i+j
  debt_hist[hidx[d]]+=1
  hist9[m9]+=1
  s=1 if d==0 else -1
  if prev is not None: direct+=s*prev
  prev=s
  if k>=2: modular+=1 if m9 in (0,1,5,7,8) else -1
  m9=((3*m9-d)*5)%9
  sig.append(s==1); err.append(e+1)
 t=(hi-tail)*(3**length)+tt
 m5=tt%5
 assert t%9==m9
v=(2*t-(2 if m5==1 else 3))//5
assert 2*t==5*v+(2 if m5==1 else 3)
# m9 test used states T_2,...,T_{N-1}; T_N adds the last pair.
last9=1 if m9 in (0,1,5,7,8) else -1
assert modular+last9==direct
end_flag=1 if v%2==0 else 0
assert 2*err.count(1)-N==debt_hist[1]-end_flag # V_0 is odd; verify signed boundary
print(json.dumps(dict(N=N,checksum=hashlib.sha256(err).hexdigest(),sigma=hashlib.sha256(sig).hexdigest(),finalbits=v.bit_length(),finalsmall=v%2**50,charge_mod9_hist=hist9,debt_counts_0_1_5=debt_hist,lag=direct,mod9_lag=modular+last9,elapsed=time.monotonic()-start)))
