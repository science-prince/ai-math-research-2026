from math import gcd,prod,lcm,isqrt
a,b=0,1
for _ in range(743):a,b=b,a+b
N,rem=divmod(a**73+b**73,a+b)
assert not rem
bound=2000000
f=bytearray(b'\x01')*(bound+1);f[0]=f[1]=0
for q in range(2,isqrt(bound)+1):
 if f[q]:f[q*q::q]=b'\0'*((bound-q*q)//q+1)
P=[p for p in range(2,bound+1) if f[p]]
def trial(n):
 m=n; L=[]
 for p in P:
  e=0
  while m%p==0:
   m//=p;e+=1
  if e:L.append((p,e))
 return L,m
D=a*b*(b-a)
assert all(gcd(x,y)==1 for x,y in [(a,b),(a,b-a),(b,b-a)]) and (N-1)%D==0
for sg in (-1,1):
 L,T=trial(N+sg)
 M=prod(p**exp for p,exp in L)
 assert M*T==N+sg
 B=lcm(M,D) if sg==-1 else M
 assert (N+sg)%B==0
 print('N+sign',sg,'trial_factors',L,'fully small prime powers bits',M.bit_length(),'remaining bits',T.bit_length(),
     'with structural divisor bits',B.bit_length(),'remaining bits',((N+sg)//B).bit_length(),flush=True)
 print('fully_factored_cube_too_small',M**3<N,'even_all_structural_cube_too_small',B**3<N,flush=True)
