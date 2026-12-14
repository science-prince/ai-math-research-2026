from sympy import isprime, divisors, cyclotomic_poly, factorint
from pathlib import Path
from math import gcd,prod
from factors import best,ps
out=['import Sieve','open F22 R19','namespace VerifiedTen','set_option exponentiation.threshold 3000','set_option maxHeartbeats 2500000','set_option maxRecDepth 20000']
done={2}
z='(by decide +kernel)'
def aux(P,k=None):
 if P in done:return
 if k!=None:
  if k==929: factors=[(q,1) for q in best(ps)]
  else:
   assert k in [3,7,11,13,47,127,149,181]
   possible={5}
   for j in divisors(k-1):
    v=int(cyclotomic_poly(j,5));possible.update(q for q in factorint(v,limit=10**5) if isprime(q))
   assert prod(possible)**2>P
   factors=[];L=1
   for q in sorted(possible,reverse=True):
    if (P-1)%q==0:
     factors.append((q,1))
     L*=q
     if L*L>=P:break
   assert L*L>=P
 else:
  f=factorint(P-1,limit=2*10**6)
  factors=[];L=1
  for q,e in sorted(f.items(),key=lambda x:-(x[0]**x[1])):
   if not isprime(q):continue
   factors.append((int(q),int(e)));L*=q**e
   if L**2>P:break
  if L**2<P:
   print('need factor P-1 for P=',P,f,flush=True);raise ValueError
 assert P==2 or P%2
 L=1
 for i,(q,e) in enumerate(factors):
  aux(q)
  a=next(a for a in range(2,100) if gcd(pow(a,(P-1)//q,P)-1,P)==1)
  assert pow(a,P-1,P)==1 and (P-1)%q**e==0
  u=pow(a,(P-1)//q,P)
  var=f'w{P if k==None else "M"+str(k)}_{i}'
  out.append(f'theorem {var} : Forces {P} ({q}^{e}) :=\n  verify (a:={a}) (k:={P.bit_length()}) (u:={u}) {e} p{q} '+ ' '.join([z]*7))
  term=var if not i else f'(join {term} {var})'
  L*=q**e
 if k==929:
  assert (2*k*L)**3>P
  print('N digits',len(str(P)), 'L digits',len(str(2*k*L)), 'aux',len(done), 'witnesses',len(factors))
  out.append(f'theorem allL : Forces (M 929) {L} := by\n  have h := {term}\n  exact h')
  out.append(f'theorem prime929 : Pr ((5^929-1)/4) :=\n  finish p929 {z} allL {z} (mod5 {z})\n#print axioms prime929')
 else:
  assert L**2>P
  out.append(f'theorem p{P} : Pr {P} := rootcheck {z} {term} {z}')
 done.add(P)
for k in [3,7,11,13,47,127,149,181,929]:
 print('positive',k,flush=True)
 if k==929:aux(k)
 aux((5**k-1)//4,k)
 if k!=929:out.append(f'theorem prime{k} : Pr ((5^{k}-1)/4) := p{(5**k-1)//4}')
out.append('end VerifiedTen')
Path('Nine.lean').write_text('\n'.join(out)+'\n')
