from pathlib import Path
import re, ast
from math import prod,gcd
from factors import *
def audit():
 vals={}
 for fn in sorted(Path('.').glob('Part[0-9][0-9].lean')):
  for i,j,s in re.findall(r': span (\d+) (\d+) := sound _ _ (\[[^\]]+\]) rfl',fn.read_text()):
   items=ast.literal_eval(s)
   assert int(j)-int(i)==len(items)
   for k,d in enumerate(items,int(i)):
    assert k not in vals
    vals[k]=d
 assert set(vals)==set(range(3407))
 assert sorted(k for k,d in vals.items() if d==1)==[0,1,3,7,11,13,47,127,149,181,619,929]
 assert sum(d==0 for d in vals.values())==158
 assert sum(d>1 for d in vals.values())==3237
 for k,d in vals.items():
  n=(5**k-1)//4
  if d>1: assert 1<d<n and n%d==0
  if d==0: assert n>2 and pow(2,n-1,n)!=1
 print('PASS 3237 divisors, 158 base-2 Fermat rejections, 2 trivial exclusions, 10 reserved positives.')
 qs=best(ps)
 L=2*929*prod(qs)
 assert len(qs)==10 and len(str(L))==217 and len(str(N))==649
 assert (N-1)%L==0 and L**2<N<L**3 and pow(2,N-1,N)==1
 assert all(gcd(pow(2,(N-1)//q,N)-1,N)==1 for q in qs)
 t=(N-1)//L-1
 assert ((t%L+1)**2-4*(t//L))%5==3
 print('PASS 929 arithmetic, auxiliary primalities via Lean only.')
 for k,q in [(11,521),(13,601),(47,42272797713043),(149,510241095096183757930733363918820917976121)]:
  m=k//2; n=(5**k-1)//4; t=(5**m+1)//(2*q); h=2*k; v=5*t*t; u=5*t
  assert n+u*q==1+v*q*q and gcd(q,h)==1
  l=(1+(v-1)%(h*h))*(h*q+1); r=v+h*u+h*h
  assert l>r and pow(2,n-1,n)==1 and pow(2,(n-1)//q,n)!=1
  assert f'|{k}|{q}|{t}|{l}|{r}|' in Path('ORDER.md').read_text()
  print('PASS root test data',k,q)
if __name__=='__main__':
 assert __debug__
 audit()
