from math import log,factorial,ceil
from fractions import Fraction
low,high=576,(268336125-26)//24
ps=[5,7,11,13,17,19,23,29,31,37,41,43,47,53]
print("grid",low,high,"remaining",high-low+1)
for count in (6,8,10,14):
   P=ps[:count]; cs=0
   for mask in range(1<<count):
      x=1
      for i,p in enumerate(P):
         if mask>>i&1: x*=p
      r=(-25*pow(24,-1,x))%x if x>1 else 0
      n=(high-r)//x-(low-1-r)//x
      cs+=(-1)**mask.bit_count()*n
   print("exact wheel",P,cs)
X=268336125; L=log(X)
li=X/L*sum(factorial(j)/L**j for j in range(10))
print("prime asymptotic estimate",li/8,"Brun Titchmarsh upper",2*X/(8*log(X/24)))
for W in (4096,8192,16384,32768,65536):
   N=ceil((high-low+1)/W)
   print("WINDOW",W,"count",N,"max 1500 avg",1500/N,"tail width",high-low+1-(N-1)*W)
N=high-low+1
print("raw common dense",ceil(N/8),"phase dense",40*ceil(N/8))
print("64 local naive seconds 13,18", N/64*13,N/64*18)
