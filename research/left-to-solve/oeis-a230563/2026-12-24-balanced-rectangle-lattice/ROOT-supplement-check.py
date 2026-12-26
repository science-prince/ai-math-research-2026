from fractions import Fraction as Fr
from random import Random
rng=Random(20261224)
assert Fr(17,20*64)<Fr(1,72)
r=Fr(1,64); assert (1-2*r)/2-r*r-Fr(4,9)-3*r/4>0
count=0
for i in range(900):
 d=rng.randint(1,45);e=rng.randint(d,1500);F0=rng.randint(1,150);t=rng.randint(1,min(70,d+F0));P=d*e;g=(P-1)//t
 if g<t: continue
 Q=t*g;delta=P-Q
 if 64*delta>P: continue
 n=rng.choice([4,5,7,8,9,10,11,12,15,17,25,41,59]);p=n-2;A=d+e;F=A+t+g
 x0=Fr(p*(Q*(A+F)-P*A),2*delta)+Fr((p-1)*(A+F),3)
 x1=x0-Fr(p*F*delta,P)
 def diff(x):
  a,b=x.numerator,x.denominator
  return sum((a+b*j)**n for j in [d,e,F])-sum((a+b*j)**n for j in [0,A+t,A+g])
 assert x1>0 and diff(x0)<0 and diff(x1)>0
 count+=1
print('root independent exact brackets:',count)
