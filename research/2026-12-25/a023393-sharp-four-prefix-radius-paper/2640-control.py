from fractions import Fraction as F
B=F(49,25); D=F(66,25); C=D*D-4
def Q2(x):return (x+C)**2/(4*x*D*D)
pair=[(F(2),F(2)),(B*B,B*B),(F(1),F(3)),(F(1),B*B)]
vals=[(x,y,Q2(x)+Q2(y),1-Q2(x)-Q2(y)) for x,y in pair]
g=[F(1,2),F(3,4),F(19,25),F(7,10)]
A=g[0]*g[1]+g[2]*g[3]; X=(1-g[0]**2)*(1-g[1]**2);Y=(1-g[2]**2)*(1-g[3]**2)
M=A*A-X-Y
assert all(t[-1]>0 for t in vals) and M>=0 and M*M-4*X*Y<0
assert Q2(F(1))<(F(19,25))**2 and Q2(B*B)<(F(19,25))**2
assert Q2(F(2))<(F(7,10))**2 and Q2(B*B)<(F(7,10))**2
assert Q2(F(2))<(F(3,4))**2 and Q2(D*D)<(F(3,4))**2
assert 1-2/(B*B)<F(1,2)
print("four endpoint rows",[[str(a) for a in x] for x in vals])
print("grouped",str(M),str(M*M-4*X*Y))
print("strict alternating min",str(min(x[-1] for x in vals)))
