from fractions import Fraction as F
def f(x,D):return (x+D*D-4)**2/(4*x*D*D)
def perimeter(q):
 A=q[0]*q[1]+q[2]*q[3];X=(1-q[0]**2)*(1-q[1]**2);Y=(1-q[2]**2)*(1-q[3]**2)
 M=A*A-X-Y;return M,M*M-4*X*Y
domains=[(F(2733,1000),F(3),(F(1,3),F(3,4),F(5,6),F(3,4))),
         (F(1323,500),F(4),(F(1,2),F(3,4),F(19,25),F(7,10)))]
for D,T,q in domains:
 endpoints=[q[1]**2-max(f(F(2),D),f(D*D,D)),q[2]**2-max(f(F(1),D),f(T,D)),
            q[3]**2-max(f(F(2),D),f(T,D))]
 a,b=perimeter(q)
 assert all(x>0 for x in endpoints) and a>=0 and b<0
 print("caps",D,T,tuple(map(str,q)), "endpoint margins",tuple(map(str,endpoints)),
       "perimeter residuals",str(a),str(b))
assert (domains[0][0]**2-4)**2>12 and domains[1][0]**2 > 7