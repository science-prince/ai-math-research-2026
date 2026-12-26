import sympy as s
x,t,z,w,u=s.symbols('x t z w u')
P=lambda x,y,z:x*(y+z-4)**2+y*(x+z-4)**2+z*(x+y-4)**2+(x+y-4)*(x+z-4)*(y+z-4)-4*x*y*z
Z=(1+w)**2
checks=[s.expand(P(x,t,z)).coeff(x,2)-(2*(t+z)-4),
P(t,t,z)-4*(t-1)*((t+z-4)**2-4*z),
P(4-t,t,z)-(4*(z-4)**2-12*t*(4-t)),
P(4-t,t,t)-16*(4-t)*(1-t),
P(4-t,t,Z)-16*(t-2)*(t-2-w-1),
P(1,t,t)-4*(t-1)*((t-3)**2-4),
P(t,t,Z)-P(1,t,Z)-4*w*(t-1)**2]
for i,c in enumerate(checks):
 r=s.rem(s.expand(c),w*w+t-5,w)
 print(i,r)
 assert s.expand(r)==0
