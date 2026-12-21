from fractions import Fraction as F
from itertools import product

def v_int(n):
    return (abs(n)&-abs(n)).bit_length()-1
def v2(x):
    return v_int(x.numerator)-v_int(x.denominator) if x else 10**9
def unit(x,m):
    return x.numerator*pow(x.denominator,-1,m)%m
def squareclass(x):
    assert x != 0
    v=v2(x)
    return (v%2,unit(x/F(2)**v,8))
def cornervec(x,y):
    return [(x-i)**2+(y-j)**2 for i,j in product(range(2),repeat=2)]
def predicted(x,y):
    a,c=sorted((v2(x),v2(y)))
    if a<=-2 and a<c:
        return (0,1 if c-a>=2 else 5)
    if a==c and (a<=-3 or
       (a==-1 and unit(2*x,4)==unit(2*y,4)==1)):
        X,Y=x/F(2)**a,y/F(2)**a
        return (1,(unit(X,16)**2+unit(Y,16)**2)%16//2)
    return None

rows=0
for l,x,y in product((0,1,2,4,8),range(16),range(16)):
    if l!=1 and x%2==y%2==0: continue
    def kind(a,b):
        q=(a*a+b*b)%16
        return q%8 if q%2 else (8+(q//2)%8 if q%4==2 else 0)
    s={kind(x-i*l,y-j*l) for i,j in product(range(2),repeat=2)}
    assert (len(s)==1)=={0:True,1:False,2:x%4==y%4==1,
                         4:x%2!=y%2,8:True}[l]
    rows+=1

rs=sorted({F(a,b) for a in range(-20,21) for b in (1,2,3,4,5,8,12,16)})
classes={z:0 for z in ((0,1),(0,5),(1,1),(1,5),None)}
sq_poles={-2:0,-3:0}
checks=0
for x,y in product(rs,repeat=2):
    q=cornervec(x,y)
    if 0 in q: continue
    cs={squareclass(z) for z in q}
    pred=predicted(x,y)
    assert cs=={pred} if pred is not None else len(cs)>1
    classes[pred]+=1
    u,v=x-F(1,2),y-F(1,2)
    S=u*u+v*v
    if not S: continue
    xx,yy=F(1,2)+u/(2*S),F(1,2)+v/(2*S)
    qq=cornervec(xx,yy)
    assert [z/(2*S) for z in q]==qq
    assert F(1,2)+(xx-F(1,2))/(2*((xx-F(1,2))**2+(yy-F(1,2))**2))==x
    assert F(1,2)+(yy-F(1,2))/(2*((xx-F(1,2))**2+(yy-F(1,2))**2))==y
    if pred is not None:
        near=lambda a,b: a!=0 and b!=0 and v2(a)==v2(b)==-1 and unit(2*a,4)==unit(2*b,4)==1
        assert near(x,y)!=near(xx,yy)
    if pred==(0,1):
        a=min(v2(x),v2(y))
        assert {squareclass(z) for z in qq}==({(1,5)} if a==-2 else {(1,1)})
        sq_poles[max(a,-3)]+=1
    checks+=1
print('mod16 rows',rows)
print('rational pairs checked',checks,'squareclass totals',classes)
print('square-class inversion obstructions',sq_poles)
