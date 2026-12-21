from fractions import Fraction as F
from itertools import product

def fixture(d,heavy,light,x):
    n=2*d
    assert heavy+2*light<=d
    a,b=F(heavy,n),F(light,n)
    r=2
    y=1-r*b/x
    assert y>=x>=F(1,2)
    assert x+(r-1)*b/x+a/y<=1
    assert x-b/x>0 and a+2*b<=1
    masks=[[[sum(1<<((i+k)%n) for k in range(heavy if u==v else light))
             for i in range(n)] for v in range(3)] for u in range(3)]
    count=0
    for inds in product(range(n),repeat=3):
        ways=1
        for v in range(3):
            bad=masks[0][v][inds[0]]|masks[1][v][inds[1]]|masks[2][v][inds[2]]
            ways*=n-bad.bit_count()
        count+=ways
    lower=n**6*(x-b/x)*x**2*(1-a-2*b)
    assert count>=lower>=2*d**6
    print("K3,3",d,"p-heavy",a,"p-light",b,"computed",count,"certified bound",lower)
    return count,lower

assert fixture(8,2,2,F(1,2))[1]==F(5,2)*8**6
assert fixture(16,9,2,F(1,2))[1]==F(57,16)*16**6
fixture(20,4,2,F(3,5))

# Verify the scalar inequalities used to specialize the general formula;
# this is a separate integer grid of arguments, not a proof of the theorem.
N=0
for r in range(2,11):
    for i in range(0,201):
        b=F(i,800*r)
        y=1-2*r*b
        a=y*(F(1,2)-2*(r-1)*b)
        assert y>=F(1,2) and a+2*b<=F(1,2)
        assert F(1,2)-2*b>=F(1,4)
        assert 16*(F(1,2)-2*b)*(1-a-2*b)>=2
        N+=1
print("independently checked scalar lattice",N)
