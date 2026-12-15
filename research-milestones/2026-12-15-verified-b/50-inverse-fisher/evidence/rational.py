"""Finite exact stress tests of the rational threshold inequalities."""
from fractions import Fraction as Q
def positive(a,b,c,d,closed):
    if a<=0:return False
    end=a+d*(b+c*d)
    if end<0 or closed and end==0:return False
    if c>0 and 0< -b < 2*c*d and 4*a*c<=b*b:return False
    return True
def good(a,t,k,d,closed):
    return positive(a,-(t+1),k,d,closed) and positive(1-a,-t,-k,d,closed)
def stress():
    count=both=quad=affine=eq=0
    for d in map(Q,['1/64','1/8','1/4','1/2','2/3','7/8','31/32','255/256']):
        low=d*d*(1+d)/(1-d+2*d*d)
        for closed in [True,False]:
            assert good((1+d)/2,(1-d)/(2*d),Q(0),d,closed)==(not closed)
            for a in [Q(k,24) for k in range(1,24)]+[(1+d)/2,d,d/2]:
                b=1-a
                if a<=d/2 and 4*a*b>d*d:
                    assert good(a,Q(0),(1/(4*a)+b/d**2)/2,d,closed)
                if a>d/2:
                    assert good(a,Q(0),(max(0,(d-a)/d**2)+min(1/(2*d),b/d**2))/2,d,closed)
                for t in [Q(k,24)*(1-d)/(2*d) for k in range(26)]:
                    v=a*b/(b+t*t)
                    lower=(d*(1+t)-a)/d**2
                    upper=(b-d*t)/d**2
                    for k in [Q(0),lower,upper,(lower+upper)/2,(1+t)**2/(4*a),-t*t/(4*b),Q(1),Q(-1),Q(2),Q(-2)]:
                        count+=1
                        if good(a,t,k,d,closed):
                            assert v>Q(1,2) or 4*v*(1-v)>d*d
                            if k==0:
                                assert v>=low and ((v==low)==(not closed and a==(1+d)/2 and t==(1-d)/(2*d)))
                                if v==low:eq+=1
                                affine+=1
                            else:quad+=1
                        if not closed and good(a,t,k,d,True):
                            assert good(a,t,k,d,False)
                            both+=1
    print('exact tests',count,'valid affine',affine,'affine equalities',eq,'valid non-affine',quad,'paired closed tests',both)
stress()
