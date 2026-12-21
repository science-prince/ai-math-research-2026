from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

rng = Random(122107)
def trial(weights, d, W, t):
    D = 2*d
    N = t+2
    def w(p,x,q,y):
        if p>q:
            return w(q,y,p,x)
        return weights.get((p,x,q,y),0)
    def deg(p,x):
        return F(sum(w(p,x,q,y) for q in range(N) if q!=p for y in range(D)),W*d)
    def page(x,y,i):
        return sum((W-w(0,x,i,z))*(W-w(1,y,i,z)) for z in range(D))
    def root_num(r,z):
        xs = (z,) if r==0 else range(D)
        ys = (z,) if r==1 else range(D)
        ans = 0
        for x,y in product(xs,ys):
            factors = [W-w(0,x,1,y)]
            for i in range(2,N):
                factors.append(page(x,y,i) if r != i else
                    (W-w(0,x,i,z))*(W-w(1,y,i,z)))
            ans += prod(factors)
        return ans
    denom=W**(2*t+1)
    M=F(sum(w(0,x,1,y) for x,y in product(range(D),repeat=2)),W*d*d)
    Z=F(root_num(-1,0),denom*d**N)
    assert Z>=2**(t-2)*(2+2*M)
    kpol,kpage,kmarked,ksparse=0,0,0,0
    for r,z in product(range(N),range(D)):
        msg=F(root_num(r,z),denom*d**(N-1))
        assert deg(r,z)<=1
        tar = 2-deg(r,z)
        if r<2:
            a=sorted([F(sum(w(r,z,i,y) for y in range(D)),d*W) for i in range(2,N)],reverse=True)
            assert msg>=prod(2-v for v in a[2:])*tar
            kpol +=1
        elif t>=3:
            assert msg>=2**(t-3)*F(3,4)*tar
            kpage +=1
        if t>=6:
            # All continuation multipliers pessimistically set to 3/4.
            assert msg*F(3,4)**(t+1)>=F(3,4)*tar
            kmarked +=1
        if t in (3,4,5):
            assert msg*F(3,4)**(2*(t-3))>=F(3,4)*tar
            ksparse +=1
        if t==2 and r<2:
            assert msg*F(3,4)>=F(3,4)*tar
            ksparse +=1
    return kpol,kpage,kmarked,ksparse

def random_book(d,W,t,chord,density):
    D=2*d
    budget={(p,x):d*W for p in range(t+2) for x in range(D)}
    arms=[(p,i) for p in (0,1) for i in range(2,t+2)]
    if chord:
        arms.append((0,1))
    options=[(p,x,q,y) for p,q in arms for x,y in product(range(D),repeat=2)]
    rng.shuffle(options)
    ws={}
    for p,x,q,y in options:
        if rng.randrange(100)>=density: continue
        m=min(W,budget[p,x],budget[q,y])
        a=rng.randrange(1,m+1) if m else 0
        budget[p,x]-=a
        budget[q,y]-=a
        ws[p,x,q,y]=a
    return ws

def brute_counts(W,d,N,ws):
    D=2*d
    E=tuple((p,q) for p,q in sorted({(p,q) for p,x,q,y in ws}))
    def w(p,x,q,y):
        return ws.get((p,x,q,y),0)
    arr=[0]*N
    backward=[[(p,q) for p,q in E if q==i] for i in range(N)]
    def go(i,num):
        if i==N: return num
        s=0
        for z in range(D):
            arr[i]=z
            v=num*prod(W-w(p,arr[p],q,z) for p,q in backward[i])
            if v: s+=go(i+1,v)
        return s
    return F(go(0,1),W**len(E)*d**N)

def mixed_trial(case,d,W,chord):
    # Each starts with a K_{2,6}; add choice of attached bridge/cycle/book.
    arms=[(p,i) for p in (0,1) for i in range(2,8)]
    if chord: arms.append((0,1))
    if case==0: # bridge glued at page
        N=9
        arms +=[(3,8)]
    elif case==1: # 3-cycle glued at pole
        N=10
        arms +=[(0,8),(0,9),(8,9)]
    elif case==2: # 4-cycle and leaf joined to page and then cycle part
        N=12
        arms +=[(5,8),(8,9),(9,10),(5,10),(9,11)]
    elif case<4: # another K_{2,6} glued at a page of the first
        N=15
        arms +=[(6,i) for i in range(9,15)]+[(8,i) for i in range(9,15)]
    else:
        # Add a smaller book on 6 as one chosen pole. Its other attachments are leaves.
        t=case-2
        k=2*(t-3) if t>=3 else 1
        N=9+t+k
        arms +=[(6,i) for i in range(9,9+t)]+[(8,i) for i in range(9,9+t)]+[(6,8)]
        sites=([8]+list(range(9,9+t)))[:k]
        arms +=[(p,9+t+j) for j,p in enumerate(sites)]
    D=2*d
    budget={(p,x):d*W for p in range(N) for x in range(D)}
    opts=[(p,x,q,y) for p,q in arms for x,y in product(range(D),repeat=2)]
    rng.shuffle(opts)
    ws={}
    for p,x,q,y in opts:
        m=min(W,budget[p,x],budget[q,y])
        a=rng.randrange(m+1)
        if a:
            ws[p,x,q,y]=a
            budget[p,x]-=a
            budget[q,y]-=a
    v=brute_counts(W,d,N,ws)
    assert v>=F(9,4)

def finite_square_caps():
    n=0
    for t in range(1,5):
        for xs in product(range(9),repeat=t):
            S=sum(xs)
            if S>16: continue
            cap=S*S if S<=8 else 64+(S-8)**2
            assert sum(x*x for x in xs)<=cap
            n+=1
    return n

def main():
    kpol=kpage=kmarked=ksparse=0
    n=0
    for t in range(2,11):
        for d,W,chord in product((1,2,3),(1,3),(False,True)):
            for r in range(9):
                n+=1
                weights=random_book(d,W,t,chord,19+10*r)
                p,q,m,s=trial(weights,d,W,t)
                kpol+=p; kpage+=q; kmarked+=m; ksparse+=s
                if r==0 and d==1 and t<=4:
                    assert brute_counts(W,d,t+2,weights)>=2**(t-1)
    # Saturated near-extremizer: 0-1 paired identical page-neighborhoods;
    # K_{2,2} count is exactly 2 and nontrivial extras multiply by 2.
    for t in range(2,10):
        ws={(0,0,2,0):1,(1,0,2,1):1,(0,1,3,0):1,(1,1,3,1):1}
        trial(ws,1,1,t)
        assert brute_counts(1,1,t+2,ws)==2**(t-1)
    mixed=0
    for case,W,chord in product(range(8),(1,3),(False,True)):
        for j in range(8 if case<4 else 1):
            mixed_trial(case,1,W,chord)
            mixed+=1
    for t in range(6,80):
        assert 2**(t-3)*F(3,4)**(t+1)>=1
    print(f'{n} seeded exact book templates, 8 additional tight book templates')
    print(f'{kpol} pole choices, {kpage} page choices, {kmarked} all-marked and {ksparse} sparse-mark envelope checks (seeded)')
    print(f'{mixed} brute mixed-block examples; {finite_square_caps()} capped square test tuples')
    print('No numerical tolerances. All tests are supplemental, not an exhaustive graph theorem.')

if __name__=='__main__':
    main()
