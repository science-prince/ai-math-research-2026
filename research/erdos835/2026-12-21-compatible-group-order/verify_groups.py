from functools import cache
from itertools import product
from math import gcd,lcm
Q=(3,5,7)
forms={2:((15,8),(16,5),(16,6),(16,7)),3:((10,5),),5:((6,3),),7:((4,2),)}
central={3:[3,6,15,30],5:[5,10,15,30],7:[7,14]}
@cache
def divs(n): return [d for d in range(1,n+1) if n%d==0]
def cyc(n,m,start=0,o=1):
    ds=divs(m)
    if start==len(ds):
        if n==0 and o==m: yield ()
        return
    d=ds[start]
    for k in range(n//d+1):
        for t in cyc(n-k*d,m,start+1,lcm(o,d) if k else o): yield (d,)*k+t
def power_count(t,k,j): return sum(gcd(x,k) for x in t if x//gcd(x,k)==j)
def sig(m):
    for x,y in product(cyc(32,m),cyc(17,m)):
        if any((power_count(x,m//q,q),power_count(y,m//q,q)) not in ss for q,ss in forms.items() if m%q==0): continue
        if m%4==0 and (power_count(x,m//4,4)!=8 or power_count(y,m//4,4)!=3 or power_count(y,m//4,1) not in (1,3)): continue
        yield x,y

def act(g,ss,n,budget,pts):
    budget=tuple(k if s else 0 for k,s in zip(budget,ss))
    options=[]
    for l in divs(g):
        h=g//l
        if l>n or pts and h%2==0: continue
        contrib=[]
        for q,s,b in zip(Q,ss,budget):
            contrib.append([0] if not s or h%q else [l*k//s for k in divs(h//q) if k<=s and k%q==1 and l*k%s==0 and l*k//s<=b])
        options.extend((l,f) for f in product(*contrib))
    @cache
    def rec(n,remaining,i):
        if n==0: return {()} if not any(remaining) else set()
        return {(l,)+tail for j,(l,r) in enumerate(options) if j>=i and l<=n and all(x<=y for x,y in zip(r,remaining)) for tail in rec(n-l,tuple(y-x for x,y in zip(r,remaining)),j)}
    return sorted(rec(n,budget,0))

def opts(q,g):
    if g%q: return [(0,0,0)]
    return [(c,a,g//(c*a)) for c,a in product(central[q],divs(q-1)) if g%(c*a)==0 and (g//(c*a))%q==1]
def profiles(g):
    for p in product(*(opts(q,g) for q in Q)):
        (c3,_,s3),(c5,_,s5),(c7,_,s7)=p
        if (c3>=15)!=(c5>=15) or c3>=15 and s3!=s5: continue
        t=s3 if c3>=15 else 0
        if (32+4*s3+8*s5+24*s7+16*t)%g: continue
        occupied=1+2*s3+4*s5+6*s7+8*t+2*s3*{6:1,30:5}.get(c3,0)+4*s5*{10:1,30:3}.get(c5,0)+6*s7*(c7==14)
        if occupied>g: continue
        ss=s3,s5,s7
        a,b=act(g,ss,32,(2,2,4),True),act(g,ss,17,(2,2,3),False)
        if a and b: yield p,a,b
raw={m:len(list(sig(m))) for m in divs(420)}
assert {m:r for m,r in raw.items() if r}=={1:1,2:4,3:1,4:2,5:1,6:2,7:1,10:2,14:2,15:1}
assert [(32+(q*q-1)*f)%(q*q) for q,f in zip(Q,(2,2,4))]==[3,5,28]
A={g:t for g in sorted(2**e*d for e in range(6) for d in divs(105)) if (t:=list(profiles(g)))}
assert list(A)==[1,2,3,4,5,6,7,8,10,12,14,15,16,21,24,28,30,32,48,56,60,80,84,96,112,160,168,224,240,336,480,672]
print('order: centralizer/normalizer-index/Sylow-count profiles; point and color orbit lengths')
removed={56,80,84,112,160,168,224,240,336,480,672}
for g in sorted(removed):
    print(g,A[g])
assert all(t[1]==[(16,16)] for g in (80,112,240,336) for t in A[g])
assert all(t[1]==[(32,)] for g in (160,224,480,672) for t in A[g])
assert all(t[0][2]==(7,1,8) for t in A[56])
assert all(t[0][1]==(5,1,16) for t in A[80])
assert all(t[2]==[(3,7,7)] and t[0][2]==(14,6,1) for t in A[84])
assert all(t[2]==[(3,7,7),(3,14)] and t[0][2]==(7,3,8) for t in A[168])
assert all(t[0][0][0]>=15 and t[0][1][0]>=15 for g in (240,480) for t in A[g])
assert all(t[0][0][:2]==(30,1) for t in A[480] if t[0][0][0]==30)
assert all(t[0][2]==(14,2,8) for t in A[224])
final=[g for g in A if g not in removed]
print('scalar cases:',len(A),'; after paper exclusions:',final)
assert max(final)==96 and [g for g in final if not g%7]==[7,14,21,28]
