from time import monotonic
from hashlib import sha256
pairs=[(0,7),(0,8),(1,2),(1,7),(1,8),(2,5),(2,6),(2,7),(3,8),(4,7),(5,7),(5,8),(6,8),(7,8)]
B=64; WIDTH=39
def common(t,u,D):
    s,w=str(t),str(u)
    if len(s)!=len(w):return True
    for a,b in zip(s,w):
        if a!=b:return True
        if a in D:return False
    return True
def leading(D):
    d,f=D; S={str(d),str(f)}; P=[[0]]
    for k in range(WIDTH):
        L=[]
        for u in P[-1]:
            for a in D:
                v=10*u+a
                if not v:continue
                lo=90*v+9*d;hi=90*v+10*f
                if all(common(lo**e//(90**e),hi**e//(90**e),S) for e in (2,3)):L.append(v)
        P.append(L)
    return P
def trailing(D):
    S=[[0]];p=1
    for k in range(WIDTH):
        S.append([v for u in S[-1] for a in D for v in [u+p*a]
                  if v*v//p%10 not in D and v*v*v//p%10 not in D])
        p*=10
    return S
def one(D):
    d0,d1=map(str,D); ds={d0,d1}; got=set(); h=sha256()
    P=leading(D);S=trailing(D); pp=[10**k for k in range(WIDTH+1)]
    good3=[d0 not in f'{x:03d}' and d1 not in f'{x:03d}' for x in range(1000)]
    pairs_checked=survive_m=0
    for L in range(57,B+1):
        k=min(range(max(1,L-WIDTH),min(L,WIDTH+1)),key=lambda k: len(S[k])*len(P[L-k]))
        mod=pp[k]; N=10**9
        pairs_checked+=len(P[L-k])*len(S[k])
        filt=k>=9
        if filt: 
            balls=[(s,s%N,s*s%N,s*s//mod%N,s*s*s//mod%N) for s in S[k]]
        else: balls=[(s,0,0,0,0) for s in S[k]]
        new=0
        for p in P[L-k]:
            x=p*mod;pa=2*p%N;pb=3*p%N
            for s,r,r2,q2,q3 in balls:
                if filt:
                    a=(q2+pa*r)%N
                    if not (good3[a%1000] and good3[a//1000%1000] and good3[a//1000000]):continue
                    b=(q3+pb*r2)%N
                    if not (good3[b%1000] and good3[b//1000%1000] and good3[b//1000000]):continue
                new+=1
                n=x+s
                z=n*n;z2=str(z)
                if d0 in z2 or d1 in z2:continue
                z3=str(z*n)
                if d0 in z3 or d1 in z3 or set(str(n))!=ds:continue
                got.add(n)
        survive_m+=new
        h.update(f'{L}:{k}:{len(P[L-k])}:{len(S[k])}:{new};'.encode())
    return pairs_checked,survive_m,sorted(got), h.hexdigest()
start=monotonic()
out=set()
for D in pairs:
    a,b,got,dig=one(D);out.update(got)
    print(D,a,b,got,dig,flush=True)
print('union',sorted(out),'elapsed',monotonic()-start,flush=True)
