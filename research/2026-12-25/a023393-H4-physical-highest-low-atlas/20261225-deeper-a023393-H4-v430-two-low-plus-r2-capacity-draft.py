import functools,itertools,json,math,resource,sys
resource.setrlimit(resource.RLIMIT_AS,(100*1024**2,100*1024**2))
C=10**6; D=10**15; P=3141592654
@functools.cache
def tick(i,j):
    a,b=sorted((i,j))
    if b-a>=2000:return 0
    q=(a*a+b*b-4000000)*720*D**6
    L,H=0,C
    while L+1<H:
        m=(L+H)//2;x=(P*m)**2
        if 2*a*b*(720*D**6-360*D**4*x+30*D**2*x*x-x*x*x)>=q:L=m
        else:H=m
    return L
def bound(l,h,u):return min(tick(l,u),tick(min(h,u),u))
def norm(L,H):
    L=L[:];H=H[:]
    for i in (1,0):H[i]=min(H[i],H[i+1])
    for i in range(3):
        for j in range(3):
            if i!=j:L[i]=max(L[i],math.isqrt(max(0,4000000-H[j]**2)))
    for i in (1,2):L[i]=max(L[i],L[i-1])
    return (L,H) if all(a<=b for a,b in zip(L,H)) else None
def scores(L,H,U,K):
    w={}
    for a,b in itertools.combinations(range(3),2):
        w[a,b]=w[b,a]=bound(L[a],H[a],H[b])
    perim=w[0,1]+w[0,2]+w[1,2]-C
    if perim>0:return ('perim',perim)
    N=bound(2586,U,U);M=bound(2586,U,K)
    RN=[bound(L[i],H[i],U) for i in range(3)]
    MK=[bound(L[i],H[i],K) for i in range(3)]
    margins=[]
    for a,b in itertools.combinations(range(3),2):
        c=3-a-b
        cap=C-w[a,c]-w[c,b]
        stay=min(RN[a]+RN[b]+N,RN[a]+M+MK[b],MK[a]+M+RN[b])
        margins.append(stay-cap)
    return ('capacity',min(margins)) if min(margins)>0 else None
S=[]
for U,K in ((3195,3785),(3183,3793),(3181,3796)):
    # Only three small radii; r2<=2.193 contradicts the actual double-gap constraints.
    n=0;left=[];closures=[]
    def run(L,H):
        global n
        if n>=64:left.append((L,H,'cap'));return None
        n+=1
        z=norm(L,H)
        if z is None:return ('radial',)
        L,H=z
        why=scores(L,H,U,K)
        if why:
            closures.append((L,H,why));return why
        i=max(range(3),key=lambda i:H[i]-L[i])
        if H[i]-L[i]<5:left.append((L,H,'width'));return None
        m=(L[i]+H[i])//2;A=H[:];B=L[:];A[i]=m;B[i]=m
        return ('split',i,m,run(L,A),run(B,H))
    tree=run([1000,1414,1414],[1960,1960,2193])
    S.append(dict(U=U,K=K,nodes=n,verified=len(closures),counts={k:sum(1 for _,_,x in closures if x[0]==k) for k in ('perim','capacity')},
                  min=min((x[1] for _,_,x in closures),default=None),unresolved=left,tree=tree,leaves=closures))
print(json.dumps(dict(summary=[{k:v for k,v in row.items() if k not in ('tree','leaves')} for row in S],
                      certificate=S,endpoint_queries=tick.cache_info().currsize),separators=(',',':')))
sys.exit(0 if all(not row['unresolved'] for row in S) else 3)
