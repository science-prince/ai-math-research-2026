
import json,time
s=time.monotonic();kmin,kmax=15,22;nmax=6*2**(kmax-2)+5
def mm(n):return (1<<n)-1
def rep(x,l,L):
 while l<L:x|=x<<l;l*=2
 return x&mm(L)
def inv(x,L):
 m=mm(L);x=(x^(x<<1))&m;d=3
 while d<L:x^=(x<<d)&m;d*=2
 return x
C=0; ans=[]
for l in range(kmax+1):
 m=1<<l;period=3*m;L=min(period*2,nmax+1)
 C=rep(C,min(period,nmax+1),L)
 E=(mm(max(0,L-m))<<m) if L<=m*2 else rep(mm(m)<<m,2*m,L)
 B=inv(C^E,L)
 x=B<<2;y=(B<<1)^E
 C=((x&C)|((x|C)&~y))&mm(L)
 if l>=kmin:
  h=(1,1,0,-1,-1,0)
  big=rep(1,6,L)
  for p in [0,4,5]:
   n=p+6*2**(l-2)
   pref=C&mm(n+1)
   score=sum(h[(n-j)%6]*((big<<j)&pref).bit_count() for j in range(6))
   bound=2*2**((l-1)//4)
   ans.append([l,p,n,score,bound,bound<abs(score)])
print('PACKED_SCORE',json.dumps(ans,separators=(',',':')),'rows',len(ans),'last',nmax,'seconds',time.monotonic()-s)
