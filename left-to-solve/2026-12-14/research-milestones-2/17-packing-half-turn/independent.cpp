// Independent audit: enumerate every binary word after rotating a maximum to 0,
// with reversal only. Signed paths are replaced by clockwise arc lower bounds.
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using cpp_int=mpz_class;
constexpr int q=5000, A=422*q/100, C=215*q/100, R=25073;
constexpr int s=2000000,F=s;
static int n,b;
int weight[A+1],d;
int active[14],p;
long long visited=0;int maxDep=0;
constexpr long Unit=10000000000000000L;
long cosine[s];
static long enclose(int t){
 cpp_int x=cpp_int(3141592654L)*t; x*=x;
 cpp_int y=cpp_int(1000000000L)*s; y*=y;
 cpp_int a=1,v=1;
 for(int k=11;k>0;k--){
  v*=y*(2*k)*(2*k-1);
  a=v-x*a;
 }

 a*=Unit;
 mpz_class c;
 mpz_fdiv_q(c.get_mpz_t(),a.get_mpz_t(),v.get_mpz_t());
 if(!c.fits_slong_p())abort();
 return c.get_si();
}
int reach[R+1];
static int exact_angle(int i,int j){
 if(i-j>=2*q)return 0;
 if(i+j<=2*q)return s;
 // Untrusted hint; all nonzero lower bounds are checked with integral arithmetic.
 int t=(int)(s*acos((i*i+j*j-4.*q*q)/(2.*i*j))/3.141592654);
 if(t<0||t>=s)abort();
 while(t>0&&__int128(2)*i*j*cosine[t]<__int128(Unit)*(i*i+j*j-4*q*q))t--;
 return t;
}
struct Line{
 int i;
 int operator[](int j)const{
  if(j==R)return reach[i];
  constexpr int length=(1<<21);
  static int tag[length],val[length];
  int a=max(i,j),b=min(i,j);
  int t=a*32768+b+1;
  int k=(unsigned(t)*0x9e37793bu)>>11;
  if(tag[k]!=t){tag[k]=t;val[k]=exact_angle(a,b);}
  return val[k];
 }
};
struct Table{Line operator[](int i)const{return {i};}}angle;
void init(){
 for(int i=0;i<s;i++)cosine[i]=enclose(i);
 for(int i=0;i<=R;i++)reach[i]=exact_angle(R,i);
 d=angle[R][R];
 if(d>angle[A][R]||d>angle[A][A]||8*d<=F)abort();
 if(4*min({angle[q][q],angle[q][C],angle[C][C]})<=F)abort();
 for(int i=0;i<=A;i++){
  weight[i]=min(d,max(0,2*angle[i][R]-d));
  if(i&&(weight[i]<weight[i-1]||reach[i]<reach[i-1]))abort();
 }
}
struct Segment{
 int a,b;
 int theta(Segment y)const{
  return min(min(angle[a][y.a],angle[b][y.a]),min(angle[a][y.b],angle[b][y.b]));
 }
};
using Mat=array<array<int,14>,14>;
bool close(Mat &D,int m,int full){
 for(int k=m-1;k>=0;k--)for(int i=0;i<m;i++)if(i!=k){
  if(D[i][k]+D[k][i]>full)return false;
  for(int j=0;j<m;j++)if(i!=j&&k!=j){
   int extra=((k-i+m)%m>(j-i+m)%m)?full:0;
   D[i][j]=max(D[i][j],D[i][k]+D[k][j]-extra);
   if(D[i][j]>full)return false;
  }
 }
 return true;
}
struct State{
 Segment r[14];
 bool reject(){
  for(int loop=0;loop<7;loop++){
   int total=d*b;
   for(int i=0;i<n;i++)total+=weight[r[i].a];
   if(total>F)return true;
   for(int i=0;i<n;i++){auto &x=r[i];
    r[0].a=max(r[0].a,x.a);x.b=min(x.b,r[0].b);
    x.b=min(x.b,int(upper_bound(weight,weight+A+1,F-total+weight[x.a])-weight));
    if(x.b<=x.a)return true;
   }
   Mat G{},K{};
   for(int i=0;i<n;i++)for(int j=0;j<i;j++){
    if(r[i].b+r[j].b<2*q)return true;
    G[i][j]=G[j][i]=r[i].theta(r[j]);
   }
   for(int t=0;t<5;t++){
    if(!close(G,n,F))return true;
    for(int i=0;i<p;i++)for(int j=0;j<p;j++)if(i!=j){
     const int x=active[i],y=active[j];
     int e=angle[r[x].a][R]+angle[r[y].a][R];
     for(int c=b;c>0;c--){
      if(G[x][y]+e+(c-1)*d<=F)break;
      K[i][j]=max(K[i][j],b-c+1);
     }
    }
    if(!close(K,p,b))return true;
    bool more=false;
    for(int i=0;i<p;i++)for(int j=0;j<p;j++)if(K[i][j]>0){
     const int x=active[i],y=active[j];
     int z=angle[r[x].a][R]+angle[r[y].a][R]+d*(K[i][j]-1);
     more|=z>G[x][y];G[x][y]=max(z,G[x][y]);
    }
    if(!more)break;
   }
   bool changed=false;
   for(int i=0;i<p;i++)for(int j=0;j<p;j++)if(K[i][j]>0){
    auto &r1=r[active[i]];
    int t=F-G[active[j]][active[i]]-(K[i][j]-1)*d-reach[r[active[j]].a];
    if(reach[r1.a]>t)return true;
    if(reach[r1.b-1]>t){r1.b=int(upper_bound(reach+r1.a,reach+r1.b,t)-reach);changed=true;}
   }
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
    auto &x=r[i];auto y=r[j];
    auto no=[&](int a,int z){
     Segment test{a,z};return z+y.b<2*q||test.theta(y)>F-max(G[i][j],G[j][i]);
    };
    int was=x.b-x.a;
    if(no(x.a,x.a+1)){
     for(int k=x.b-x.a;k>0;k/=2)while(x.a+k<=x.b&&no(x.a,x.a+k))x.a+=k;
    }
    if(x.a<x.b&&no(x.b-1,x.b)){
     for(int k=x.b-x.a;k>0;k/=2)while(x.a+k<=x.b&&no(x.b-k,x.b))x.b-=k;
    }
    if(x.a==x.b)return true;
    changed|=(was!=x.b-x.a);
   }
   if(!changed)break;
  }
  return false;
 }
 bool noBox(int dep=1){
  visited++;maxDep=max(maxDep,dep);if(reject())return true;
  int idx=-1,cut=0,best=-1;
  for(int i=0;i<n;i++){
   auto [a,b]=r[i];if(b==a+1)continue;
   int val=2*(b-a),mid=(a+b)/2;
   if(a>=C){
    val=(b-a)/60+max(b-max(a,3*q),0);
    if(i==0)val=(b-a)/100+7*max(b-max(a,3182*q/1000),0);
    mid=(b+max(a,3*q))/2;
    int u=3182*q/1000;
    if(a<u&&u<b)mid=u;
    if(mid>=b||mid<=a)mid=(a+b)/2;
   }
   if(val>best)best=val,idx=i,cut=mid;
  }
  if(idx<0){
   for(auto [a,b]:r)printf("%d:%d ",a,b);
   puts("UNRESOLVED");return false;
  }
  State left=*this;left.r[idx].b=cut;r[idx].a=cut;
  return left.noBox(dep+1)&&noBox(dep+1);
 }
};
int main(){
 init();
 for(n=7;n<=14;n++){b=14-n;
  int count=0;visited=0;maxDep=0;
  for(int word=0;word<(1<<(n-1));word++)if(__builtin_popcount((unsigned)word)<=3){
   int rev=0;
   for(int i=0;i<n-1;i++)rev=2*rev+((word>>i)&1);
   if(word>rev)continue;
   State x{};p=0;
   for(int i=0;i<n;i++){
    if(i>0&&((word>>(i-1))&1))x.r[i]={q,C};
    else {x.r[i]={C,A};active[p++]=i;}
   }
   count++;
   if(!x.noBox()){printf("word=%d\n",word);return 1;}
  }
  printf("PASS inner=%d anchored=%d nodes=%lld depth=%d D=%d\n",n,count,visited,maxDep,d);fflush(stdout);
 }
}
