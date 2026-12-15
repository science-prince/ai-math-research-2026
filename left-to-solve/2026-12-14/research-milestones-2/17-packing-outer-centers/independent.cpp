// Independent audit: enumerate every binary word after rotating a maximum to 0,
// with reversal only. Signed paths are replaced by clockwise arc lower bounds.
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;
using cpp_int=mpz_class;
constexpr int n=13, b=15, q=400, A=41*q/10, C=21*q/10, R=5*q;
constexpr int s=2000000, F=2*s;
int angle[R+1][R+1], weight[A+1], d;
int active[n],p;
long long visited=0;int maxDep=0;
bool valid(int i,int j,int t){
 if(t==0)return true;
 if(i-j>=2*q||t<0||t>=s)return false;
 // Ordinary angles only. Verify 2*i*j*cosLower(x) >= i*i+j*j-4*q*q
 // by Horner on the degree-22 Taylor polynomial, with exact integers.
 cpp_int x=cpp_int(3141592654L)*t; x*=x;
 cpp_int y=cpp_int(1000000000L)*s; y*=y;
 cpp_int a=1,v=1;
 for(int k=11;k>0;k--){
  v*=y*(2*k)*(2*k-1);
  a=v-x*a;
 }
 return a*(2*i*j)>=v*(i*i+j*j-4*q*q);
}
void init(){
 for(int i=0;i<=R;i++)for(int j=0;j<=i;j++){
  int t;
  if(i-j>=2*q)t=0;
  else if(i+j<=2*q)t=s;
  else{
   // A floating-point guess only. Every nonzero lower bound is certified above.
   t=(int)(s*acos((i*i+j*j-4.*q*q)/(2.*i*j))/3.141592654);
   if(t<0||t>s)abort();
   while(!valid(i,j,t))--t;
  }
  angle[i][j]=angle[j][i]=t;
 }
 d=angle[R][A];
 if(d>angle[R][R]||16*d<=F)abort();
 for(int i=0;i<=A;i++){
  weight[i]=max(0,2*angle[i][R]-d);
  if(i&&weight[i]<weight[i-1])abort();
 }
}
struct Segment{
 int a,b;
 int theta(Segment y)const{
  return min(min(angle[a][y.a],angle[b][y.a]),min(angle[a][y.b],angle[b][y.b]));
 }
};
using Mat=array<array<int,n>,n>;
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
 Segment r[n];
 bool reject(){
  for(int loop=0;loop<7;loop++){
   int total=d*b;
   for(auto x:r)total+=weight[x.a];
   if(total>F)return true;
   for(auto &x:r){
    r[0].a=max(r[0].a,x.a);x.b=min(x.b,r[0].b);
    while(x.a<x.b&&total-weight[x.a]+weight[x.b-1]>F)x.b--;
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
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
    auto &x=r[i];auto y=r[j];
    auto no=[&](int a){
     Segment test{a,a+1};return a+1+y.b<2*q||test.theta(y)>F-max(G[i][j],G[j][i]);
    };
    int was=x.b-x.a;
    while(x.a<x.b&&no(x.a))x.a++;
    while(x.a<x.b&&no(x.b-1))x.b--;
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
    if(i==0)val=(b-a)/100+7*max(b-max(a,3167*q/1000),0);
    mid=(b+max(a,3*q))/2;
    int u=3167*q/1000;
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
 for(int z=0;z<=7;z++){
  int count=0;visited=0;maxDep=0;
  for(int word=0;word<(1<<(n-1));word++)if(__builtin_popcount((unsigned)word)==z){
   int rev=0;
   for(int i=0;i<n-1;i++)rev=2*rev+((word>>i)&1);
   if(word>rev)continue;
   State x{};p=0;
   for(int i=0;i<n;i++){
    if(i>0&&((word>>(i-1))&1))x.r[i]={0,C};
    else {x.r[i]={C,A};active[p++]=i;}
   }
   count++;
   if(!x.noBox()){printf("word=%d\n",word);return 1;}
  }
  printf("PASS lows=%d anchored=%d nodes=%lld depth=%d D=%d\n",z,count,visited,maxDep,d);fflush(stdout);
 }
}
