#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
#ifndef Q
#define Q 500
#endif
#ifndef K1
#define K1 13
#endif
#ifndef M1
#define M1 9
#endif
constexpr int N=K1,M=M1,U=5*Q,S=1000000,F=2*S,NB=28-N;
int T[U+1][U+1],D,W[U+1],UB;
int hi[N],isH[N],mx;
long long nodes;int depth=0;
struct Box{
 int l[N],h[N];
 int yy(int i,int j,int a,int b)const{
  return min({T[a][l[j]],T[a][h[j]],T[b][l[j]],T[b][h[j]]});
 }
 int score(int i,int j)const{return yy(i,j,l[i],h[i]);}
 void show()const{
  for(int i=0;i<N;i++)printf("%c%d-%d ",isH[i]?'h':'l',l[i],h[i]);puts("");
 }
 bool prune(){
  int dist[N][N],amount[M][M];
  
  for(int z=0;z<8;z++){
   int sum=0;
   for(int a=0;a<M;a++)sum+=W[l[hi[a]]];
   if(sum>UB)return false;
   for(int a=0;a<M;a++){
    int i=hi[a];
    int ub=upper_bound(W,W+41*Q/10+1,UB-sum+W[l[i]])-W;
    h[i]=min(h[i],min(ub,h[mx]));
    l[mx]=max(l[mx],l[i]);
   }
   for(int i=0;i<N;i++)if(l[i]>=h[i])return false;
   for(int i=0;i<N;i++){
    dist[i][i]=0;
    for(int j=i+1;j<N;j++){
     if(h[i]+h[j]<2*Q)return false;
     int v=score(i,j);
     dist[i][j]=v;dist[j][i]=v-F;
    }
   }
   auto floyd=[&](){
    for(int k=0;k<N;k++)for(int i=0;i<N;i++){
      int x=dist[i][k];
      if(x+dist[k][i]>0)return false;
      for(int j=0;j<N;j++){
       dist[i][j]=max(dist[i][j],x+dist[k][j]);
       if(dist[i][j]>(i<j?F:0))return false;
      }
    }
    return true;
   };
   if(!floyd())return false;
   for(int a=0;a<M;a++)for(int b=0;b<M;b++)amount[a][b]=(b<a?-NB:0);
   for(int rep=0;rep<4;rep++){
    bool ch=false;
    for(int a=0;a<M;a++)for(int b=0;b<M;b++)if(a!=b){
      int i=hi[a],j=hi[b],f=T[l[i]][U]+T[l[j]][U];
      int top=F-(dist[i][j]+(a>b?F:0));
      int bound=NB-max(0,(top-f+D)/D);
      amount[a][b]=max(amount[a][b],bound-(b<a?NB:0));
    }
    for(int k=0;k<M;k++)for(int a=0;a<M;a++){
     int x=amount[a][k];
     if(x+amount[k][a]>0)return false;
     for(int b=0;b<M;b++){
      amount[a][b]=max(amount[a][b],x+amount[k][b]);
      if(amount[a][b]>(a<b?NB:0))return false;
     }
    }
    for(int a=0;a<M;a++)for(int b=0;b<M;b++)if(a!=b){
     int p=amount[a][b]+(b<a?NB:0);
     if(p<=0)continue;
     int i=hi[a],j=hi[b],f=T[l[i]][U]+T[l[j]][U];
     int v=f+(p-1)*D-(b<a?F:0);
     if(v>dist[i][j])dist[i][j]=v,ch=true;
    }
    if(!ch)break;
    if(!floyd())return false;
   }
   bool changed=false;
   for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(j!=i){
    int cap=min(-dist[j][i]+(i>j?F:0),-dist[i][j]+(j>i?F:0));
    if(l[i]<2*Q-h[j])l[i]=2*Q-h[j],changed=true;
    if(l[i]>=h[i])return false;
    if(yy(i,j,l[i],l[i]+1)>cap){
     int a=l[i]+1,b=h[i];
     if(yy(i,j,l[i],b)>cap)return false;
     while(b-a>1){int m=(a+b)/2;if(yy(i,j,l[i],m)>cap)a=m;else b=m;}
     l[i]=a;changed=true;
    }
    if(yy(i,j,h[i]-1,h[i])>cap){
     int a=l[i],b=h[i]-1;
     if(yy(i,j,a,h[i])>cap)return false;
     while(b-a>1){int m=(a+b)/2;if(yy(i,j,m,h[i])>cap)b=m;else a=m;}
     h[i]=b;changed=true;
    }
    if(l[i]>=h[i])return false;
   }
   if(!changed)break;
  }
  return true;
 }
 bool go(int z=1){
  depth=max(depth,z);
  if(++nodes>50000000){show();puts("CAP");return true;}
  if(!prune())return false;
  int k=-1,w=0,m=-1;
  for(int i=0;i<N;i++){
   if(h[i]-l[i]<=1)continue;
   int a=l[i],b=h[i],mid=(a+b)/2,val=b-a;
   if(isH[i]){
    int x=max(a,3*Q);
    val=(b-a)/32+3*max(0,b-x);
    if(b>x)mid=max(a+1,(x+b)/2);
    if(a<3167*Q/1000&&b>3167*Q/1000)mid=3167*Q/1000;
    if(b>3*Q&&a<3*Q&&b<3010*Q/1000)mid=3*Q;
    if(i==mx)val=6*max(0,b-max(a,3167*Q/1000))+(b-a)/80;else val/=3;
   } else{ val=2*(b-a);
   }
   if(k<0||val>w)k=i,w=val,m=mid;
  }
  if(k<0){show();puts("ALIVE");return true;}
  if(m<=l[k]||m>=h[k])m=(l[k]+h[k])/2;
  Box c=*this; c.h[k]=m;l[k]=m;
  return go(z+1)||c.go(z+1);
 }
};
#include "cos.h"
int main(){
 angles();
 D=T[41*Q/10][U];if(16*D<=F||D>T[U][U])abort();UB=F-NB*D;for(int i=0;i<=U;i++)W[i]=max(0,2*T[i][U]-D);
 assert(T[41*Q/10][U]==D&&is_sorted(W,W+41*Q/10+1));
 long long cases=0,total=0,deep=0;
 for(int bits=0;bits<(1<<N);bits++){
  if(__builtin_popcount((unsigned)bits)!=M)continue;
  bool leader=true;
  for(int sign:{-1,1})for(int shift=0;shift<N;shift++){
   int image=0;
   for(int i=0;i<N;i++)if((bits>>i)&1)image|=1<<((N+shift+sign*i)%N);
   if(image<bits)leader=false;
  }
  if(!leader)continue;
  ++cases;nodes=0;depth=0;Box root{};int g=0;
  for(int i=0;i<N;i++){
   isH[i]=(bits>>i)&1;
   if(isH[i]){hi[g++]=i;root.l[i]=21*Q/10;root.h[i]=41*Q/10;}
   else root.l[i]=0,root.h[i]=21*Q/10;
  }
  if(g!=M)abort();
  for(int m=0;m<M;m++){mx=hi[m];Box a=root;if(a.go())return 1;}
  total+=nodes;deep=max(deep,(long long)depth);
 }
 printf("PASS lows=%d necklaces=%lld nodes=%lld maxDepth=%lld D=%d\n",N-M,cases,total,deep,D);
}
