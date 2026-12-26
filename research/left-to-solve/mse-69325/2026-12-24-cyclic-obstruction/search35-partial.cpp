// Exploratory positive search only. Timeout is not an impossibility result.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct RNG{
 uint64_t s;
 uint64_t raw(){uint64_t x=s;x^=x<<13;x^=x>>7;x^=x<<17;return s=x;}
 int below(int n){return raw()%n;}
 double d(){return (raw()>>11)*0x1.0p-53;}
};
constexpr int C=8,N=32,G=7,R=2,P=320;
constexpr int divs[8]={0,4,8,12,17,22,27,32};
using Config=array<array<int,N>,R>;
static int edge[N][N],cap[P],group[N];
struct Search{
 array<int,P> n{};Config w{};int cost=0;RNG rng;
 Search(uint64_t seed):rng{seed}{
   for(auto &v:w){iota(v.begin(),v.end(),0);for(int i=N-1;i>0;i--)swap(v[i],v[rng.below(i+1)]);}
   refresh();
 }
 int inc(int i){int d=n[i]>=cap[i];++n[i];return d;}
 int dec(int i){--n[i];return n[i]>=cap[i];}
 void refresh(){
   n.fill(0);cost=0;
   for(int j=0;j<R;j++)for(int g=0;g<G;g++)
    for(int i=divs[g];i<divs[g+1];i++){
     if(g<3)cost+=inc(260+g*C+w[j][i]/4);
     for(int k=i+1;k<divs[g+1];k++)cost+=inc(edge[w[j][i]][w[j][k]]);
    }
 }
 int change(int j,int x,int y){
   int v=w[j][x],u=w[j][y],d=0;int a=group[x],b=group[y];assert(a!=b);
   if(a<3){d-=dec(260+a*C+v/4);d+=inc(260+a*C+u/4);}
   if(b<3){d-=dec(260+b*C+u/4);d+=inc(260+b*C+v/4);}
   for(int k=divs[a];k<divs[a+1];k++)if(k!=x)d-=dec(edge[v][w[j][k]]);
   for(int k=divs[b];k<divs[b+1];k++)if(k!=y)d-=dec(edge[u][w[j][k]]);
   for(int k=divs[a];k<divs[a+1];k++)if(k!=x)d+=inc(edge[u][w[j][k]]);
   for(int k=divs[b];k<divs[b+1];k++)if(k!=y)d+=inc(edge[v][w[j][k]]);
   swap(w[j][x],w[j][y]);cost+=d;return d;
 }
 bool check() const {
   bool meet[35][35]={};
   for(int j=0;j<R;j++)for(int sh=0;sh<4;sh++)for(int g=0;g<G;g++){
    int pts[5],k=0;
    if(g<3)pts[k++]=32+g;
    for(int i=divs[g];i<divs[g+1];i++){int a=w[j][i];pts[k++]=a/4*4+(a%4+sh)%4;}
    assert(k==5);
    for(int i=0;i<5;i++)for(int t=i+1;t<5;t++){
     int a=pts[i],b=pts[t];if(meet[a][b])return false;
     meet[a][b]=meet[b][a]=true;
    }
   }
   return true;
 }
 void save(ostream &o) const {
  for(auto &v:w){for(int i=0;i<N;i++)o<<v[i]<<" ";o<<"\n";}
 }
};
int main(int argc,char **argv){
 int sec=argc>1?atoi(argv[1]):60;
 uint64_t seed=argc>2?strtoull(argv[2],nullptr,10):74849;
 for(int g=0;g<G;g++)for(int i=divs[g];i<divs[g+1];i++)group[i]=g;
 fill(cap,cap+P,1);cap[300]=0;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){
  int i=a/4,j=b/4,bm=(b%4+4-a%4)%4;
  edge[a][b]=edge[b][a]=i==j?(bm==2?300:290+i):4*(C*i+j)+bm;
 }
 Search s(seed);int best=s.cost;Config record=s.w;
 auto start=chrono::steady_clock::now();
 for(int epoch=0;;epoch++){
  if(epoch%5==0) s=Search(s.rng.raw());
  else{
   s.w=record;s.refresh();
   int p=4+s.rng.below(18);
   while(p--){int j=s.rng.below(R),x=s.rng.below(N),y;
    do{y=s.rng.below(N);}while(group[x]==group[y]);s.change(j,x,y);}
  }
  const int length=500000;
  double T=(epoch%5==0?1.8:1.05);
  double E[12];for(int z=0;z<12;z++)E[z]=exp(-z/T);
  for(int it=0;it<length;it++){
   if((it&255)==0){
      T*=0.999;
      for(int z=0;z<12;z++)E[z]=exp(-z/T);
   }
   if((it&32767)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec){
      cout<<"stopped "<<best<<" epoch "<<epoch<<" iter "<<it<<"\n";s.w=record;s.save(cout);return 0;
   }
   int j=s.rng.below(R),x=s.rng.below(N),y;
   do{y=s.rng.below(N);}while(group[x]==group[y]);
   int delta=s.change(j,x,y);
   if(delta>0 && (delta>=12 || s.rng.d()>=E[delta])){const int rev=s.change(j,x,y);assert(rev==-delta);}
   if(s.cost<best){
    best=s.cost;record=s.w;
    cerr<<"best "<<best<<" epoch "<<epoch<<" iter "<<it<<"\n";
    if(best==0){assert(s.check());cout<<"FOUND "<<epoch<<" "<<it<<"\n";s.save(cout);return 0;}
   }
  }
 }
}
