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
constexpr int N=48,K=6,G=8,R=3,P=800;
using Config=array<array<int,N>,R>;
static int edge[N][N];
struct Search{
 array<int,P> n{};Config w{};int cost=0;RNG rng;
 Search(uint64_t seed):rng{seed}{
   for(auto &v:w){iota(v.begin(),v.end(),0);for(int i=N-1;i>0;i--)swap(v[i],v[rng.below(i+1)]);}
   refresh();
 }
 void refresh(){
   n.fill(0);cost=0;
   for(int j=0;j<R;j++)for(int g=0;g<G;g++)
    for(int i=0;i<K;i++)for(int k=i+1;k<K;k++)cost+=n[edge[w[j][g*K+i]][w[j][g*K+k]]]++>0;
 }
 int change(int j,int x,int y){
   int v=w[j][x], u=w[j][y], d=0;
   int a=x/K*K,b=y/K*K;assert(a!=b);
   for(int k=a;k<a+K;k++)if(k!=x)d-=--n[edge[v][w[j][k]]]>0;
   for(int k=b;k<b+K;k++)if(k!=y)d-=--n[edge[u][w[j][k]]]>0;
   for(int k=a;k<a+K;k++)if(k!=x)d+=n[edge[u][w[j][k]]]++>0;
   for(int k=b;k<b+K;k++)if(k!=y)d+=n[edge[v][w[j][k]]]++>0;
   swap(w[j][x],w[j][y]);cost+=d;return d;
 }
 bool check() const {
   bool meet[N][N]={};
   for(int j=0;j<R;j++)for(int sh=0;sh<3;sh++)for(int g=0;g<G;g++)
    for(int i=0;i<K;i++)for(int k=i+1;k<K;k++){
     int a=w[j][g*K+i],b=w[j][g*K+k];a=a/3*3+(a%3+sh)%3;b=b/3*3+(b%3+sh)%3;
     if(meet[a][b])return false;
     meet[a][b]=meet[b][a]=true;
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
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){
  int i=a/3,j=b/3,bm=(b%3+3-a%3)%3;
  edge[a][b]=edge[b][a]=i==j?768+i:3*(16*i+j)+bm;
 }
 Search s(seed);int best=s.cost;Config record=s.w;
 auto start=chrono::steady_clock::now();
 for(int epoch=0;;epoch++){
  if(epoch%4==0) s=Search(s.rng.raw());
  else{
   s.w=record;s.refresh();
   int p=10+int(s.rng.below(30));
   while(p--){int j=s.rng.below(R),x=s.rng.below(N),y=(x/K*K+K+s.rng.below(N-K))%N;s.change(j,x,y);}
  }
  const int length=1000000;
  double T=(epoch%4==0?1.8:1.2);
  double E[12];for(int z=0;z<12;z++)E[z]=exp(-z/T);
  for(int it=0;it<length;it++){
   if((it&255)==0){
      T*=0.9995;
      for(int z=0;z<12;z++)E[z]=exp(-z/T);
   }
   if((it&32767)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec){
      cout<<"stopped "<<best<<" epoch "<<epoch<<" iter "<<it<<"\n";s.w=record;s.save(cout);return 0;
   }
   int j=s.rng.below(R),x=s.rng.below(N),y=(x/K*K+K+s.rng.below(N-K))%N;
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
