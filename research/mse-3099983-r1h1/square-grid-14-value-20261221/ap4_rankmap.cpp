// Independent row-major rank-map verifier for the 13-level obstruction.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>

using I=long long;
using V=std::array<I,8>;
using Basis=std::array<V,8>;
int K=13;
std::array<V,25> u;
std::array<int,25> label;
std::array<int,20> rep;
std::array<long long,26> visits{};
std::array<long long,4> reject{};
long long survivor=0;
bool emit=false;

static I narrow(__int128 x) {
  if(x>std::numeric_limits<I>::max() || x<-std::numeric_limits<I>::max())
    std::abort();
  return (I)x;
}
V diff(int j,int k) {V r{};for(int i=0;i<8;i++)r[i]=u[j][i]-u[k][i];return r;}
V second(int a,int b,int c){
  auto r=diff(a,b),t=diff(c,b);for(int i=0;i<8;i++)r[i]+=t[i];return r;
}
int eliminate(const Basis& U,V& x){
  for(int j=0;j<8;j++) if(x[j]!=0) {
    if(!U[j][j]) return j;
    I a=U[j][j],b=x[j],g=std::gcd(a,b);
    x[j]=0;
    for(int i=j+1;i<8;i++)x[i]=narrow((__int128)x[i]*(a/g)-(__int128)U[j][i]*(b/g));
    I d=0;for(auto z:x)d=std::gcd(d,z);
    if(d>1)for(auto&z:x)z/=d;
  }
  return 8;
}
bool vanishes(Basis const& U,V x){return eliminate(U,x)==8;}

bool checks(Basis const& U) {
  for(int j=0;j<8;j++) if(U[j][j]>0) {
    bool positive=true;
    for(int k=j+1;k<8;k++) if(U[j][k]<0) {positive=false;break;}
    if(positive) {++reject[0];return false;}
  }
  for(int i=0;i<K;i++) if(rep[i]>=0) for(int j=i+1;j<K;j++) if(rep[j]>=0)
    if(vanishes(U,diff(rep[i],rep[j]))) {++reject[1];return false;}
  for(int i=0;i<K;i++) if(rep[i]>=0) for(int j=i+1;j<K;j++) if(rep[j]>=0)
    for(int k=j+1;k<K;k++) if(rep[k]>=0 && vanishes(U,second(rep[i],rep[j],rep[k])))
      for(int l=k+1;l<K;l++) if(rep[l]>=0 && vanishes(U,second(rep[j],rep[k],rep[l]))) {
        ++reject[2];return false;
      }
  return true;
}
void step(int j,const Basis& B) {
  ++visits[j];
  if(j==25) {
    ++survivor;
    if(emit) {
      std::cout<<"surviving rank assignment:";
      for(int v : label)std::cout<<' '<<v;
      std::cout<<"\n";
    }
    return;
  }
  int a=j/5,b=j%5;
  int low=a+b,high=K-9+a+b;
  if(a) low=std::max(low,1+label[j-5]);
  if(b) low=std::max(low,1+label[j-1]);
  if(j==0) high=0;
  if(j==24) low=K-1;
  for(int r=low;r<=high;r++){
    label[j]=r;
    if(rep[r]<0){
      rep[r]=j;
      if(checks(B))step(j+1,B);
      rep[r]=-1;
    } else {
      Basis C=B;
      V z=diff(j,rep[r]);
      int pivot=eliminate(C,z);
      if(pivot<8){
        if(z[pivot]<0)for(auto&w:z)w=-w;
        C[pivot]=z;
      }
      if(pivot==8 || checks(C))step(j+1,C);
    }
  }
}
int main(int argc,char**argv){
  emit=argc>2;
  if(argc>1)K=atoi(argv[1]);
  if(K<9||K>16)return 1;
  rep.fill(-1);
  for(int i=0;i<25;i++){
    for(int k=0;k<i/5;k++)u[i][k]=1;
    for(int k=0;k<i%5;k++)u[i][k+4]=1;
  }
  step(0,Basis{});
  std::cout<<"survivors: "<<survivor<<"\n";
  std::cout<<"visits:";for(auto n:visits)std::cout<<' '<<n;std::cout<<"\n";
  std::cout<<"prunes:";for(auto n:reject)std::cout<<' '<<n;std::cout<<"\n";
}
