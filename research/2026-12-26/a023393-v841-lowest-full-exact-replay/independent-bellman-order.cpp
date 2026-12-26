#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <algorithm>
#include <cstdint>
using namespace std;
constexpr int T=1000000;
using M=array<array<int,8>,8>;
using O=array<int,14>;
struct Counts{uint64_t tested=0, denied=0, leaves=0;int maximum=0;};
int tag(int v){return v<7?v:7;}
int e(const M &G,const O &x,int a,int b){
  return a==b?0:G[tag(x[a])][tag(x[b])]-(a>b?T:0);
}
bool permits(const M &G,const O &x,int n){
  array<int,14>d{},next{};
  for(int step=0;step<n;++step){
    copy_n(d.data(),n,next.data());
    bool any=false;
    for(int i=0;i<n;++i)for(int j=0;j<n;++j){
      int v=d[i]+e(G,x,i,j);
      if(v>next[j]){next[j]=v;any=true;}
    }
    if(!any)return true;
    swap(d,next);
  }
  return false;
}
bool closed(const M &G,O x,int n,Counts &s){
  ++s.tested;s.maximum=max(s.maximum,n);
  if(!permits(G,x,n)){++s.denied;return true;}
  if(n==14)return false;
  const int axial=13-n; // n = 8,9,10,11,12,13 inserts 5,4,3,2,1,0.
  for(int p=1;p<=n;++p){
    O X{};for(int j=0;j<n;++j)X[j+(j>=p)]=x[j];X[p]=axial;
    if(!closed(G,X,n+1,s))return false;
  }
  return true;
}
int main(int argc,char**argv){
  if(argc!=2)throw runtime_error("expected gate matrix text");
  ifstream f(argv[1]);if(!f)throw runtime_error("missing exact gate matrix text");
  map<int,Counts> count;int band;uint64_t path;
  unsigned total=0;uint64_t probes=0,denied=0;
  while(f>>band>>path){
    M g;for(auto &r:g)for(int &v:r){f>>v;if(!f || v<0 || v>500000)throw runtime_error("malformed exact ticks");}
    for(int i=0;i<8;++i)for(int j=0;j<8;++j)assert(g[i][j]==g[j][i]);
    Counts s;
    if(!closed(g,O{7,6,8,9,10,11,12,13},8,s)) {
      cerr<<"unfinished witness order at "<<band<<' '<<path<<'\n';return 2;
    }
    auto &b=count[band];++total;++b.leaves;probes+=s.tested;denied+=s.denied;
    b.tested+=s.tested;b.denied+=s.denied;b.maximum=max(b.maximum,s.maximum);
  }
  assert(total==647);
  for(auto [k,v]:count)cout<<"band "<<k<<" leaves "<<v.leaves<<" tested "<<v.tested<<" denied "<<v.denied<<" deepest "<<v.maximum<<'\n';
  cout<<"ALL_CLOSED "<<total<<" partialOrders "<<probes<<" rejectedSubtrees "<<denied<<'\n';
}

