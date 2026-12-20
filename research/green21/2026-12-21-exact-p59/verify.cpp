// Independent exact anchored census using a pair-to-conflict bit table.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr unsigned p=59;
using U=std::uint64_t;
using Layers=std::array<unsigned,13>;
U pairBan[p], tripleBan[p][p];
unsigned anchors[13];
Layers layers;

void dfs(U avail,unsigned depth) {
  ++layers[depth];
  while(avail) {
    const unsigned v=__builtin_ctzll(avail);
    avail &= avail-1;
    U next=avail & ~pairBan[v];
    for(unsigned i=0;i<depth;++i) next &= ~tripleBan[v][anchors[i]];
    anchors[depth]=v;
    if(depth==12) std::abort();
    dfs(next,depth+1);
  }
}
int main() {
  for(bool distinct:{false,true}) {
    for(unsigned i=0;i<p;++i) {
      pairBan[i]=0;
      std::fill_n(tripleBan[i],p,0);
    }
    layers.fill(0);
    for(unsigned x=1;x<p;++x) for(unsigned y=1;y<p;++y) {
      const unsigned z=(15*x+4*y)%p;
      if(z==0) continue;
      std::vector<unsigned> v{x,y,z};
      std::sort(v.begin(),v.end());
      v.erase(std::unique(v.begin(),v.end()),v.end());
      assert(v.size()>=2);
      if(v.size()==2 && !distinct) {
        pairBan[v[0]] |= U(1)<<v[1];
        pairBan[v[1]] |= U(1)<<v[0];
      }
      if(v.size()==3) for(unsigned a=0;a<3;++a) for(unsigned b=0;b<3;++b) if(a!=b)
        tripleBan[v[a]][v[b]] |= U(1)<<v[3-a-b];
    }
    anchors[0]=1;
    dfs(((U(1)<<p)-4) & ~pairBan[1],1);
    auto exact = distinct ? Layers{0,1,57,1434,18878,129130,430407,640857,386200,82656,4955,55}
      : Layers{0,1,51,996,8416,28205,30912,8421,436};
    if(layers!=exact)return 1;
    std::cout << (distinct ? "distinct only:" : "including repeats:");
    for(unsigned n:layers)std::cout<<" "<<n;
    std::cout<<"\n";
  }
}
