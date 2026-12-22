#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using std::uint8_t;
using std::uint32_t;
using std::uint64_t;
constexpr uint32_t bad=UINT32_MAX;
constexpr uint64_t no_state=UINT64_MAX;
constexpr uint64_t owed(uint32_t d){return uint64_t(1)<<(40+d);}
constexpr uint32_t age(uint64_t s,uint32_t d){return (s>>(4*d))&15;}
constexpr uint64_t field(uint32_t d,uint32_t x){return uint64_t(x)<<(4*d);}
constexpr uint64_t start=field(1,1)|owed(1);
constexpr uint64_t zero=field(0,1);

// Bulk transition. Expire satisfied old entries and suppress any branch
// that doesn't meet the pending obligations at this position.
static std::array<uint64_t,10> transitions(uint64_t s){
  std::array<uint64_t,10> out;
  out.fill(no_state);
  uint64_t next=0;
  int must=-1;
  for(uint32_t d=0;d<10;++d){
    auto a=age(s,d);
    if(a>=1 && a<=d) next|=field(d,a+1)|(s&owed(d));
    if(a==d+1 && (s&owed(d))){
      if(must>=0) return out;
      must=int(d);
    }
  }
  for(uint32_t d=0;d<10;++d) if(must<0 || int(d)==must){
    auto a=age(s,d);
    if(a!=0 && a<d+1) continue;
    out[d]=next|field(d,1)|(a==0?owed(d):0);
  }
  return out;
}

// Separately derives an edge by first checking minimum separation and
// deadlines, then re-encoding the surviving latest occurrences.
static uint64_t validate_edge(uint64_t s,uint32_t symbol){
  uint32_t a0=age(s,symbol);
  if(a0!=0 && a0!=symbol+1) return no_state;
  uint64_t result=field(symbol,1)+(a0==0?owed(symbol):0);
  for(uint32_t d=0;d<10;++d){
    if(d==symbol) continue;
    const uint32_t gap=age(s,d);
    if(gap==0) continue;
    if(gap==d+1){
      if(s&owed(d)) return no_state;
      continue;
    }
    result+=field(d,gap+1)+(s&owed(d));
  }
  return result;
}

struct Match{
  static constexpr uint32_t CAP=1u<<24;
  std::vector<uint64_t> keys;
  std::vector<uint32_t> ids;
  Match():keys(CAP,no_state),ids(CAP,bad){}
  static uint32_t hash(uint64_t x){
    x^=x>>30; x*=UINT64_C(0xbf58476d1ce4e5b9);
    x^=x>>27; x*=UINT64_C(0x94d049bb133111eb);
    x^=x>>31; return uint32_t(x)&(CAP-1);
  }
  std::pair<uint32_t,bool> insert(uint64_t key,uint32_t id){
    uint32_t at=hash(key);
    while(keys[at]!=no_state && keys[at]!=key) at=(at+1)&(CAP-1);
    if(keys[at]!=no_state) return {ids[at],false};
    if(id>=CAP*3/4) throw std::runtime_error("table capacity too small");
    keys[at]=key; ids[at]=id; return {id,true};
  }
  uint32_t lookup(uint64_t key) const{
    uint32_t at=hash(key);
    while(keys[at]!=no_state && keys[at]!=key) at=(at+1)&(CAP-1);
    return ids[at];
  }
};

static void ok(bool b){if(!b) throw std::runtime_error("verification failed");}

int main(){
  Match map;
  std::vector<uint64_t> states(1,start);
  std::vector<uint32_t> idx,edge;
  states.reserve(8100000); idx.reserve(8100001); edge.reserve(15100000);
  ok(map.insert(start,0).second);
  for(uint32_t i=0;i<states.size();++i){
    idx.push_back(uint32_t(edge.size()));
    auto tr=transitions(states[i]);
    for(uint32_t d=0;d<10;++d) if(tr[d]!=no_state){
      auto [j,fresh]=map.insert(tr[d],uint32_t(states.size()));
      if(fresh) states.push_back(tr[d]);
      edge.push_back(j+(d<<28));
    }
  }
  idx.push_back(uint32_t(edge.size()));
  constexpr uint32_t MASK=(1u<<28)-1;
  uint32_t N=uint32_t(states.size());
  uint32_t Z=map.lookup(zero);
  ok(Z<N && validate_edge(zero,0)==zero && validate_edge(zero,1)==start);

  // Independently verify the entire closed graph and reachability using
  // every recorded row and a predecessor with strictly earlier discovery.
  std::vector<uint8_t> earlier(N);
  for(uint32_t i=0;i<N;++i){
    uint32_t h=idx[i];
    for(uint32_t d=0;d<10;++d){
      uint64_t t=validate_edge(states[i],d);
      if(t==no_state) continue;
      ok(h<idx[i+1] && (edge[h]>>28)==d);
      uint32_t j=edge[h++]&MASK;
      ok(j<N && states[j]==t);
      if(i<j) earlier[j]=1;
    }
    ok(h==idx[i+1] && map.lookup(states[i])==i);
  }
  for(uint32_t i=1;i<N;++i) ok(earlier[i]);
  std::cout<<"closed reachable states="<<N<<" edges="<<edge.size()<<std::endl;

  // Reverse BFS certificates for paths into Z.
  std::vector<uint32_t> ridx(N+1);
  for(auto e:edge) ++ridx[(e&MASK)+1];
  for(uint32_t j=1;j<=N;++j) ridx[j]+=ridx[j-1];
  auto wr=ridx;
  std::vector<uint32_t> redge(edge.size());
  for(uint32_t i=0;i<N;++i)
    for(uint32_t h=idx[i];h<idx[i+1];++h) redge[wr[edge[h]&MASK]++]=i;
  wr.clear(); wr.shrink_to_fit();
  std::vector<uint8_t> toz(N,255);
  std::vector<uint32_t> queue(1,Z);
  toz[Z]=0;
  for(size_t h=0;h<queue.size();++h){
    uint32_t j=queue[h];
    for(uint32_t k=ridx[j];k<ridx[j+1];++k){
      auto i=redge[k];
      if(toz[i]!=255) continue;
      ok(toz[j]<254);
      toz[i]=toz[j]+1; queue.push_back(i);
    }
  }
  uint32_t countlive=uint32_t(queue.size());
  uint32_t Dback=toz[queue.back()];
  // Reverse chronological sink pruning on the complement of the Z basin.
  std::vector<uint8_t> degree(N), dead(N);
  queue.clear();
  for(uint32_t i=0;i<N;++i) if(toz[i]==255){
    degree[i]=uint8_t(idx[i+1]-idx[i]);
    if(!degree[i]) queue.push_back(i);
  }
  uint32_t sinks=uint32_t(queue.size());
  for(size_t h=0;h<queue.size();++h){
    uint32_t j=queue[h];
    for(uint32_t k=ridx[j];k<ridx[j+1];++k){
      auto i=redge[k];
      if(toz[i]!=255) continue;
      ok(degree[i]>0);
      dead[i]=std::max(dead[i],uint8_t(dead[j]+1));
      if(--degree[i]==0) queue.push_back(i);
    }
  }
  ok(queue.size()==N-countlive);
  uint32_t Ddead=0, Dnzon=0, boundaries=0;
  uint64_t liveedges=0;

  // Direct verification of both ranking functions, including all edges.
  for(uint32_t i=0;i<N;++i){
    bool one= i==Z || (toz[i]==255 && idx[i]==idx[i+1]);
    uint32_t bd=UINT32_MAX;
    for(uint32_t h=idx[i];h<idx[i+1];++h){
      uint32_t j=edge[h]&MASK;
      if(toz[i]==255){
        ok(toz[j]==255 && dead[j]<dead[i]);
        if(dead[i]==dead[j]+1) one=true;
      }else if(toz[j]!=255){
        ++liveedges;
        ok(toz[i]<=toz[j]+1);
        if(toz[i]==toz[j]+1) one=true;
      }
      if((edge[h]>>28)!=0 && toz[j]!=255) bd=std::min(bd,uint32_t(toz[j])+1);
    }
    ok(one);
    if(toz[i]==255) Ddead=std::max(Ddead,uint32_t(dead[i]));
    if(bd!=UINT32_MAX){++boundaries; Dnzon=std::max(Dnzon,bd);}
  }
  // Every live state is reached from Z inside the basin, since Z emits
  // 1 to the start and no path to a live state can pass through a dead state.
  // Compute exact forward radius and check reaching every one.
  std::vector<uint8_t> fromz(N,255);
  queue.assign(1,Z); fromz[Z]=0;
  for(size_t h=0;h<queue.size();++h){
    uint32_t i=queue[h];
    for(uint32_t k=idx[i];k<idx[i+1];++k){
      auto j=edge[k]&MASK;
      if(toz[j]==255 || fromz[j]!=255) continue;
      ok(fromz[i]<254);
      fromz[j]=fromz[i]+1; queue.push_back(j);
    }
  }
  ok(queue.size()==countlive);
  uint32_t Dfor=fromz[queue.back()];
  std::cout<<"live="<<countlive<<" liveedges="<<liveedges<<" finite_dead="<<N-countlive<<" sinks="<<sinks
           <<" max_dead_path="<<Ddead<<" max_to_zero="<<Dback<<" max_from_zero="<<Dfor<<'\n';
  std::cout<<"viable_boundary="<<boundaries<<" max_nonzero_to_zero="<<Dnzon<<'\n';

  // Exact counts of return words to Z. Determinism makes the number of
  // such paths exactly the number of such words. Saturate at goal to
  // keep arithmetic bounded without losing the desired lower bound.
  uint64_t goal=uint64_t(Dfor+1)*(Dback+1);
  std::vector<uint64_t> a(N),b(N);
  a[Z]=1;
  uint64_t prior=0;
  uint32_t R=0;
  while(a[Z]<goal){
    ++R; prior=a[Z];
    for(auto i:queue){
      uint64_t n=0;
      for(uint32_t h=idx[i];h<idx[i+1];++h) n+=a[edge[h]&MASK];
      b[i]=std::min(n,goal);
    }
    a.swap(b);
    if(R>120) throw std::runtime_error("return-word search unexpectedly slow");
  }
  std::cout<<"tag_length="<<R<<" prior_return_words="<<prior<<" certified_return_words_at_least="<<a[Z]
           <<" required="<<goal<<'\n';
  uint32_t C=Dnzon+R+Dfor+Dback+std::max(Dfor,20u);
  auto initial=map.lookup(start);
  bool initial_viable=false;
  for(uint32_t h=idx[initial];h<idx[initial+1];++h)
    if((edge[h]>>28)!=0 && toz[edge[h]&MASK]!=255) initial_viable=true;
  ok(initial_viable);
  std::cout<<"C_sync="<<C<<" completion_bound="<<Dback<<" initial_boundary_viable=1"<<'\n';

  // Optional exact PF enclosure. Every live vertex has a live successor,
  // so all iterates are positive. Scaling and rounding do not alter the
  // validity of Collatz-Wielandt ratios for the resulting integer vector.
  const uint64_t top=UINT64_C(1)<<52;
  for(auto i:queue) a[i]=top;
  for(auto i:queue) b[i]=0;
  for(uint32_t t=0;t<180;++t){
    uint64_t peak=0;
    for(auto i:queue){
      uint64_t z=0;
      for(uint32_t h=idx[i];h<idx[i+1];++h) z+=a[edge[h]&MASK];
      b[i]=z;
      peak=std::max(peak,z);
    }
    ok(peak>0);
    for(auto i:queue) a[i]=std::max(UINT64_C(1),uint64_t((__uint128_t(b[i])*top)/peak));
  }
  uint64_t ln=10,ld=1,un=0,ud=1;
  for(auto i:queue){
    uint64_t z=0;
    for(uint32_t h=idx[i];h<idx[i+1];++h) z+=a[edge[h]&MASK];
    ok(z>0 && a[i]>0);
    if(__uint128_t(z)*ld<__uint128_t(ln)*a[i]) {ln=z;ld=a[i];}
    if(__uint128_t(z)*ud>__uint128_t(un)*a[i]) {un=z;ud=a[i];}
  }
  ok(__uint128_t(ln)*UINT64_C(10000000) > __uint128_t(ld)*UINT64_C(24021352));
  ok(__uint128_t(un)*UINT64_C(10000000) < __uint128_t(ud)*UINT64_C(24021355));
  std::cout<<"exact_spectral_ratios="<<ln<<'/'<<ld<<".."<<un<<'/'<<ud<<'\n';
  std::cout<<"2.4021352 < lambda < 2.4021355"<<'\n';
}
