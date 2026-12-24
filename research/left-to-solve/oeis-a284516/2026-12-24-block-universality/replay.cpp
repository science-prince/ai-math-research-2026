// Independent replay: pack active symbols by age, not per-symbol timers.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <string_view>
#include <vector>
using U=uint64_t;
constexpr U CUT=(1ULL<<40)-1;
constexpr unsigned ALL=(1<<10)-1;
constexpr int MAXLOG=24;
struct Hash {
 std::vector<U> key;
 std::vector<int> value;
 Hash():key(1<<MAXLOG,~0ULL), value(1<<MAXLOG,-1) {}
 static int home(U x) {
  x ^= x>>30; x*=0xbf58476d1ce4e5b9ULL;
  x ^= x>>27; x*=0x94d049bb133111ebULL;
  x ^= x>>31; return x&((1<<MAXLOG)-1);
 }
 int insert(U x,int id) {
  int i=home(x);
  while(key[i]!=~0ULL&&key[i]!=x) i=(i+1)&((1<<MAXLOG)-1);
  if(key[i]==x)return value[i];
  key[i]=x;value[i]=id;return id;
 }
 int get(U x) const {
  int i=home(x);
  while(key[i]!=~0ULL&&key[i]!=x) i=(i+1)&((1<<MAXLOG)-1);
  return value[i];
 }
};
template <class F> void next(U x,F emit) {
 U ages=x&CUT, now=ages, later=0;
 unsigned due=0, seen=0, blocked=0, keep=0, owed=x>>40;
 // Age h equals symbol label h=d+1.  The packed age begins at 1.
 for(int h=1;now;++h,now>>=4){
  int symbol=now&15;
  if(!symbol)continue;
  unsigned bit=1U<<(symbol-1);
  assert(!(seen&bit)&&h<=symbol);seen|=bit;
  if(h==symbol){due|=bit&owed;continue;}
  keep|=bit;blocked|=bit;
  later|=U(symbol)<<(4*h);
 }
 assert((owed&~seen)==0);
 unsigned choices=due ? (std::popcount(due)==1?due:0) : ALL^blocked;
 while(choices){
  int c=std::countr_zero(choices);unsigned b=1U<<c;
  choices^=b;
  unsigned owe=((owed&keep) | (b&~seen));
  emit(c, (U(owe)<<40) | later | U(c+1));
 }
}
// Presentation only, not used by this search: convert a slot state to the
// first program's little-endian mixed-radix integer for a graph digest.
U mixed(U x) {
 U ages=x&CUT, owed=x>>40, weight=1, ans=0;
 std::array<unsigned,10> state{};
 for(unsigned h=1;ages;++h,ages>>=4) if(unsigned c=ages&15) {
  state[c-1]=h+((owed&(1U<<(c-1)))?0:c);
 }
 for(unsigned d=0;d<10;++d) {
  ans+=state[d]*weight;weight*=2*d+3;
 }
 return ans;
}
int main(int argc,char** argv){
 std::vector<U> states; Hash map;
 std::vector<uint32_t> offsets{0}, targets;
 std::vector<uint8_t> labels;
 states.reserve(8000000);targets.reserve(15000000);labels.reserve(15000000);
 states.push_back(0);map.insert(0,0);
 for(size_t i=0;i<states.size();++i){
  auto gen=[&](int c,U y) {
   int n=states.size(),v=map.insert(y,n);
   if(v==n)states.push_back(y);
   targets.push_back(v);labels.push_back(c);
  };
  next(states[i],gen);offsets.push_back(targets.size());
 }
 size_t n=states.size(),m=targets.size();
 if(argc==2&&std::string_view(argv[1])=="--binary-graph") {
   for(size_t u=0;u<n;++u){
    U code=mixed(states[u]);uint8_t out[48]; 
    for(int j=0;j<8;++j)out[j]=(code>>(j*8))&255;
    std::fill(out+8,out+48,255);
    for(uint32_t i=offsets[u];i<offsets[u+1];++i) {
     uint32_t v=targets[i];int c=labels[i];
     for(int j=0;j<4;++j)out[8+4*c+j]=(v>>(j*8))&255;
    }
    assert(fwrite(out,1,48,stdout)==48);
   }
   return 0;
 }
 std::vector<uint32_t> ridx(n+1,0), rr(m);
 for(auto v:targets)++ridx[v+1];
 for(size_t i=1;i<=n;i++)ridx[i]+=ridx[i-1];
 {
  auto cur=ridx;
  for(size_t u=0;u<n;u++)for(uint32_t i=offsets[u];i<offsets[u+1];i++)
   rr[cur[targets[i]]++]=u;
 }
 int reset=map.get(1), initial0=map.get(1|(1ULL<<40));
 assert(reset>=0&&initial0>=0&&reset!=initial0);
 assert(offsets[reset+1]-offsets[reset]==10&&targets[offsets[reset]]==(uint32_t)reset&&labels[offsets[reset]]==0);
 assert(offsets[initial0+1]-offsets[initial0]==1&&targets[offsets[initial0]]==(uint32_t)reset);
 auto bfs=[&](bool reverse){
  std::vector<int16_t> dist(n,-1);std::vector<uint32_t> q{uint32_t(reset)};
  dist[reset]=0;
  auto &off=reverse?ridx:offsets,&to=reverse?rr:targets;
  for(size_t i=0;i<q.size();++i){auto u=q[i];for(auto j=off[u];j<off[u+1];j++){
   auto v=to[j];if(dist[v]>=0)continue;
   assert(dist[u]<30000);dist[v]=dist[u]+1;q.push_back(v);
  }}
  return dist;
 };
 auto fo=bfs(false),ba=bfs(true);
 // All vertices outside the reset basin must be acyclic (independent topological test).
 std::vector<uint8_t> indeg(n,0);
 uint64_t scc=0, basin=0, other=0, internal=0, nonzero=0;
 std::array<uint64_t,128> histTo{},histFrom{};
 uint32_t mdto=0,mdfrom=0,exTo=0,exFrom=0;
 for(size_t u=0;u<n;u++){
  if(ba[u]>=0){++basin;}
  else {++other;}
  if(fo[u]>=0&&ba[u]>=0) {
   assert(ba[u]>=0);++scc;
   assert((unsigned)fo[u]<128&&(unsigned)ba[u]<128);
   ++histFrom[fo[u]];++histTo[ba[u]];
   if((unsigned)fo[u]>mdfrom){mdfrom=fo[u];exFrom=u;}
   if((unsigned)ba[u]>mdto){mdto=ba[u];exTo=u;}
  } else if(ba[u]>=0) assert(u==0||u==(unsigned)initial0);
  for(uint32_t i=offsets[u];i<offsets[u+1];i++){
   uint32_t v=targets[i];
   if(fo[u]>=0&&ba[u]>=0&&fo[v]>=0&&ba[v]>=0){++internal;if(labels[i])++nonzero;}
   if(ba[u]<0&&ba[v]<0){assert(indeg[v]<255);++indeg[v];}
  }
 }
 std::vector<uint32_t> dead;dead.reserve(other);
 for(size_t u=0;u<n;++u)if(ba[u]<0&&indeg[u]==0)dead.push_back(u);
 for(size_t i=0;i<dead.size();i++){
  uint32_t u=dead[i];
  for(uint32_t j=offsets[u];j<offsets[u+1];j++){
   uint32_t v=targets[j];if(ba[v]<0&&--indeg[v]==0)dead.push_back(v);
  }
 }
 assert(dead.size()==other);
 printf("vertices %zu edges %zu reset_scc %llu basin %llu outside %llu\n",n,m,
    (unsigned long long)scc,(unsigned long long)basin,(unsigned long long)other);
 printf("scc edges %llu nonzero %llu\n",(unsigned long long)internal,(unsigned long long)nonzero);
 printf("distance from reset max %u witness %013llx to reset max %u witness %013llx\n",mdfrom,
    (unsigned long long)states[exFrom],mdto,(unsigned long long)states[exTo]);
 printf("from histogram");for(unsigned i=0;i<=mdfrom;i++)printf(" %llu",(unsigned long long)histFrom[i]);puts("");
 printf("to histogram");for(unsigned i=0;i<=mdto;i++)printf(" %llu",(unsigned long long)histTo[i]);puts("");
 assert(ba[0]==2&&ba[initial0]==1);
 auto run=[&](int u,const char* word){
  for(;*word;word++){
   int v=-1;
   for(uint32_t i=offsets[u];i<offsets[u+1];i++)
    if(labels[i]==*word-'0')v=targets[i];
   assert(v>=0);u=v;
  } return u;
 };
 assert(run(reset,"0000000")==reset);
 assert(run(reset,"2002000")==reset);
 assert(run(0,"00")==reset);
 for(int d=1;d<10;d++){
  char arg[2]={char('0'+d),0};
  assert(run(0,arg)==run(reset,arg));
 }
 unsigned pmax=0,pmin=999; uint64_t ready=0;
 for(size_t u=0;u<n;u++)if(fo[u]>=0&&ba[u]>=0){
  unsigned p=999;
  for(uint32_t i=offsets[u];i<offsets[u+1];i++) if(labels[i]>0&&ba[targets[i]]>=0)
   p=std::min(p,(unsigned)(1+ba[targets[i]]));
  if(p<999) {++ready;pmax=std::max(pmax,p);pmin=std::min(pmin,p);}
 }
 printf("positive boundary states %llu positive-first reset path min %u max %u\n",(unsigned long long)ready,pmin,pmax);
 printf("padding loops 0000000 and 2002000 verified; initial-state prefix simulation verified\n");
}
