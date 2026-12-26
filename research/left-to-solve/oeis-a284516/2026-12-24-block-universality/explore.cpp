#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <ranges>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

using u64 = uint64_t;
u64 scale[10];
struct Graph {
 vector<u64> states;
 vector<array<int,10>> adj;
 unordered_map<u64,int> idx;
};
Graph makegraph() {
 Graph g;
 scale[0]=1;
 for(int d=1; d<10; ++d) scale[d]=scale[d-1]*(2*d+1);
 g.states.push_back(0); g.idx[0]=0;
 for(size_t i=0;i<g.states.size();++i){
  u64 x=g.states[i], incr=0;
  int deadlines=0, f=-1;
  int a[10], z[10];
  for(int d=0;d<10;++d) {
   int h=d+1;
   int v=x%(2*h+1); x/=(2*h+1);
   a[d]=v;
   if(v==h) ++deadlines, f=d;
   z[d]=(v==0||v==h||v==2*h)?0:v+1;
   incr+=z[d]*scale[d];
  }
  assert(x==0);
  array<int,10> ad; ad.fill(-1);
  if(deadlines<2) for(int c=0;c<10;c++) {
   if(deadlines&&f!=c) continue;
   int h=c+1,v=a[c];
   if(v!=0&&v!=h&&v!=2*h) continue;
   auto code=incr+(1+(v!=0? h:0)-z[c])*scale[c];
   int t=g.states.size();
   auto [it,ins]=g.idx.try_emplace(code,t);
   if(ins) g.states.push_back(code);
   ad[c]=it->second;
  }
  g.adj.push_back(ad);
  
 }
 return g;
}

int main(int argc,char** argv) {
 auto g=makegraph();
 size_t n=g.states.size(),e=0,dead=0;
 if(argc==2&&std::string_view(argv[1])=="--binary-graph") {
  for(size_t u=0;u<n;++u){
   uint8_t out[48];
   for(int j=0;j<8;++j)out[j]=(g.states[u]>>(j*8))&255;
   for(int c=0;c<10;++c) {
    uint32_t v=uint32_t(g.adj[u][c]);
    for(int j=0;j<4;++j)out[8+4*c+j]=(v>>(j*8))&255;
   }
   assert(fwrite(out,1,48,stdout)==48);
  }
  return 0;
 }
 printf("vertices %zu\n",n);
 vector<int> deg(n); vector<vector<int>> rev(n);
 for(size_t u=0;u<n;++u) for(int v:g.adj[u]) if(v>=0){++deg[u];rev[v].push_back(u);++e;}
 deque<int> dq;
 for(size_t u=0;u<n;++u) if(!deg[u]) dq.push_back(u);
 while(!dq.empty()){
  int u=dq.front(); dq.pop_front();++dead;
  for(int v:rev[u]) if(!--deg[v])dq.push_back(v);
 }
 printf("edges %zu viable %zu dead %zu\n",e,n-dead,dead);
 // Kosaraju, restricted to infinite-extension states.
 vector<char> visited(n);
 vector<int> order; order.reserve(n-dead);
 vector<pair<int,int>> stack;
 for(size_t u=0;u<n;++u) if(deg[u]&&!visited[u]){
  stack.push_back({u,0});visited[u]=true;
  while(!stack.empty()){
   auto &[x,p]=stack.back();
   if(p>=10){order.push_back(x);stack.pop_back();continue;}
   int y=g.adj[x][p++];
   if(y>=0&&deg[y]&&!visited[y])visited[y]=true,stack.push_back({y,0});
  }
 }
 vector<int> comp(n,-1), sizes, cyclic, subedges, hasnonzero, outgoing;
 deque<int> Q;
 for(int u:views::reverse(order)) if(comp[u]<0){ 
  int k=sizes.size(), cnt=0;
  comp[u]=k;Q.push_back(u);
  while(!Q.empty()){
   int x=Q.front();Q.pop_front();cnt++;
   for(int y:rev[x]) if(deg[y]&&comp[y]<0){comp[y]=k;Q.push_back(y);}
  }
  sizes.push_back(cnt);
 }
 cyclic.assign(sizes.size(),0);subedges.assign(sizes.size(),0);hasnonzero.assign(sizes.size(),0);outgoing.assign(sizes.size(),0);
 for(size_t x=0;x<n;x++) if(comp[x]>=0) for(int c=0;c<10;c++){
  int y=g.adj[x][c];if(y<0||comp[y]<0)continue;
  int a=comp[x],b=comp[y];
  if(a==b){++subedges[a];if(c!=0)++hasnonzero[a];if(x==(size_t)y||sizes[a]>1)cyclic[a]=1;}
  else ++outgoing[a];
 }
 printf("SCCs %zu\n",sizes.size());
 for(int k=0;k<(int)sizes.size();k++) if(cyclic[k]||!outgoing[k])
  printf("scc %d size %d cycle %d subedges %d nonzero %d out %d\n",k,sizes[k],cyclic[k],subedges[k],hasnonzero[k],outgoing[k]);
 printf("start next comp =");
 for(int v:g.adj[0])printf(" %d",v<0?-1:comp[v]);
 puts("");
}
