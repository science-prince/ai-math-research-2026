/* Exhaustive labeled tournament audit: binary Gaussian elimination against
   root-star component support and literal reconstruction of the blow-up. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using U=uint64_t;
static uint64_t rng=0x874c2b77a4c9192dULL;
static unsigned next32(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return unsigned(rng>>16);}
struct T{
  int n; bool e[32][32]={};
  T(int n):n(n){}
  void put(int a,int b,bool z){assert(a!=b);e[a][b]=z;e[b][a]=!z;}
  bool tt(int a,int b,int c)const{return !(e[a][b]==e[b][c]&&e[b][c]==e[c][a]);}
  bool odd()const{return n&1;}
};
struct Ans {int q;bool odd;bool reg;};
Ans audit(const T& t, int root){
  const int n=t.n;
  bool reg=true;
  for(int i=0;i<n;i++){int d=0;for(int j=0;j<n;j++)d+=t.e[i][j];reg&=2*d==n-1;}
  std::vector<int> O,I;int edge[32][32]={}; int k=0;
  for(int a=0;a<n;a++)if(a!=root){
    (t.e[root][a]?O:I).push_back(a);
    for(int b=a+1;b<n;b++)if(b!=root){edge[a][b]=edge[b][a]=k++;}
  }
  std::vector<int> ca(32,-1);
  std::vector<std::vector<int>> comps;
  std::vector<int> parent(32);std::iota(parent.begin(),parent.end(),0);
  auto find=[&](int a){while(parent[a]!=a)a=parent[a];return a;};
  for(int a:O)for(int b:I)if(t.e[a][b])parent[find(a)]=find(b);
  std::map<int,int> roots;
  for(int a:O)for(int b:I)if(t.e[a][b]){
    auto [it,fresh]=roots.emplace(find(a),roots.size());
    if(fresh)comps.emplace_back();
    ca[a]=ca[b]=it->second;
  }
  std::vector<int> dead(comps.size(),0),support(comps.size(),0);
  auto color=[&](int a,int b){
    if(a==root||b==root||t.e[root][a]==t.e[root][b])return -1;
    if(!t.e[root][a])std::swap(a,b);
    return t.e[a][b]?ca[a]:-1;
  };
  for(int a:O)for(int b:I)if(t.e[a][b])support[ca[a]]++;
  // Binary matrix uses independent per-edge variables (not components).
  // The quadratic bitset row size is safe for n<=24 here.
  constexpr int W=4;assert(k<=64*W);
  using Row=std::array<U,W>;
  std::vector<Row> basis(k);int rank=0;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)if(t.tt(a,b,c)){
    int x=color(a,b),y=color(a,c),z=color(b,c);
    int ct=(x>=0)+(y>=0)+(z>=0);
    assert(ct<=2);
    if(ct==1)dead[std::max({x,y,z})]=1;
    if(ct==2)assert((x>=0?x:y)==(z>=0?z:y));
    Row r{};
    auto set=[&](int x,int y){if(x!=root&&y!=root){int j=edge[x][y];r[j/64]|=(U(1)<<(j%64));}};
    set(a,b);set(a,c);set(b,c);
    for(int w=W-1;w>=0;--w) while(r[w]){
      int j=w*64+63-__builtin_clzll(r[w]);
      if(!basis[j][w]){basis[j]=r;rank++;w=-1;break;}
      for(int h=0;h<=w;h++)r[h]^=basis[j][h];
    }
  }
  int live=-1;
  for(int i=0;i<(int)dead.size();i++)if(!dead[i]){assert(live==-1);live=i;}
  assert(k-rank==(live>=0));
  if(live<0)return{0,false,reg};
  std::vector<std::vector<int>> Q(1);
  for(int a=0;a<n;a++)if(ca[a]!=live)Q[0].push_back(a);
  std::map<int,std::vector<int>> groups;
  for(int a:O)if(ca[a]==live){
    int s=0;for(int b:I)s+=color(a,b)==live;
    assert(s>0);groups[s].push_back(a);
  }
  for(auto& [s,vertices]:groups)Q.push_back(vertices);
  int h=groups.size();Q.resize(2*h+1);
  for(int b:I)if(ca[b]==live){
    int j=1;while(j<=h&&!t.e[Q[j][0]][b])j++;
    assert(j<=h);Q[h+j].push_back(b);
  }
  for(int i=0;i<2*h+1;i++){
    assert(!Q[i].empty());
    for(int d=1;d<=h;d++)for(int a:Q[i])for(int b:Q[(i+d)%(2*h+1)])assert(t.e[a][b]);
  }
  if(reg)for(auto& v:Q)assert(v.size()==Q[0].size()&&(v.size()&1));
  bool parity=support[live]&1;
  if(t.odd()&&reg)assert(parity==bool((h*(h+1)/2)&1));
  return{2*h+1,parity,reg};
}
T fromMask(int n,U mask){
  T t(n);int j=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)t.put(a,b,(mask>>j++)&1);return t;
}
T blowup(const std::vector<int>& sizes){
  int q=sizes.size(),n=std::accumulate(sizes.begin(),sizes.end(),0),h=(q-1)/2;
  T t(n);std::vector<int> g;for(int i=0;i<q;i++)for(int s=0;s<sizes[i];s++)g.push_back(i);
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)t.put(a,b,g[a]==g[b]?(next32()&1):(g[b]-g[a])<=h);
  return t;
}
int main(){
  U total=0;
  for(int n=1;n<=7;n++){
    U count=U(1)<<(n*(n-1)/2),nz=0,odd=0,reg=0;std::map<int,U> dist;
    for(U m=0;m<count;m++){
      T t=fromMask(n,m);auto z=audit(t,0);
      nz+=z.q>0;odd+=n%2&&z.odd;reg+=z.reg;
      if(z.q)dist[z.q]++;
      if(n<=6||m%4093==0)for(int v=1;v<n;v++){
        auto r=audit(t,v);assert(r.q==z.q);if(n&1)assert(r.odd==z.odd);
      }
    }
    std::cout<<"n="<<n<<" labeled="<<count<<" nonzero="<<nz<<" oddtotal="<<odd<<" regular="<<reg;
    for(auto [q,c]:dist)std::cout<<" C"<<q<<"="<<c;
    std::cout<<"\n";total+=count;
  }
  U planted=0,random=0;
  for(int h=1;h<=8;h++)for(int trial=0;trial<128;trial++){
    std::vector<int> sizes(2*h+1,1);int n=2*h+1;
    while(n<24&&next32()%5){++sizes[next32()%sizes.size()];n++;}
    auto t=blowup(sizes);auto z=audit(t,0);assert(z.q==2*h+1);
    for(int v=1;v<n;v++){auto r=audit(t,v);assert(r.q==z.q);if(n&1)assert(r.odd==z.odd);}
    planted++;
  }
  for(int n=8;n<=24;n++)for(int trial=0;trial<48;trial++){
    T t(n);for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)t.put(a,b,next32()&1);
    auto z=audit(t,0); auto r=audit(t,next32()%n);assert(r.q==z.q);if(n&1)assert(r.odd==z.odd);random++;
  }
  std::cout<<"EXIT0 labeled="<<total<<" planted="<<planted<<" random="<<random<<"\n";
}
