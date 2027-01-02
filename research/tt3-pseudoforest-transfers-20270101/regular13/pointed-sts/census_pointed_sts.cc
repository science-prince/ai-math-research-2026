/* Complete enumeration of pointed STS(13), fixing rooted mate pairs.
   No directed-tournament data is used by this census. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using Mask = std::uint64_t;
using Triple = std::array<int,3>;
using Key = std::array<unsigned char,20>;
constexpr int N=12, E=60;
constexpr Mask FULL=(Mask(1)<<E)-1;
std::vector<Triple> triples;
std::vector<Mask> rm;
std::array<std::vector<int>,E> rows;
int edge[N][N], id[N][N][N], stack[20];
struct Hash {
 std::size_t operator()(const Key& k) const {
  std::size_t h=0x243f6a8885a308d3ULL;
  for(unsigned v:k) h=(h^v)*0x100000001b3ULL;
  return h;
 }
};
std::unordered_map<Key,unsigned,Hash> found;
std::vector<Key> bases;
std::vector<std::uint64_t> orbit,visited;
std::vector<std::vector<std::array<int,N>>> stabilizer;
std::uint64_t nodes=0,ncover=0;
void register_base(Key k){
 unsigned b=bases.size();bases.push_back(k);orbit.push_back(0);visited.push_back(0);stabilizer.emplace_back();
 std::array<int,6> ord{};std::iota(ord.begin(),ord.end(),0);
 do {
  for(unsigned mask=0;mask<64;mask++){
   std::array<int,N> p{};
   for(int i=0;i<6;i++){
     p[2*i]=2*ord[i]+(mask>>i&1);p[2*i+1]=p[2*i]^1;
   }
   Key q{};
   for(unsigned j=0;j<k.size();j++){
     auto [x,y,z]=triples[k[j]];
     Triple a{p[x],p[y],p[z]};std::sort(a.begin(),a.end());
     q[j]=id[a[0]][a[1]][a[2]];
   }
   std::sort(q.begin(),q.end());
   if(q==k)stabilizer[b].push_back(p);
   auto [t,newkey]=found.emplace(q,b);
   assert(newkey||t->second==b);
   orbit[b]+=newkey;
  }
 } while(std::next_permutation(ord.begin(),ord.end()));
 assert(orbit[b]*stabilizer[b].size()==46080);
}
void visit(Mask used,int depth){
 ++nodes;
 if(used==FULL){
  assert(depth==20);Key k{};
  for(unsigned j=0;j<k.size();j++)k[j]=stack[j];
  std::sort(k.begin(),k.end());
  if(!found.contains(k))register_base(k);
  ++visited[found.at(k)];++ncover;return;
 }
 int best=-1, score=10;
 for(int e=0;e<E;e++)if(!(used>>e&1)){
  int cnt=0;for(int j:rows[e])cnt+=!(rm[j]&used);
  if(!cnt)return;
  if(cnt<score){best=e;score=cnt;if(cnt==1)break;}
 }
 assert(best>=0&&depth<20);
 for(int j:rows[best])if(!(rm[j]&used)){
  stack[depth]=j;visit(used|rm[j],depth+1);
 }
}
int main(){
 std::fill(&edge[0][0],&edge[0][0]+N*N,-1);
 std::fill(&id[0][0][0],&id[0][0][0]+N*N*N,-1);
 for(int a=0,k=0;a<N;a++)for(int b=a+1;b<N;b++)if((a^1)!=b)edge[a][b]=edge[b][a]=k++;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
  auto x=edge[a][b],y=edge[a][c],z=edge[b][c];
  if(x<0||y<0||z<0)continue;
  const int k=triples.size();id[a][b][c]=k;triples.push_back({a,b,c});
  rm.push_back((Mask(1)<<x)|(Mask(1)<<y)|(Mask(1)<<z));
  rows[x].push_back(k);rows[y].push_back(k);rows[z].push_back(k);
 }
 visit(0,0);
 assert(ncover==found.size()&&ncover==115200&&bases.size()>1);
 for(unsigned i=0;i<bases.size();i++){
  assert(orbit[i]==visited[i]);
  std::cout<<"BASE "<<i<<" orbit "<<orbit[i]<<" stab "<<stabilizer[i].size()<<" triples";
  for(unsigned j:bases[i]){
    auto t=triples[j];std::cout<<" "<<t[0]<<","<<t[1]<<","<<t[2];
  }
  std::cout<<"\n";
  for(const auto& p:stabilizer[i]){
    std::cout<<"AUTOM "<<i;
    for(int a:p)std::cout<<" "<<a;
    std::cout<<"\n";
  }
 }
 std::cout<<"EXIT0 pointed-classes "<<bases.size()<<" exact-covers "<<ncover<<" search-nodes "<<nodes<<" rows "<<triples.size()<<"\n";
}
