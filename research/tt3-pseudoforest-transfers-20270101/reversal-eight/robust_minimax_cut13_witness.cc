/* Complete high-expectation orientation test on the exact row cases. */
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include "cut13-flip-fixtures.inc"

using Row=std::array<int,6>;
struct Rule {uint32_t active=0, poor=0;unsigned perm_id=0;};
struct Pen {int bit,w0,w1;};
static int PA[6][6]{}, PB[7][7]{};
static std::vector<std::array<int,6>> perm;
static uint64_t specialRow=0,specialColumn=0,covered=0,bad=0,tested=0,totalCases=0,totalRules=0,maximum=0;
int pc(unsigned x){return __builtin_popcount(x);}
template<typename F>void orientations(const std::vector<Pen>& p,int i,int remaining,uint32_t a,F& f){
  if(i==(int)p.size()){f(a);return;}
  auto v=p[i];int z=std::max(v.w0,v.w1);
  if(z-v.w0<=remaining)orientations(p,i+1,remaining-(z-v.w0),a,f);
  if(z-v.w1<=remaining)orientations(p,i+1,remaining-(z-v.w1),a|(1u<<v.bit),f);
}
static void orientBad(Rule& out,int bit,bool actual){
  if(out.active>>bit&1)throw std::runtime_error("reused internal edge in fixture");
  out.active|=1u<<bit;
  if(!actual)out.poor|=1u<<bit;
}
static auto rules(int type,const Row&r){
  std::vector<Rule> out;
  std::set<std::pair<uint32_t,uint32_t>> seen;
  for(unsigned ip=0;ip<perm.size();ip++){
    const auto& p=perm[ip];
    Rule y{}; y.perm_id=ip;
    for(const auto&t:AX[type]){
      const int a=p[t[0]], b=p[t[1]], c=t[2];
      const bool ra=r[a]>>c&1,rb=r[b]>>c&1;
      if(ra==rb)continue;
      orientBad(y,PA[a][b],ra?(a<b):(b<a));
    }
    for(const auto&t:BY[type]){
      const int u=t[0],v=t[1],a=p[t[2]];
      const bool ru=r[a]>>u&1,rv=r[a]>>v&1;
      if(ru==rv)continue;
      orientBad(y,PB[u][v],ru?(v<u):(u<v));
    }
    if(seen.insert({y.active,y.poor}).second)out.push_back(y);
  }
  std::stable_sort(out.begin(),out.end(),[](auto a,auto b){return pc(a.active)<pc(b.active);});
  return out;
}
#include "cut13-flip-repair-witness.inc"
void check(int typ,int bound,const Row&r){
  std::memset(PB,0,sizeof PB);
  int deg[7]{},cols[7]{};
  for(int i=0;i<6;i++)for(int b=0;b<7;b++)if(r[i]>>b&1)cols[b]|=1<<i;

  int nr=0,dm=0,cm=0;
  for(int row:r){nr+=pc(row);dm=std::max(dm,pc(row));}
  for(int col:cols)cm=std::max(cm,pc(col));
  if(nr<=8&&cm>=4){specialColumn++;return;}
  if(nr==7&&dm==7){specialRow++;return;}
  for(int j=0;j<6;j++){
    auto e=BY[typ][j];int u=e[0],v=e[1];
    deg[u]++;deg[v]++;
    PB[u][v]=PB[v][u]=j+15;
  }
  auto bitWeight=[&](int k){int n=0;for(int b=0;b<7;b++)if(k>>b&1)n+=6-deg[b];return n;};
  std::vector<Pen> pen;
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)
    pen.push_back({PA[i][j],bitWeight(r[j]&~r[i]),bitWeight(r[i]&~r[j])});
  for(int j=0;j<6;j++){
    auto e=BY[typ][j];int u=std::min(e[0],e[1]),v=std::max(e[0],e[1]);
    pen.push_back({PB[u][v],5*pc(cols[u]&~cols[v]),5*pc(cols[v]&~cols[u])});
  }
  int total=0;for(auto k:pen)total+=std::max(k.w0,k.w1);
  if(total!=bound||total<150)throw std::runtime_error("expectation audit mismatch");
  std::sort(pen.begin(),pen.end(),[](auto a,auto b){return std::abs(a.w0-a.w1)>std::abs(b.w0-b.w1);});
  const auto rs=rules(typ,r);
  totalRules+=rs.size();totalCases++;
  auto callback=[&](uint32_t a){
    tested++;
    unsigned best=26;
    unsigned bestID=0;
    for(auto d:rs){
      unsigned loss=unsigned(pc((a^d.poor)&d.active));
      if(loss<best){best=loss;bestID=d.perm_id;}
      if(best<=4)break;
    }
    if(best>4 && repair(typ,r,a,bestID,21-best)){best=4;}
    if(best>4){
      bad++;
      if(bad<=15){
        std::cout<<"uncovered "<<typ<<" "<<bound<<" orientation "<<a<<" min "<<best;
        for(int x:r)std::cout<<" "<<x;
        std::cout<<"\n";
      }
    }else covered++;
    maximum=std::max(maximum,uint64_t(best));
  };
  orientations(pen,0,total-150,0,callback);
}
int main(int argc,char **argv) try {
  if(argc!=2)throw std::runtime_error("usage: minimax_cut13_flips file");
  int b=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)PA[i][j]=PA[j][i]=b++;
  std::array<int,6> p={0,1,2,3,4,5};
  do{perm.push_back(p);}while(std::next_permutation(p.begin(),p.end()));
  std::ifstream f(argv[1]);std::string line,kind;
  if(!f)throw std::runtime_error("no hard input");
  while(std::getline(f,line)){
    std::istringstream i(line);
    if(!(i>>kind)||kind!="case")continue;
    int t,e;Row r{};
    if(!(i>>t>>e))throw std::runtime_error("bad case");
    for(auto& x:r)if(!(i>>x))throw std::runtime_error("bad mask");
    if(t<0||t>2)throw std::runtime_error("bad case type");
    check(t,e,r);
  }
  std::cout<<"cases "<<totalCases<<" distinct_rules_total "<<totalRules<<" orientations "<<tested
           <<" verified_at_most4 "<<covered<<" uncovered "<<bad<<" observed_MAX "<<maximum<<"\n";
  std::cout<<"repair calls "<<repairCalls<<" successes "<<repairSuccess<<" gain1 "<<repairAdds1<<" gain2 "<<repairAdds2<<" remove0 "<<usedRemove[0]<<" remove1 "<<usedRemove[1]<<" remove2 "<<usedRemove[2]<<" remove3 "<<usedRemove[3]<<"\n";
  std::cout<<"formula-covered full rows "<<specialRow<<" high columns "<<specialColumn<<"\n";
  std::cout<<"old repair calls "<<oldCalls<<" success "<<oldVerified<<" branches "<<oldContingencies<<" fails "<<oldFails<<"\n";
  if(totalCases==0)throw std::runtime_error("zero cases");
  return bad?3:0;
} catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 1;}
