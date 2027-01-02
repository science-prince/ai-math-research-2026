/* Emit the exact finite obstruction CNF for rooted 20-packing extension.
   A no-good clause uses literal disjoint replacement triangles, not a score heuristic. */
#define main unused_puncture_driver
#include "../pack_regular13.cc"
#undef main
#include <set>
#include <vector>
using Row=std::vector<int>;
using Mask=__uint128_t;
constexpr Mask All=(Mask(1)<<M)-1;
std::array<Mask,NT> em;
std::vector<int> base;
bool original[NT]={};
Mask avail0;
std::set<Row> result;
U subsets=0,calls=0, hit=0;
int target;
void generate(const Row& opts,unsigned i,Mask occ,Row& picked,int k){
 ++calls;
 if(!k){
  ++hit;
  result.insert(picked);return;
 }
 if(int(opts.size())-int(i)<k)return;
 for(;int(opts.size())-int(i)>=k;i++)if(!(occ&em[opts[i]])){
   int j=opts[i];picked.push_back(j);
   generate(opts,i+1,occ|em[j],picked,k-1);picked.pop_back();
 }
}
void classes(int k,int i,Mask released){
 if(!k){
  ++subsets;Row options, prefix;
  for(int t=0;t<NT;t++)if(!original[t]&&(em[t]&released)==em[t])options.push_back(t);
  generate(options,0,0,prefix,target);
  return;
 }
 for(;int(base.size())-i>=k;i++)classes(k-1,i+1,released|em[base[i]]);
}
int main(int argc,char**argv){
 if(argc!=6&&argc!=7)return 2;
 int gain=argc==7?std::atoi(argv[6]):2;assert(2<=gain&&gain<=4);
 int b=std::atoi(argv[2]),k=std::atoi(argv[3]);assert(0<=k&&k<=6);
 init();
 for(int t=0;t<NT;t++)for(int e:edges[t])em[t]|=Mask(1)<<e;
 std::ifstream in(argv[1]);std::ofstream hist(argv[4]),cnf(argv[5]);
 assert(in.good()&&hist.good()&&cnf.good());
 std::string line;
 while(std::getline(in,line)){
  if(!line.starts_with("BASE "+std::to_string(b)+" "))continue;
  for(int t=0;t<NT;t++){
   auto [x,y,z]=vertices[t];
   auto key=" "+std::to_string(x)+","+std::to_string(y)+","+std::to_string(z)+" ";
   if((line+" ").find(key)!=std::string::npos)base.push_back(t);
  }
 }
 assert(base.size()==20);
 Mask used=0;for(int t:base){assert(!original[t]&&!(used&em[t]));original[t]=true;used|=em[t];}
 avail0=All^used;
 for(int i=0;i<=k;i++){
  target=i+gain;U bef=result.size(),s0=subsets,m0=calls,h0=hit;
  classes(i,0,avail0);
  std::cout<<"BASE "<<b<<" GAIN "<<gain<<" REMOVE "<<i<<" subsets "<<subsets-s0<<" calls "<<calls-m0
    <<" raw-patterns "<<hit-h0<<" new-clauses "<<result.size()-bef<<" cumulative "<<result.size()<<"\n";
 }
 hist<<"BASE "<<b;for(int t:base)hist<<" "<<t;hist<<"\n";
 cnf<<"p cnf "<<M+NT<<" "<<8*NT+base.size()+result.size()<<"\n";
 for(int t=0;t<NT;t++){
  for(int j=0;j<8;j++){
   for(int k=0;k<3;k++)cnf<<(j>>k&1? -1:1)*(edges[t][k]+1)<<" ";
   cnf<<(j==2||j==5?1:-1)*(M+t+1)<<" 0\n";
  }
 }
 for(int t:base)cnf<<-(M+t+1)<<" 0\n";
 for(const Row& q:result){
   hist<<"TRADE";for(int t:q){hist<<" "<<t;cnf<<M+t+1<<" ";}
   hist<<"\n";cnf<<"0\n";
 }
 assert(cnf.good()&&hist.good());
}
