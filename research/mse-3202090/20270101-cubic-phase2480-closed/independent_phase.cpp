#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <chrono>
using u64=std::uint64_t;
constexpr int J=2944,W=8554514,D=2520,E=2480;
constexpr std::array<int,34> divs={5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151};
constexpr std::array<int,18> mods={5,7,13,17,19,31,37,41,61,71,73,127,181,211,241,421,631,2521};
int mp(int a,int n,int p){int b=1;for(;n;n>>=1,a=int(1LL*a*a%p))if(n&1)b=int(1LL*a*b%p);return b;}
int qAt(int i){return 25+24*(J+i);}
bool prime(int q){if(q<2)return false;for(int d=2;1LL*d*d<=q;++d)if(q%d==0)return false;return true;}
struct Record{int j,d,h;char rule;};
int main(){
 auto start=std::chrono::steady_clock::now();
 std::array<std::vector<char>,mods.size()> reject;
 for(size_t i=0;i<mods.size();++i){
  int l=mods[i]; std::vector<char> occupied(l,false); int f=0;
  for(int a=0;a<l;++a){occupied[f]=true; f=int((f+3LL*a*(a+1))%l);}
  reject[i].resize(l,false);
  for(int q=0;q<l;++q){
   int p=mp(q,D,l),h=p==1?1:p*p%l==1?2:1LL*p*p%l*p%l==1?3:0;
   if(h==0)continue;
   int y=mp(q,E,l); bool r=true;
   for(int k=0;k<h;++k,y=y*p%l)if(occupied[(y+l-q)%l]){r=false;break;}
   reject[i][q]=r;
  }
 }
 std::ifstream in("whole_phase_candidate.tsv"); assert(in);
 std::vector<Record> rs; Record t;
 while(in>>t.j>>t.rule>>t.d>>t.h)rs.push_back(t);
 assert(in.eof()&&rs.size()==1031);
 size_t next=0; int factors=0,witnesses=0; long long compare=0;
 for(int i=0;i<W;++i){
  int q=qAt(i);
  if(std::any_of(divs.begin(),divs.end(),[&](int l){return q%l==0;}))continue;
  bool bad=false;
  for(size_t k=0;k<mods.size();++k)if(reject[k][q%mods[k]]){bad=true;break;}
  if(bad)continue;
  assert(next<rs.size()&&i==rs[next].j);
  auto a=rs[next++];
  if(a.rule=='f'){assert(a.d>1&&a.d<q&&q%a.d==0&&!prime(q));++factors;continue;}
  assert(a.rule=='p'&&prime(q)&&a.d>1&&a.h>0&&mp(q%a.d,D*a.h,a.d)==1);
  for(int k=0;k<a.h;++k){
   int l=a.d,r=(mp(q%l,E+D*k,l)+l-q%l)%l;
   for(int x=0;x<l;++x){assert(r!=(1LL*x*x*x-x+l)%l);++compare;}
  }
  ++witnesses;
 }
 assert(next==1031&&factors==507&&witnesses==524);
 std::cout<<"WIDTH="<<W<<" E="<<E<<" EXACT_CANDIDATES="<<next<<" FACTORS="<<factors
   <<" PRIME_MODULAR_WITNESSES="<<witnesses<<" DIRECT_CUBIC_COMPARISONS="<<compare
   <<" MISMATCH=0 SECONDS="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}

