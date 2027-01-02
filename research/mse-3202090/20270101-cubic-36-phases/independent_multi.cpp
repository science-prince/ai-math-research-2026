#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <vector>
constexpr int J=2944,W=8554514,D=360,G=7;
constexpr std::array<int,34> divs={5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151};
constexpr std::array<int,24> mods={5,73,181,37,61,17,41,7,19,31,11,13,97,109,241,271,331,421,541,601,631,661,1129,2161};
int mp(int a,int n,int p){int b=1;for(;n;n>>=1,a=int(1LL*a*a%p))if(n&1)b=int(1LL*a*b%p);return b;}
int qAt(int i){return 25+24*(J+i);}
struct Row{int j,d,h;char rule;};
bool prime(int q){if(q<2)return false;for(int d=2;1LL*d*d<=q;++d)if(q%d==0)return false;return true;}
long long cube_comparisons=0;
void local_omit(int q,int D0,int e0,int l,int h){
 assert(l>1&&h>0&&mp(q%l,D0*h,l)==1);
 for(int k=0;k<h;++k){int r=(mp(q%l,e0+D0*k,l)+l-q%l)%l;
  for(int x=0;x<l;++x){assert(r!=(1LL*x*x*x-x+l)%l);++cube_comparisons;}
 }
}
int main(int argc,char** argv){
 assert(argc==2); const int E=std::stoi(argv[1]);
 auto start=std::chrono::steady_clock::now();
 std::array<std::vector<char>,mods.size()> reject;
 for(size_t i=0;i<mods.size();++i){
  int l=mods[i]; std::vector<char> image(l,false); int f=0;
  for(int a=0;a<l;++a){image[f]=true;f=int((f+3LL*a*(a+1))%l);}
  auto &b=reject[i];b.resize(l,false);
  for(int q=0;q<l;++q){
   int v=mp(q,D,l),h=v==1?1:v*v%l==1?2:1LL*v*v%l*v%l==1?3:0;
   if(h==0)continue;
   bool z=true;
   for(int k=0,y=mp(q,E,l);k<h;++k,y=y*v%l)if(image[(y+l-q)%l]){z=false;break;}
   b[q]=z;
  }
 }
 std::ifstream in("flat"+std::to_string(E)+".tsv"), tails("tails"+std::to_string(E)+".tsv");
 assert(in&&tails);
 std::set<std::pair<int,int>> refs; int tq,te;
 while(tails>>tq>>te)refs.emplace(tq,te);
 const size_t refsize=refs.size();
 int n=0,f=0,d=0,b=0,w=0,t=0;
 for(int i=0;i<W;++i){
  int q=qAt(i);
  if(std::any_of(divs.begin(),divs.end(),[&](int l){return q%l==0;}))continue;
  bool z=false;
  for(size_t k=0;k<mods.size();++k)if(reject[k][q%mods[k]]){z=true;break;}
  if(z)continue;
  Row r; assert(in>>r.j>>r.rule>>r.d>>r.h); assert(i==r.j);
  ++n;
  if(r.rule=='f'){assert(r.d>1&&r.d<q&&q%r.d==0&&!prime(q));++f;continue;}
  assert(prime(q));
  if(r.rule=='d'){local_omit(q,D,E,r.d,r.h);++d;continue;}
  assert(r.rule=='r');++b;
  for(int k=0;k<G;++k){
   char y;int l,h;assert(in>>y>>l>>h);
   if(y=='t'){assert(refs.erase({q,E+D*k})==1);++t;}
   else{assert(y=='p');local_omit(q,D*G,E+D*k,l,h);++w;}
  }
 }
 std::string leftover;assert(!(in>>leftover)&&refs.empty());
 assert(f+d+b==n && w+t==7*b && size_t(t)==refsize);
 std::cout<<"WIDTH="<<W<<" E360="<<E<<" E2520_CLASSES="<<G<<" EXACT_PROSPECTS="<<n<<" FACTORS="<<f
 << " DIRECT="<<d<<" REFINED_PARENT_ROWS="<<b<<" REFINED_MODULAR="<<w<<" VERIFIED_KNOWN_TAIL="<<t
 <<" CUBIC_COMPARISONS="<<cube_comparisons<<" MISMATCH=0 SECONDS="
 <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
}

