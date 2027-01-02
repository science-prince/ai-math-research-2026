/* Independent positive proof verifier.  Generate moves from outneighbor lists,
   compare actual score deficits, and check explicitly oriented triples. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using X=__uint128_t;
using U=uint64_t;
constexpr int N=13,M=78;
using Adj=std::array<unsigned,N>;
using Triple=std::array<int,3>;
int edge[N][N];
std::vector<Triple> Ts;
void init(){
 int b=0;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)edge[i][j]=edge[j][i]=b++;
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)Ts.push_back({i,j,k});
}
X parse(const std::string& row){
 X r=0;assert(row.size()==M);
 for(int i=0;i<M;i++){assert(row[i]=='0'||row[i]=='1');if(row[i]=='1')r|=X(1)<<i;}return r;
}
Adj graph(X m){
 Adj out{};
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){
   if(m>>edge[a][b]&1)out[a]|=1u<<b;else out[b]|=1u<<a;
 }
 return out;
}
bool good(const Adj& A,int t){
 auto [a,b,c]=Ts[t];unsigned set=(1u<<a)|(1u<<b)|(1u<<c);
 return __builtin_popcount(A[a]&set)==2||__builtin_popcount(A[b]&set)==2||__builtin_popcount(A[c]&set)==2;
}
void verifyList(const Adj& A,const std::vector<int>& P,int size){
 assert((int)P.size()==size);bool observed[M]={};
 for(int t:P){
  assert(t>=0&&t<(int)Ts.size()&&good(A,t));
  auto [a,b,c]=Ts[t];
  for(int ix:{edge[a][b],edge[a][c],edge[b][c]}){assert(!observed[ix]);observed[ix]=true;}
 }
}
struct Move{X flip;int loss,gain;};
std::vector<Move> makeMoves(const Adj& A){
 std::vector<Move> P;
 for(int a=0;a<N;a++)for(unsigned B=A[a];B;B&=B-1){
    int b=__builtin_ctz(B);X e=X(1)<<edge[a][b];
    P.push_back({e,a,b});
    for(unsigned C=A[b];C;C&=C-1){
       int c=__builtin_ctz(C);assert(a!=c);
       P.push_back({e|(X(1)<<edge[b][c]),a,c});
    }
 }
 return P;
}
std::vector<X> reconstruct(X base,int cutoff){
 auto regular=graph(base);for(auto x:regular)assert(__builtin_popcount(x)==6);
 std::vector<X>Z;
 for(auto u:makeMoves(regular)){
    auto A=graph(base^u.flip);
    std::array<int,N> degree;for(int a=0;a<N;a++)degree[a]=__builtin_popcount(A[a]);
    for(auto v:makeMoves(A)){
       int s=0;for(int a=0;a<N;a++)s+=std::max(0,degree[a]-(a==v.loss)+(a==v.gain)-6);
       if(s!=2)continue;
       X f=u.flip^v.flip;
       if(__builtin_popcountll((U)f)+__builtin_popcountll((U)(f>>64))>=cutoff)Z.push_back(f);
    }
 }
 std::sort(Z.begin(),Z.end());Z.erase(std::unique(Z.begin(),Z.end()),Z.end());
 return Z;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();
 std::ifstream base(argv[1]),cert(argv[2]);assert(base&&cert);
 std::map<long,std::map<X,std::vector<int>>> certs;
 std::map<long,std::pair<U,U>> counts;
 std::string s;long z;U payload,unresolved;bool done=false;
 while(std::getline(cert,s)){
   std::stringstream b(s);std::string k;b>>k;
   if(k=="REPAIR"){
      std::string h,l;int r;assert(b>>z>>h>>l>>r);assert(r>0&&r<=4);
      X f=(X(std::stoull(h,nullptr,16))<<64)|std::stoull(l,nullptr,16);
      std::vector<int> P(22);for(auto& t:P)assert(b>>t);
      assert(certs[z].emplace(f,P).second);
   }else if(k=="BASE"){
      int n;U seen,simple;assert(b>>z>>n>>seen>>simple);
      assert(counts.emplace(z,std::pair{seen,simple}).second);
   }else if(k=="FINAL"){
      std::string tag;assert(b>>payload>>tag>>unresolved);assert(tag=="unresolved"&&unresolved==0);
      done=true;
   }
 }
 assert(done);
 U total=0,repairs=0;
 long i;int n;std::string row;
 while(base>>i>>n>>row){
   X m=parse(row);std::vector<int>P(n);for(auto& t:P)assert(base>>t);
   verifyList(graph(m),P,n);
   auto Z=reconstruct(m,n-21);
   U imported=certs[i].size(),simple=0;
   for(X f:Z){
      auto A=graph(m^f);int v=0;for(int t:P)v+=good(A,t);
      if(v>=22){simple++;continue;}
      auto it=certs[i].find(f);assert(it!=certs[i].end());
      verifyList(A,it->second,22);certs[i].erase(it);
   }
   assert(Z.size()==counts.at(i).first&&simple==counts.at(i).second);
   assert(certs[i].empty()&&Z.size()==simple+imported);
   counts.erase(i);certs.erase(i);total+=Z.size();repairs+=imported;
   std::cout<<"matched "<<i<<" distinct eligible "<<Z.size()<<" inherited "<<simple<<" patched "<<imported<<std::endl;
 }
 assert(counts.empty()&&certs.empty()&&total==payload);
 // Sharp example: three cyclic blocks 4+4+5, first two obtained by deleting
 // one point from C5, last one C5 itself. All TT3s use one within-block pair.
 int g[N];Adj A{};
 for(int a=0;a<N;a++)g[a]=a<4?0:a<8?1:2;
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(a!=b){
    if(g[a]!=g[b]){if((g[a]+1)%3==g[b])A[a]|=1u<<b;}
    else if((b-a+5)%5<=2)A[a]|=1u<<b;
 }
 int ub=0,imb=0;
 for(int a=0;a<N;a++){
   imb+=std::max(0,__builtin_popcount(A[a])-6);
   for(int b=a+1;b<N;b++)ub+=g[a]==g[b];
 }
 assert(imb==2&&ub==22);
 for(int t=0;t<(int)Ts.size();t++)if(good(A,t)){
   auto [a,b,c]=Ts[t];assert(g[a]==g[b]||g[a]==g[c]||g[b]==g[c]);
 }
 std::cout<<"EXIT0 exact near-regular closure: "<<total<<" cases, "<<repairs
          <<" literal repairs, sharp upper "<<ub<<" at imbalance "<<imb<<std::endl;
}
