/* Independent validator: regenerate the exact exceptional spoke assignments
   from the unmodified graph and first packing, and check every lower witness. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
constexpr int N=13,E=78,NT=286;
using U=uint64_t;
using Adj=std::array<unsigned,N>;
using T3=std::array<int,3>;
std::vector<T3> tri;
int edges[N][N];
void init(){
 for(int a=0,r=0;a<N;a++)for(int b=a+1;b<N;b++)edges[a][b]=edges[b][a]=r++;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)tri.push_back({a,b,c});
}
unsigned rd(std::istream& s,int n){
 unsigned a=0;
 for(int j=0;j<n;j++){int z=s.get();assert(z>=0);a|=unsigned(z)<<(8*j);}
 return a;
}
Adj parse(const std::string& s){
 Adj a{};assert(s.size()==E);
 for(int i=0,r=0;i<N;i++)for(int j=i+1;j<N;j++,r++){
   assert(s[r]=='0'||s[r]=='1');
   if(s[r]=='1')a[i]|=1u<<j;else a[j]|=1u<<i;
 }
 for(auto v:a)assert(__builtin_popcount(v)==6);
 return a;
}
Adj attach(Adj A,int x,unsigned star){
 assert(!(star>>x&1));
 for(int y=0;y<N;y++)if(y!=x){
   if(star>>y&1u)A[y]&=~(1u<<x);else A[y]|=1u<<x;
 }
 A[x]=star;return A;
}
std::vector<int> readPack(std::istream& w,bool primary){
 int status=rd(w,1);assert(rd(w,1)==0);
 int n=primary?(status==1?26:status==4?24:25):status;
 assert(primary?(status>0&&status<5):(status==0||status==26));
 std::vector<int>P(n);
 for(int i=0;i<26;i++){
    int t=rd(w,2);assert(t>=0&&t<NT);
    if(i<n)P[i]=t;
 }
 return P;
}
bool isT(const Adj& A,int i){
 auto [x,y,z]=tri[i];unsigned s=(1u<<x)|(1u<<y)|(1u<<z);
 return __builtin_popcount(A[x]&s)==2||__builtin_popcount(A[y]&s)==2||__builtin_popcount(A[z]&s)==2;
}
void checkPack(const Adj& A,const std::vector<int>& P){
 bool seen[E]={};
 for(int i:P){
  assert(i>=0&&i<NT&&isT(A,i));
  auto [a,b,c]=tri[i];for(int e:{edges[a][b],edges[a][c],edges[b][c]}){
   assert(!seen[e]);seen[e]=true;
  }
 }
}
struct Pair {unsigned both,a,b,cyc;};
struct Match {std::vector<Pair> W;unsigned free,cyc;};
Match pairs(const Adj& A,const std::vector<int>& P,int x){
 Match M;M.free=((1u<<N)-1)^(1u<<x);M.cyc=0;
 for(int i:P){
   const T3 t=tri[i];
   int u=-1,v=-1;bool use=false;
   for(int a:t){if(a==x)use=true;else if(u<0)u=a;else v=a;}
   if(!use)continue;
   assert(u>=0&&v>=0);
   unsigned a=1u<<u,b=1u<<v,c=(A[u]>>v&1u)?a:b;
   assert((M.free&(a|b))==(a|b));M.free^=a|b;M.cyc|=c;
   M.W.push_back({a|b,a,b,c});
 }
 return M;
}
template<class F>
void enumerate(const Match& C,int at,int safe,unsigned x,const F& emit){
 if(at==(int)C.W.size()){
   unsigned free=C.free;
   for(unsigned y=free;;y=(y-1)&free){emit(x|y);if(!y)break;}
   return;
 }
 enumerate(C,at+1,safe,x,emit);
 if(safe){
   auto z=C.W[at];
   for(unsigned t:{z.a,z.b,z.both})enumerate(C,at+1,safe-1,x^t,emit);
 }
}
struct Repair {unsigned pick,keep;std::vector<int> a;};
int main(int argc,char**argv){
 if(argc!=6&&argc!=7)return 2;
 const bool literal=argc==7&&std::string(argv[6])=="all";
 if(argc==7&&!literal)return 2;
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
 U lo=std::strtoull(argv[1],nullptr,10),hi=std::strtoull(argv[2],nullptr,10);assert(lo<hi);
 std::ifstream old(argv[3],std::ios::binary),alt(argv[4],std::ios::binary),patch(argv[5],std::ios::binary);
 assert(old.good()&&alt.good()&&patch.good());old.seekg(lo*54);
 init();std::string row;U i=0,n=0,altNum=0,baseBad=0,altBad=0,repairNum=0,localTT=0,allMasks=0;
 while(i<hi&&std::cin>>row){
   U id=i++;if(id<lo)continue;
   Adj A=parse(row);
   auto P=readPack(old,true);auto Q=readPack(alt,false);
   checkPack(A,P);checkPack(A,Q);altNum+=!Q.empty();
   std::unordered_map<unsigned,Repair> m;
   unsigned num=rd(patch,2);
   for(unsigned l=0;l<num;l++){
      unsigned x=rd(patch,1),delta=rd(patch,2),pick=rd(patch,1),keep=rd(patch,4),add=rd(patch,1);
      assert(x<13&&delta<(1u<<13)&&!(delta>>x&1)&&pick<=1&&add<=22);
      std::vector<int> v(add);for(auto& u:v)u=rd(patch,2);
      assert(m.emplace((x<<13)|delta,Repair{pick,keep,v}).second);
   }
   for(int x=0;x<N;x++){
     auto L=pairs(A,P,x), B=pairs(A,Q,x);
     const int permitted=int(L.W.size())-(int(P.size())-21);
     if(permitted<0&&!literal)continue;
     auto check=[&](unsigned delta){
        baseBad++;
        int bad=0;for(auto z:B.W)bad+=((delta&z.both)==z.cyc);
        if(int(Q.size())-bad>=22)return;
        altBad++;
        auto it=m.find((x<<13)|delta);
        assert(it!=m.end());auto& t=it->second;
        const auto& src=t.pick?Q:P;
        assert(t.keep>>src.size()==0);
        std::vector<int> Z;
        for(unsigned j=0;j<src.size();j++)if(t.keep>>j&1)Z.push_back(src[j]);
        for(auto z:t.a)Z.push_back(z);
        assert(Z.size()==22);checkPack(attach(A,x,delta),Z);
        m.erase(it);repairNum++;localTT+=Z.size();
     };
     if(!literal)enumerate(L,0,permitted,L.cyc,check);
     else for(unsigned v=0;v<(1u<<N);v++)if(!(v>>x&1u)){
       auto actual=attach(A,x,v);
       unsigned remain=0;for(int t:P)remain+=isT(actual,t);
       if(remain<22)check(v);
       allMasks++;
     }
   }
   assert(m.empty());n++;
   if(n%100000==0)std::cout<<"verified "<<i<<" alt "<<altNum<<" base-bad "<<baseBad
                  <<" secondary-bad "<<altBad<<" literal repairs "<<repairNum<<std::endl;
 }
 assert(i==hi&&alt.peek()==EOF&&patch.peek()==EOF);
 std::cout<<"EXIT0 rows "<<n<<" alt "<<altNum<<" base-bad "<<baseBad<<" secondary-bad "<<altBad
          <<" repaired "<<repairNum<<" literal-repair-triples "<<localTT<<" all-masks "<<allMasks<<" no missing case"<<std::endl;
}
