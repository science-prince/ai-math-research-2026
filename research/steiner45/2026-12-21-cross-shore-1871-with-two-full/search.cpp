#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <iostream>
#include <vector>
#include <random>
#include <chrono>
using namespace std;
using U=uint64_t;
constexpr int M=768;
constexpr U FULL=(1ULL<<36)-1;
inline int pop(U x){return __builtin_popcountll(x);}
inline int lsb(U x){return __builtin_ctzll(x);}
struct Bits{array<U,M> a{};void add(int i){a[i/64]|=1ull<<(i%64);} void drop(int i){a[i/64]&=~(1ull<<(i%64));}};
struct Candidate{U block,cover;array<U,27> orbit;int s;};
array<array<int,45>,27> P;
array<U,8> anchors;
array<Bits,8> families;
array<Bits,288> owner;
vector<Bits> compatible;
vector<Candidate> C;
array<int,9> window;
vector<int> stackpos;
int words;
mt19937_64 dfs_rng;
long long nodes,limit;int best;bool capped;
U move(U a,int g){U b=0;while(a){int k=lsb(a);a&=a-1;b|=1ULL<<P[g][k];}return b;}
bool compat(const Candidate&x,const Candidate&y){
 if(x.s/4!=y.s/4)return true;
 if(x.s==y.s && (x.cover&y.cover))return false;
 for(U b:y.orbit)if(pop(b&x.block)>=6)return false;
 return true;
}
bool search(const Bits &active,array<U,8> left,int rem){
 if(++nodes>limit){capped=true;return false;}
 best=min(best,rem);
 if(!rem)return true;
 int pivot=-1,minc=INT_MAX;
 // Compute exact MRV with threshold abandonment and per-family word bounds.
 for(int s=0;s<8;s++) for(U t=left[s];t;t&=t-1){
  const int pos=36*s+lsb(t);
  int cnt=0;const auto& x=owner[pos].a;
  for(int j=window[s];j<=window[s+1];++j){
   cnt+=pop(x[j]&active.a[j]);
   if(cnt>=minc)break;
  }
  if(!cnt)return false;
  if(cnt<minc){minc=cnt;pivot=pos;}
 }
 assert(pivot>=0);
 const int sf=pivot/36;
 vector<int> options;
 for(int j=window[sf];j<=window[sf+1];j++)for(U t=owner[pivot].a[j]&active.a[j];t;t&=t-1)
   options.push_back(64*j+lsb(t));
 shuffle(options.begin(),options.end(),dfs_rng);
 for(int c:options){
  Bits next;
  for(int k=0;k<words;k++)next.a[k]=active.a[k]&compatible[c].a[k];
  auto nextleft=left;
  assert((nextleft[sf]&C[c].cover)==C[c].cover);
  nextleft[sf]^=C[c].cover;
  stackpos.push_back(c);
  if(search(next,nextleft,rem-1))return true;
  stackpos.pop_back();
  if(capped)return false;
 }
 return false;
}

struct State{vector<int> have;Bits active;};
long long steps=0;
int target;
vector<int> winner;
mt19937_64 rng(0x90bfee123ull);
int zpop(const Bits&a,const Bits&b,int lo,int hi){
 int c=0;for(int k=lo;k<=hi;k++)c+=pop(a.a[k]&b.a[k]);return c;
}
vector<int> options(const Bits&a,int lo,int hi){
 vector<int> o;
 for(int k=lo;k<=hi;k++)for(U t=a.a[k];t;t&=t-1)o.push_back(k*64+lsb(t));
 return o;
}
vector<int> randpack(const Bits& allowed,int lo,int hi,long long iterations,int keepMin,int keepMax){
 vector<int> seed, record;
 for(long long it=0;it<iterations;it++){
   Bits active=allowed;vector<int> sofar;
   if(!seed.empty() && rng()%32){
    shuffle(seed.begin(),seed.end(),rng);
    int eject=keepMin+rng()%(keepMax-keepMin+1);
    int keep=max((int)seed.size()-eject,0);
    for(int i=0;i<keep;i++){
     auto v=seed[i];sofar.push_back(v);
     for(int k=lo;k<=hi;k++)active.a[k]&=compatible[v].a[k];
    }
   }
   int width=4+(rng()%64);
   while(true){
    auto O=options(active,lo,hi);
    if(O.empty())break;
    int rank=-1,b=-1;
    for(int ty=0;ty<min(width,(int)O.size());ty++){
      int v=O[rng()%O.size()];
      int r=zpop(active,compatible[v],lo,hi);
      if(r>rank){b=v;rank=r;}
    }
    sofar.push_back(b);for(int k=lo;k<=hi;k++)active.a[k]&=compatible[b].a[k];
   }
   if(sofar.size()>record.size()){record=sofar;}
   if(sofar.size()>=seed.size() || (it % 8==0 && sofar.size()+1>=record.size())||it%213==0)seed=sofar;
 }
 return record;
}
int main(int argc,char** argv){
 assert(argc>=3); int n,k=stoi(argv[1]);limit=stoll(argv[2]); assert(k>=1&&k<=8);
 assert(cin>>n&&n==899);vector<U> B(n);for(auto& b:B)cin>>b;
 for(auto& a:anchors)cin>>a;
 for(auto& p:P)for(auto& i:p)cin>>i;
 assert(cin);
 vector<int> ex; int unionmask=255;
 for(int s=0;s<8;s++){
  const U a=anchors[s];bool Y=a>>36;
  vector<int>E;for(int i=0;i<45;i++)if(i<27||((i-27)/9)!=Y)E.push_back(i);
  assert(E.size()==36&&pop(a)==5&&((a>>(Y?36:27))<512));
  const int start=C.size();window[s]=start/64;
  if(!(unionmask>>s&1)) continue;
  vector<pair<U,int>> forbid;for(U b:B){int z=pop(b&a);if(z>=2)forbid.emplace_back(b,6-z);}
  for(int i=0;i<36;i++)for(int j=i+1;j<36;j++)for(int u=j+1;u<36;u++)for(int v=u+1;v<36;v++){
    const U out=(1ULL<<E[i])|(1ULL<<E[j])|(1ULL<<E[u])|(1ULL<<E[v]);
    if(pop(out&((1ULL<<27)-1))!=3)continue;
    if(any_of(forbid.begin(),forbid.end(),[&](auto w){return pop(out&w.first)>=w.second;}))continue;
    Candidate c{a|out,(1ULL<<i)|(1ULL<<j)|(1ULL<<u)|(1ULL<<v),{},s};
    bool ok=true;
    for(int g=0;g<27;g++){c.orbit[g]=move(c.block,g);if(g&&pop(c.orbit[g]&c.block)>=6){ok=false;break;}}
    if(!ok)continue;
    assert(C.size()<64*M);int idx=C.size();
    C.push_back(c);families[s].add(idx);
    for(int t:{i,j,u,v})owner[36*s+t].add(idx);
  }
  cout<<"family "<<s<<" count "<<C.size()-start<<endl;
 }
 window[8]=C.size()/64;if(C.size()==64*M)window[8]--;
 words=(C.size()+63)/64;
 compatible.resize(C.size());
 for(int i=0;i<(int)C.size();i++)for(int j=0;j<i;j++)if(C[i].s/4==C[j].s/4&&compat(C[i],C[j])){
   compatible[i].add(j);compatible[j].add(i);
 }


const int trials=limit;
array<vector<int>,2> record;
for(int s=0;s<8;s++){
 if(s%4==0)continue;
 int lo=window[(s/4)*4],hi=window[(s/4)*4+4];
 Bits side;
 for(int t=(s/4)*4;t<(s/4)*4+4;t++)if(t!=s)
  for(int j=lo;j<=hi;j++)side.a[j]|=families[t].a[j];
 for(int trial=0;trial<trials;trial++){
  dfs_rng.seed((4*trial+1234)*17+193*s);limit=9999;
  nodes=0;best=9;capped=false;stackpos.clear();
  array<U,8> left{};left[s]=FULL;
  if(!search(families[s],left,9))continue;
  Bits a=side;
  for(int i:stackpos)for(int j=lo;j<=hi;j++)a.a[j]&=compatible[i].a[j];
  auto extras=randpack(a,lo,hi,60,1,4);
  if(9+extras.size()>record[s/4].size()){
   record[s/4]=stackpos;
   record[s/4].insert(record[s/4].end(),extras.begin(),extras.end());
   cout<<"improvement "<<s/4<<" "<<s<<" "<<trial<<" "<<record[s/4].size()<<endl;
  }
 }
}
for(int sh=0;sh<2;sh++){
 cout<<"shore "<<sh<<" "<<record[sh].size()<<endl;
 for(int c:record[sh])cout<<"w "<<C[c].s<<" "<<C[c].block<<"\n";
}
}
