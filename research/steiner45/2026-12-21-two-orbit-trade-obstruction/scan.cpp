#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <string>
#include <climits>
using namespace std;
using U=uint64_t;
constexpr U X=((1ull<<9)-1)<<27,Y=X<<9;
int p(U a){return __builtin_popcountll(a);}
int l(U a){return __builtin_ctzll(a);}
array<array<int,45>,27> G;
array<array<int,7>,46> choose{};
array<U,8>A;
vector<int> tab, seen;
vector<U> core;
int stamp;
U mv(U a, int g) {U z=0;for(;a;a&=a-1)z|=1ull<<G[g][l(a)];return z;}
int idx(U a){int t=0,j=1;for(;a;a&=a-1,j++)t+=choose[l(a)][j];return t;}
int orbit6(U a) {
 int key=idx(a);int v=tab[key];
 if(!v){v=key+1;for(int g=0;g<27;g++){int j=idx(mv(a,g));assert(!tab[j]||tab[j]==v);tab[j]=v;}}
 return v;
}
array<int,84> incidence(U a){array<int,84> z{};int i=0;
 for(U x=a;x;x&=x-1)for(U y=x&(x-1);y;y&=y-1)for(U u=y&(y-1);u;u&=u-1)
   z[i++]=orbit6(a^((x&-x)|(y&-y)|(u&-u)));
 assert(i==84);return z;
}
struct C{U b,e;array<int,84> incidence;};
array<vector<C>,8> cat;
void select(int f, bool fixedCore,int spill){
 U a=A[f],S=f<4?X:Y;vector<int> ext;
 for(int i=0;i<45;i++)if(!(S>>i&1))ext.push_back(i);
 for(int i=0;i<36;i++)for(int j=i+1;j<36;j++)for(int k=j+1;k<36;k++)for(int m=k+1;m<36;m++){
   if((i>=27)+(j>=27)+(k>=27)+(m>=27)>spill)continue;
   U e=(1ull<<ext[i])|(1ull<<ext[j])|(1ull<<ext[k])|(1ull<<ext[m]);U b=a|e;
   if(fixedCore&&any_of(core.begin(),core.end(),[&](U q){for(int g=0;g<27;g++)if(p(b&mv(q,g))>=6)return true;return false;}))continue;
   bool ok=true;for(int g=1;g<27;g++)if(p(b&mv(b,g))>=6){ok=false;break;}
   if(ok)cat[f].push_back({b,e,incidence(b)});
 }
}
bool cl(const C&a,const C&b){
 if(a.e&b.e)return true;
 for(int g=0;g<27;g++)if(p(a.b&mv(b.b,g))>=6)return true;
 return false;
}
vector<int> seq;long long nodes;long long cap=250000;bool capped;
bool dfs(int f,const vector<int>& cs,U rem){
 if(++nodes>cap){capped=true;return false;}
 if(!rem)return true;
 array<int,45> cnt{};
 for(int i:cs)for(U a=cat[f][i].e;a;a&=a-1)cnt[l(a)]++;
 int best=INT_MAX,w=-1;
 for(U a=rem;a;a&=a-1){int j=l(a);if(cnt[j]<best){w=j;best=cnt[j];}}
 if(!best)return false;
 for(int i:cs)if(cat[f][i].e>>w&1){
   vector<int> ne;
   for(int j:cs)if(i!=j&&!cl(cat[f][i],cat[f][j]))ne.push_back(j);
   seq.push_back(i);
   if(dfs(f,ne,rem^cat[f][i].e))return true;
   seq.pop_back();
   if(capped)return false;
 }
 return false;
}
int main(int argc,char** argv){
 int n;cin>>n;core.resize(n);for(U& b:core)cin>>b;for(U& a:A)cin>>a;
 for(auto& g:G)for(int& j:g)cin>>j;
 vector<array<U,18>> W;cin>>n;W.resize(n);for(auto& x:W)for(U& b:x)cin>>b;assert(cin);
 for(int i=0;i<46;i++){choose[i][0]=1;for(int j=1;j<=min(i,6);j++)choose[i][j]=(i?choose[i-1][j-1]+choose[i-1][j]:0);}
 tab.resize(choose[45][6]);seen.resize(choose[45][6]+1);
 int fixedCore=argc>1?stoi(argv[1]):1, spill=argc>2?stoi(argv[2]):4;
 for(int f:{0,3}){select(f,false,spill);cout<<"catalog "<<f<<" "<<cat[f].size()<<endl;}
 vector<array<int,84>> oldCore;for(U b:core)oldCore.push_back(incidence(b));
 int solved=0;
 for(int t=0;t<(int)W.size();t++){
   ++stamp;
   if(fixedCore)for(auto& z:oldCore)for(int i:z)seen[i]=stamp;
   for(U b:W[t])for(int i:incidence(b))seen[i]=stamp;
   for(int f:{0,3}){
     vector<int> cs;U cover=0;int count=0;auto& C=cat[f];
     for(int i=0;i<(int)C.size();i++)if(none_of(C[i].incidence.begin(),C[i].incidence.end(),[&](int j){return seen[j]==stamp;})){
       cs.push_back(i);cover|=C[i].e;
     }
     U want=((1ull<<45)-1)^X;nodes=0;seq.clear();capped=false;
     bool found=false;
     if(cover==want)found=dfs(f,cs,want);
     cout<<"s "<<t<<" "<<f<<" "<<cs.size()<<" "<<p(cover)<<" "<<nodes<<" "<<found<<" "<<capped<<endl;
     if(found){solved++;cout<<"PAIR ";for(U b:W[t])cout<<b<<' ';cout<<endl<<"ADD ";for(int i:seq)cout<<C[i].b<<' ';cout<<endl;}
     if(solved>=50)break;
   }
   if(solved>=50)break;
 }
 cout<<"solved "<<solved<<endl;
}
