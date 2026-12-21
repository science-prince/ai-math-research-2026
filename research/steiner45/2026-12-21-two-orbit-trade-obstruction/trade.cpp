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

 vector<int> fixed(choose[45][6]+1), active(choose[45][6]+1), conflict(choose[45][6]+1);
 if(fixedCore)for(auto& q:oldCore)for(int i:q)fixed[i]=1;
 int nwin=0;long long tests=0;int current=0;
 for(int t=0;t<(int)W.size();t++){
    const auto& w=W[t];
    ++stamp;
    for(int k=0;k<18;k++)for(int i:incidence(w[k])){
       assert(active[i]!=stamp);active[i]=stamp;conflict[i]=1<<k;
    }
    array<vector<pair<int,int>>,8> z;
    for(int f:{0,3})for(int j=0;j<(int)cat[f].size();j++){
       int c=0;
       for(int i:cat[f][j].incidence) {
           if(fixed[i]){c=-1;break;}
           if(active[i]==stamp) c|=conflict[i];
           if(p(c)>2)break;
       }
       if(c>=0&&p(c)<=2)z[f].push_back({j,c});
    }
    int reps=0;array<long long,8> found{}, tried{}, nodesf{}, covers{};int capn=0;
    for(int k=0;k<18;k++)for(int h=k+1;h<18;h++)if((w[k]&X)==(w[h]&X)){
        const int mask=(1<<k)|(1<<h); const U a=w[k]&X, all=(w[k]^w[h]);assert(p(all)==8&&!(a&all));
        const U bit=all&-all;int f0=0;for(int i=0;i<8;i++)if(A[i]==a)f0=i;
        vector<int> ext;for(U m=all^bit;m;m&=m-1)ext.push_back(l(m));assert(ext.size()==7);
        auto valid=[&](U b){
           for(int g=1;g<27;g++)if(p(b&mv(b,g))>=6)return false;
           for(int i:incidence(b))if(fixed[i]||(active[i]==stamp&&(conflict[i]&~mask)))return false;
           return true;
        };
        array<vector<int>,8> cand;
        for(int f:{0,3})for(auto [j,c]:z[f])if(!(c&~mask))cand[f].push_back(j);
        for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int u=j+1;u<7;u++){
          U e=bit|(1ull<<ext[i])|(1ull<<ext[j])|(1ull<<ext[u]), b=a|e,d=a|(all^e);
          if(b==w[k]||b==w[h])continue;
          if(!valid(b)||!valid(d))continue;
          bool ok=true;for(int g=0;g<27;g++)if(p(b&mv(d,g))>=6){ok=false;break;}
          if(!ok)continue;
          int st=++current;
          for(int i:incidence(b))seen[i]=st;
          for(int i:incidence(d))seen[i]=st;
          reps++;
          for(int f:{0,3}){
            vector<int> cs;U cover=0;
            for(int k:cand[f])if(none_of(cat[f][k].incidence.begin(),cat[f][k].incidence.end(),[&](int i){return seen[i]==st;})){
                cs.push_back(k);cover|=cat[f][k].e;
            }
            ++tried[f];++tests;nodes=0;seq.clear();capped=false;
            U want=((1ull<<45)-1)^X;
            if(cover==want){
                covers[f]++;
                if(dfs(f,cs,want)){
                  found[f]++;nwin++;
                  cout<<"WIN "<<t<<" "<<f0<<" "<<f<<" "<<k<<" "<<h<<" "<<b<<" "<<d<<endl;
                  cout<<"PAIR ";for(U a:w)cout<<a<<" ";cout<<endl;
                  cout<<"ADD ";for(int q:seq)cout<<cat[f][q].b<<" ";cout<<endl;
                }
            }
            nodesf[f]+=nodes;capn+=capped;
          }
        }
    }
    cout<<"t "<<t<<" reps "<<reps<<" covers "<<covers[0]<<" "<<covers[3]<<" nodes "<<nodesf[0]<<" "<<nodesf[3]<<" wins "<<found[0]<<" "<<found[3]<<" capped "<<capn<<endl;
 }
 cout<<"all tests "<<tests<<" wins "<<nwin<<endl;
}
