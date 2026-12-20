// Deterministic exact-cover search; no timeout or randomized choices.
 // Protocol: 899, block masks, two free five-set representative masks, 27 by 45 action.
 // Modes 0,1,2 demand both families, first family only, second family only.
#include<bits/stdc++.h>
using namespace std;using u64=uint64_t;
array<array<int,45>,27>P;int pop(u64 x){return __builtin_popcountll(x);}
u64 devel(u64 b,int g){u64 r=0;while(b){int i=__builtin_ctzll(b);r|=1ULL<<P[g][i];b&=b-1;}return r;}
struct Cand {u64 a;uint64_t cover;int side;array<u64,27> orbit;};
vector<Cand> cand;vector<int> selected;bool compatible(int a,int b) {
 for(u64 x:cand[b].orbit) if(pop(x&cand[a].a)>=6)return false;
 return true;
}
vector<pair<u64,int>> sol;
long long nodes=0;
const u64 all=(1ULL<<36)-1;
array<vector<int>,72> by;
const int MAXW=64;
struct Bits {array<u64,MAXW>v{};void set(int x){v[x>>6]|=1ULL<<(x&63);}int counts(const Bits&other,int nw)const {int ans=0;for(int j=0;j<nw;j++)ans+=pop(v[j]&other.v[j]);return ans;}};
int nw;
array<Bits,72>owners;vector<Bits>keep;
bool exact(Bits active,u64 a,u64 b,int depth){
 ++nodes;
 
 if(a==all&&b==all){for(int c:selected)sol.push_back({cand[c].a,cand[c].side});return true;}
 if(!depth)return false;
 int opt=-1,small=INT_MAX;
 for(int s=0;s<2;s++){
  auto u=(s?b:a)^all;
  while(u){int k=__builtin_ctzll(u);u&=u-1;int pos=s*36+k;
    int m=owners[pos].counts(active,nw);
    if(m==0)return false;
    if(m<small){small=m;opt=pos;}
  }
 }
 Bits avail;
 for(int w=0;w<nw;w++)avail.v[w]=active.v[w]&owners[opt].v[w];
 for(int w=0;w<nw;w++)for(u64 t=avail.v[w];t;t&=t-1){
  int c=64*w+__builtin_ctzll(t);const auto &q=cand[c];Bits left;
  for(int z=0;z<nw;z++)left.v[z]=active.v[z]&keep[c].v[z];
  selected.push_back(c);
  if(exact(left,a|(q.side?0:q.cover),b|(q.side?q.cover:0),depth-1))return true;
  selected.pop_back();
 }
 return false;
}

bool sixes(u64 b,const unordered_set<u64> &seen){
 // 9-set has 84 six-subsets; use complement triples.
 u64 c=b;while(c){u64 i=c&-c;c-=i;u64 d=c;
  while(d){u64 j=d&-d;d-=j;u64 e=d;while(e){u64 k=e&-e;e-=k;if(seen.count(b^(i|j|k)))return false;}}}
 return true;
}
int main(){
 int n;assert(cin>>n); assert(n==899);vector<u64>B(n);for(auto&b:B)cin>>b;
 array<u64,2>S;cin>>S[0]>>S[1];for(auto &p:P)for(auto &v:p)cin>>v;
 unordered_set<u64> seen;seen.reserve(100000);
 for(auto b:B){
 u64 c=b;while(c){u64 i=c&-c;c-=i;u64 d=c;while(d){u64 j=d&-d;d-=j;u64 e=d;while(e){u64 k=e&-e;e-=k;assert(seen.insert(b^(i|j|k)).second);}}}}
 for(int s=0;s<2;s++){
  // Each anchor is contained in one nine-point side.
  int shore=bool(S[s]>>36);
  vector<int>ext;for(int i=0;i<45;i++)if(i<27||((i-27)/9)!=shore)ext.push_back(i);
  assert(S[s]&&pop(S[s])==5&&ext.size()==36);
  for(int i:ext)assert(!(S[s]>>i&1));
  int ct=0;
  for(int i=0;i<36;i++)for(int j=i+1;j<36;j++)for(int k=j+1;k<36;k++)for(int l=k+1;l<36;l++){
   u64 b=S[s]|(1ULL<<ext[i])|(1ULL<<ext[j])|(1ULL<<ext[k])|(1ULL<<ext[l]);
   if(!sixes(b,seen))continue;
   Cand x{b,(1ULL<<i)|(1ULL<<j)|(1ULL<<k)|(1ULL<<l),s,{}};
   x.orbit[0]=b;
   bool ok=true;for(int g=1;g<27;g++){x.orbit[g]=devel(b,g);if(pop(b&x.orbit[g])>=6){ok=false;break;}}
   if(!ok)continue;
   int next=cand.size();
   for(int t:{i,j,k,l})by[36*s+t].push_back(next);
   cand.push_back(x);ct++;
  }
  int lo=1e8,hi=0;for(int i=0;i<36;i++){int v=by[36*s+i].size();lo=min(lo,v);hi=max(hi,v);}
  cout<<"side "<<s<<" orbit count "<<ct<<" per outside point "<<lo<<".."<<hi<<"\n"<<flush;
  if(!lo){cerr<<"Uncovered point (unexpected in these fixtures)\n";return 1;}
 }

 int N=cand.size();nw=(N+63)/64;assert(nw<=MAXW);keep.resize(N);
 for(int p=0;p<72;p++)for(int q:by[p])owners[p].set(q);
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)
  if((cand[i].side!=cand[j].side||!(cand[i].cover&cand[j].cover))&&compatible(i,j)){
    keep[i].set(j);keep[j].set(i);}
 for(int mode=0;mode<3;mode++){
  Bits active;for(int i=0;i<N;i++)if(mode==0||mode==cand[i].side+1)active.set(i);
  nodes=0;sol.clear();
  bool ok=exact(active,mode==2?all:0,mode==1?all:0,mode?9:18);
  cout<<"mode "<<mode<<" "<<(ok?"YES":"NO")<<" nodes "<<nodes<<"\n"<<flush;
  for(auto [x,s]:sol)cout<<s<<" "<<x<<"\n";
 }
}
