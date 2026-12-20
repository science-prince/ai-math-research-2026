// Erdős 628 (3,6) / omega 5. Exact defect-profile feasibility, no ILP or SAT.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int ALL=31;
int pop(int m) { return __builtin_popcount((unsigned)m); }
vector<int> masks(int k) {
  vector<int> v;
  for(int m=1;m<=ALL;++m) if(pop(m)==k) v.push_back(m);
  return v;
}
const vector<int> pairs=masks(2), triples=masks(3), quads=masks(4);
array<int,32> cnt{};
array<int,5> xs{};
int N, mode;
long long pass0, pass1, pass2, orientationNodes;
set<array<int,5>> survivors;
vector<vector<int>> fullProfiles;
vector<int> extra;
int hasHigh;
int max4;
array<int,5> currentAnti{};
array<int,16> seenCoverage;
unordered_map<uint64_t,bool> knownRows;
long long rowProbes=0;
bool group3(int remaining,int need,const vector<int>& pool) {
  if(!remaining) return true;
  int a=__builtin_ctz((unsigned)remaining), rem=remaining&(remaining-1);
  for(int left=rem;left;left&=left-1){
    int b=__builtin_ctz((unsigned)left);
    if(mode>=3&&pool[a]==pool[b]&&pop(pool[a])==3)continue;
    for(int right=left&(left-1);right;right&=right-1){
      int c=__builtin_ctz((unsigned)right);
      if(mode>=3){
        if((pool[a]==pool[c]||pool[b]==pool[c])&&pop(pool[c])==3)continue;
        if(pop(pool[a]&pool[b]&pool[c])>1)continue;
      }
      if(((seenCoverage[pool[a]]|seenCoverage[pool[b]]|seenCoverage[pool[c]])&need)!=need)continue;
      if(group3(rem^(1<<b)^(1<<c),need,pool))return true;
    }
  }
  return false;
}
bool shared(int j,int budget,int used,int covered,const vector<int>& pool) {
  if(!budget)return group3(((1<<pool.size())-1)^used,63^covered,pool);
  for(int k=j;k+budget<=(int)pool.size();++k)
    if(shared(k+1,budget-1,used|(1<<k),covered|seenCoverage[pool[k]],pool))return true;
  return false;
}
int seen(int i,int d){int out=0,t=0;for(int j=0;j<5;++j) if(i!=j){if(!(d>>j&1))out|=1<<t;++t;}return out;}
bool rowFeasible(int i,const array<int,4>& use){
  int amount=0,mask=0,k=0;
  array<int,15> c{};
  for(int m:pairs)if(m>>i&1){int q=use[k++];c[seen(i,m)]+=q;amount+=q;}
  for(int m=1;m<=31;++m)if((m>>i&1)&&pop(m)>=3){c[seen(i,m)]+=cnt[m];amount+=cnt[m];}
  if(amount<3*xs[i])return false;
  uint64_t key=(uint64_t)xs[i]<<60;
  for(int m=0;m<15;++m)if(c[m]){mask|=seenCoverage[m];key|=(uint64_t)c[m]<<(4*m);}
  if(mask!=63)return false;
  auto it=knownRows.find(key);if(it!=knownRows.end())return it->second;
  vector<int> pool;for(int m=0;m<15;++m)for(int r=0;r<c[m];++r)pool.push_back(m);
  ++rowProbes; bool good=shared(0,amount-3*xs[i],0,0,pool);
  if(knownRows.size()<2'000'000)knownRows.emplace(key,good);
  return good;
}
struct Row {
  int i; array<int,4> mask{},min{},max{};
  vector<array<int,4>> options;
};
void mkOptions(Row& r,int pos,array<int,4>& c){
  if(pos==4){
    for(auto x:r.options){bool dom=true;for(int j=0;j<4;++j)dom&=(x[j]<=c[j]);if(dom)return;}
    if(rowFeasible(r.i,c))r.options.push_back(c);
    return;
  }
  for(int k=r.min[pos];k<=r.max[pos];++k){c[pos]=k;mkOptions(r,pos+1,c);}
}
bool match(int pos,const vector<Row>& rows,array<int,32>& left){
  if(pos==(int)rows.size()){++orientationNodes;return true;}
  const auto& r=rows[pos];
  for(auto x:r.options){
    bool ok=true;for(int i=0;i<4;++i)ok&=(x[i]<=left[r.mask[i]]);if(!ok)continue;
    for(int i=0;i<4;++i)left[r.mask[i]]-=x[i];
    if(match(pos+1,rows,left))return true;
    for(int i=0;i<4;++i)left[r.mask[i]]+=x[i];
  }
  return false;
}
bool witnesses(){
  vector<Row> rows;
  for(int i=0;i<5;++i)if(xs[i]){
    Row r{};r.i=i; int j=0;
    for(int p:pairs)if(p>>i&1){r.mask[j]=p;r.max[j]=cnt[p];int other=__builtin_ctz((unsigned)(p^(1<<i)));r.min[j]=xs[other]?0:cnt[p];++j;}
    if(!rowFeasible(i,r.max))return false;
    rows.push_back(r);
  }
  for(Row& r:rows){array<int,4> c{};mkOptions(r,0,c);if(r.options.empty())return false;}
  stable_sort(rows.begin(),rows.end(),[](const Row& a,const Row& b){return a.options.size()<b.options.size();});
  auto left=cnt;
  return match(0,rows,left);
}
void check() {
  ++pass0;
  array<int,32> f=cnt;
  for(int i=0;i<5;++i)for(int d=1;d<32;++d)if(d>>i&1)f[d]+=f[d^(1<<i)];
  for(int i=0;i<5;++i) {
    int a=N-5-f[31^(1<<i)];
    if(a>N-12||a<4*xs[i])return;
    if(a<4){
      for(int d=1;d<32;++d)if((d>>i&1)&&pop(d)<=3&&cnt[d])return;
    }
    for(int j=0;j<5;++j)if(j!=i){
      int b=f[31^(1<<j)]-f[31^(1<<j)^(1<<i)];
      if(b>=3||b==0)continue;
      for(int d=1;d<32;++d)if((d>>i&1)&&!(d>>j&1)&&pop(d)<=3&&cnt[d])return;
    }
  }
  for(int t:triples)for(int i=0;i<5;++i)if(t>>i&1){
    if(f[t]-f[t^(1<<i)]==1)return;
  }
  ++pass1;
  if(!witnesses()) return;
  ++pass2;
  for(int m:quads) {hasHigh|=(cnt[m]>0); max4=max(max4,cnt[m]);}
  hasHigh|=(cnt[ALL]>0);
  survivors.insert(xs);
  vector<int> rec; for(int m=1;m<=31;++m)rec.push_back(cnt[m]); fullProfiles.push_back(rec);
}
void distribute(int pos,int spare) {
  int m=extra[pos],base=cnt[m],hi=spare;
  for(int i=0;i<5;++i)if(m>>i&1)hi=min(hi,N-12-currentAnti[i]);
  if(pos==(int)extra.size()-1){if(spare<=hi){cnt[m]=base+spare;check();cnt[m]=base;}return;}
  for(int z=0;z<=hi;++z){
    cnt[m]=base+z;
    for(int i=0;i<5;++i)if(m>>i&1)currentAnti[i]+=z;
    distribute(pos+1,spare-z);
    for(int i=0;i<5;++i)if(m>>i&1)currentAnti[i]-=z;
  }
  cnt[m]=base;
}
void assignPairs(int pos,int spare) {
  if(pos==(int)pairs.size()) {
    int trSpare=spare;
    for(int t:triples) {
      int cur=0;
      for(int c=t;c;c=(c-1)&t) if(c!=t) cur+=cnt[c];
      cnt[t]=max(0,5-cur);
      trSpare-=cnt[t];
    }
    if(trSpare<0) return;
    int totalDef=0, possible=0;
    for(int i=0;i<5;++i) {
      int ai=0, potentialWi=0;
      for(int m:pairs) if(m>>i&1) { ai+=cnt[m]; potentialWi+=cnt[m]; }
      for(int m:triples) if(m>>i&1) { ai+=cnt[m]; potentialWi+=cnt[m]; }
      if(ai+xs[i]>N-12 || (xs[i]&&potentialWi+trSpare<3*xs[i])) return;
      totalDef+=3*xs[i];
    }
    for(int m:pairs) { for(int i=0;i<5;++i) if(xs[i]&&(m>>i&1)){possible+=cnt[m];break;} }
    for(int m:triples) for(int i=0;i<5;++i)if(xs[i]&&(m>>i&1))possible+=cnt[m];
    int active=0;for(int x:xs)active+=(x>0);
    if(possible+active*trSpare<totalDef)return;
    // Reset all higher bins not touched by their mandatory triple minima.
    for(int m:quads)cnt[m]=0;
    cnt[31]=0;
    currentAnti.fill(0);
    for(int m=1;m<=31;++m)for(int i=0;i<5;++i)if(m>>i&1)currentAnti[i]+=cnt[m];
    distribute(0,trSpare);
    return;
  }
  int p=pairs[pos],base=cnt[p];
  for(int k=0;k<=spare;++k){cnt[p]=base+k;assignPairs(pos+1,spare-k);}
  cnt[p]=base;
}
void enumerateX(int i,int lo,int spare) {
  if(i==5){
    int left=spare;
    for(int p:pairs){
      int j=__builtin_ctz((unsigned)p), k=__builtin_ctz((unsigned)(p&(p-1)));
      cnt[p]=max(0,3-xs[j]-xs[k]);left-=cnt[p];
    }
    if(left>=0) assignPairs(0,left);
    return;
  }
  for(int x=lo;x*(5-i)<=spare && 4*x<=N-12;++x){xs[i]=x; cnt[1<<i]=x; enumerateX(i+1,x,spare-x);}
}
int main(int argc,char**argv){
  assert(argc>=2); N=stoi(argv[1]); mode=argc>=3?stoi(argv[2]):2;
  for(int m=0;m<16;++m){int e=0;for(int p=0;p<16;++p)if(pop(p)==2){if((p&m)==p)seenCoverage[m]|=1<<e;++e;}}
  extra=triples; extra.insert(extra.end(),quads.begin(),quads.end()); extra.push_back(ALL);
  enumerateX(0,0,N-5);
  cout<<"n="<<N<<" raw="<<pass0<<" after_degrees="<<pass1<<" survivors="<<pass2<<" has_high="<<hasHigh<<" max_same4_defect="<<max4<<" uncached_rows="<<rowProbes<<"\n";
  for(auto x:survivors) { for(int y:x) cout<<y; cout<<" ";} cout<<"\n";
  if(pass2<=200){for(const auto& p:fullProfiles){for(int m=1;m<=31;++m) if(p[m-1])cout<<m<<":"<<p[m-1]<<" ";cout<<"\n";}}
}

