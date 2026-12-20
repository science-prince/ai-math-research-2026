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
array<array<int,32>,5> directed{};
array<int,5> xs{};
int N, mode;
long long pass0, pass1, pass2, orientationNodes;
set<array<int,5>> survivors;
vector<vector<int>> fullProfiles;
array<array<int,32>,5> emask;
vector<int> extra;
int hasHigh;
bool group3(int remaining, int need, const vector<int>& pool) {
  if(!remaining) return true;
  int a=__builtin_ctz((unsigned)remaining);
  int rem=remaining&(remaining-1);
  for(int left=rem;left;left&=left-1){
    int b=__builtin_ctz((unsigned)left);
    for(int right=left&(left-1);right;right&=right-1){
      int c=__builtin_ctz((unsigned)right);
      if(((pool[a]|pool[b]|pool[c])&need)!=need) continue;
      if(group3(rem^(1<<b)^(1<<c),need,pool)) return true;
    }
  }
  return false;
}
bool assignShared(int j,int budget,int shared,int covered,const vector<int>& pool) {
  if(!budget) return group3(((1<<pool.size())-1)^shared,63^covered,pool);
  for(int k=j;k+budget<=(int)pool.size();++k)
    if(assignShared(k+1,budget-1,shared|(1<<k),covered|pool[k],pool)) return true;
  return false;
}
bool localWitness(int i) {
  if(xs[i]==0) return true;
  vector<int> pool;
  for(int m=1;m<=31;++m) if((m>>i&1) && pop(m)>=2) {
    int multiplicity=(pop(m)==2 ? directed[i][m] : cnt[m]);
    for(int k=0;k<multiplicity;++k) pool.push_back(emask[i][m]);
  }
  if((int)pool.size()<3*xs[i]) return false;
  for(int e=0;e<6;++e) if(none_of(pool.begin(),pool.end(),[&](int s){return (s>>e)&1;})) return false;
  return mode>=2 ? assignShared(0,(int)pool.size()-3*xs[i],0,0,pool) : true;
}
bool route(int pos, const vector<int>& uncertain) {
  if(pos==(int)uncertain.size()) {
    ++orientationNodes;
    for(int i=0;i<5;++i) if(!localWitness(i)) return false;
    return true;
  }
  int m=uncertain[pos], i=__builtin_ctz((unsigned)m), j=__builtin_ctz((unsigned)(m&(m-1)));
  for(int c=0;c<=cnt[m];++c) {
    directed[i][m]=c; directed[j][m]=cnt[m]-c;
    if(route(pos+1,uncertain)) return true;
  }
  return false;
}
bool witnesses() {
  vector<int> uncertain;
  for(int m:pairs) {
    int i=__builtin_ctz((unsigned)m), j=__builtin_ctz((unsigned)(m&(m-1)));
    if(xs[i] && xs[j] && cnt[m]) uncertain.push_back(m);
    else {directed[i][m]=xs[i]>0?cnt[m]:0; directed[j][m]=xs[j]>0?cnt[m]:0;}
  }
  return route(0,uncertain);
}
void check() {
  ++pass0;
  for(int i=0;i<5;++i) {
    int ai=0, low=0;
    for(int m=1;m<=31;++m) if(m>>i&1) {
      ai+=cnt[m];
      if(pop(m)<=3) low+=cnt[m];
    }
    if(ai>N-12) return; // all anchor vertices lie on a triangle
    if(low && ai<4) return;
    if(xs[i] && ai<4*xs[i]) return;
    for(int j=0;j<5;++j) if(i!=j) {
      int aij=0, lowij=0;
      for(int m=1;m<=31;++m) if((m>>i&1)&&!(m>>j&1)) {
        aij+=cnt[m]; if(pop(m)<=3) lowij+=cnt[m];
      }
      if(lowij && aij<3) return; // paragraph 'swap keeping one anchor'
    }
  }
  for(int t:triples) {
    for(int i=0;i<5;++i) if(t>>i&1) {
      int d=0;
      for(int m=t;m;m=(m-1)&t) if(m>>i&1) d+=cnt[m];
      if(d==1) return; // swap keeping both other anchors
    }
  }
  ++pass1;
  if(!witnesses()) return;
  ++pass2;
  for(int m:quads) hasHigh|=(cnt[m]>0);
  hasHigh|=(cnt[ALL]>0);
  survivors.insert(xs);
  vector<int> rec; for(int m=1;m<=31;++m)rec.push_back(cnt[m]); fullProfiles.push_back(rec);
}
void distribute(int pos,int spare) {
  if(pos==(int)extra.size()-1) {cnt[extra[pos]]=spare;check();return;}
  int m=extra[pos], base=cnt[m];
  for(int z=0; z<=spare; ++z) {cnt[m]=base+z;distribute(pos+1,spare-z);}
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
  for(int i=0;i<5;++i){
    int e=0;
    for(int p:pairs) if(!(p>>i&1)){
      for(int m=1;m<=31;++m) if((m>>i&1)&&!(m&p)) emask[i][m]|=1<<e;
      ++e;
    }
  }
  extra=triples; extra.insert(extra.end(),quads.begin(),quads.end()); extra.push_back(ALL);
  enumerateX(0,0,N-5);
  cout<<"n="<<N<<" raw="<<pass0<<" after_degrees="<<pass1<<" survivors="<<pass2<<" has_high="<<hasHigh<<" tested_orientations="<<orientationNodes<<"\n";
  for(auto x:survivors) { for(int y:x) cout<<y; cout<<" ";} cout<<"\n";
  if(pass2<=200){for(const auto& p:fullProfiles){for(int m=1;m<=31;++m) if(p[m-1])cout<<m<<":"<<p[m-1]<<" ";cout<<"\n";}}
}

