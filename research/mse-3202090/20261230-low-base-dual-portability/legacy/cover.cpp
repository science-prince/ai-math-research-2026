// c++ -std=c++17 -O3 cover.cpp -o cover && ./cover 3 1000000
// Single-thread, half-open [lo,hi), 3<=lo<hi<=1000000001.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;
bool prime(int n){
  if(n<2)return false;
  for(int d=2;d*d<=n;++d)if(n%d==0)return false;
  return true;
}
struct Test {
  unsigned l;
  vector<unsigned char> image,table;
  Test(unsigned p): l(p),image(p) {
    for(U i=0;i<p;i++)image[(i*i*i+p-i)%p]=1;
    if(p<=750){
      table.resize(p*(p-1));
      for(unsigned a=0;a<p;a++){
        unsigned v=1;
        for(unsigned t=1;t<p;t++){
          v=v*a%p;
          table[a*(p-1)+t-1]=image[(v+p-a)%p];
        }
      }
    }
  }
  bool ok(unsigned q,U m)const{
    unsigned a=q%l;
    // Positive representative of m mod (l-1), always including the l|q case.
    unsigned t=1+(m-1)%(l-1);
    if(!table.empty())return table[a*(l-1)+t-1];
    unsigned v=1,b=a;
    for(;t;t>>=1,b=b*b%l)if(t&1)v=v*b%l;
    return image[(v+l-a)%l];
  }
};
const U L[]={6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800ULL};
const int K=sizeof(L)/sizeof(*L);
vector<Test> tests[K];
bool visit(unsigned q,int s,U m){
  if(s==K){
    printf("UNRESOLVED q=%u m=%llu mod %llu\n",q,(unsigned long long)m,(unsigned long long)L[K-1]);
    return true;
  }
  U step=s?L[s-1]:6;
  for(U e=m;e<=L[s];e+=step){
    bool ok=true;
    for(auto &z:tests[s])if(!z.ok(q,e)){ok=false;break;}
    if(ok && visit(q,s+1,e))return true;
  }
  return false;
}
int main(int argc,char**argv){
  if(argc!=3)return 2;
  long long x=atoll(argv[1]),y=atoll(argv[2]);
  if(x<3||y<=x||y>1000000001LL)return 2;
  unsigned lo=x,hi=y;
  for(int s=0;s<K;s++){
    if(s&&L[s]%L[s-1])return 2;
    for(int l=5;l<=5000;l+=2)
      if(L[s]%(l-1)==0 && (!s || L[s-1]%(l-1)!=0) && prime(l))
        tests[s].emplace_back(l);
  }
  // Segmented sieve for the requested interval.
  vector<bool> composite(hi-lo);
  for(U d=2;d*d<hi;d++)if(prime(d))
    for(U j=max(d*d,((lo+d-1)/d)*d);j<hi;j+=d)composite[j-lo]=true;
  U count=0,bad=0;
  for(unsigned q=lo;q<hi;q++)if(!composite[q-lo]){
    count++;
    if(visit(q,0,5)||(q%8==1&&(visit(q,0,2)||visit(q,0,4))))bad++;
  }
  printf("[%u,%u) odd primes=%llu unresolved=%llu\n",lo,hi,(unsigned long long)count,(unsigned long long)bad);
  return bad?1:0;
}

