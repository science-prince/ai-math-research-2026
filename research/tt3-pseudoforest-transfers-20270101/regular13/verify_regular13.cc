/* Independent literal check and canonical classification of 13-vertex regular tournaments.
   Not a search; the joined (root,out,in) canonical code is invariant and injective
   on rooted classes. The least code over all roots is complete. */
#include <algorithm>
#include <array>
#include <cassert>
#include <compare>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
constexpr int N=13,K=6,M=78,T=286;
using A=std::array<int,K>;
using T3=std::array<int,3>;
using U=uint64_t;
int oe[K][K],ee[N][N];
int rep[1<<15];
std::array<unsigned char,K> inverse_rel[1<<15];
std::vector<A> aut[1<<15];
std::vector<T3> tri;
int smallArc(int s,int a,int b){
  bool f=(s>>oe[a][b])&1;
  return a<b?f:!f;
}
void init(){
  int pos=0;
  for(int a=0;a<K;a++)for(int b=a+1;b<K;b++)oe[a][b]=oe[b][a]=pos++;
  for(int a=0,k=0;a<N;a++)for(int b=a+1;b<N;b++)ee[a][b]=ee[b][a]=k++;
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++)tri.push_back({a,b,c});
  std::fill(rep,rep+(1<<15),-1);
  int num=0,maxa=0;
  for(int r=0;r<(1<<15);r++)if(rep[r]<0){
    A p={0,1,2,3,4,5};num++;
    do{
      int s=0;
      for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)s|=smallArc(r,p[i],p[j])<<oe[i][j];
      if(rep[s]<0){
        rep[s]=r;
        for(int i=0;i<K;i++)inverse_rel[s][p[i]]=i;
      }else assert(rep[s]==r);
      if(s==r)aut[r].push_back(p);
    }while(std::next_permutation(p.begin(),p.end()));
    maxa=std::max(maxa,(int)aut[r].size());
  }
  assert(num==56);std::cout<<"T6 types "<<num<<" max_auto "<<maxa<<std::endl;
}
struct Key{
  uint32_t pair;
  U cross;
  auto operator<=>(const Key&)const=default;
};
using Adj=std::array<unsigned,N>;
int arcs(const Adj& e,const A& p){
  int s=0;
  for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)s|=((e[p[i]]>>p[j])&1u)<<oe[i][j];
  return s;
}
Key canon(const Adj& e){
  Key best{UINT32_MAX,UINT64_MAX};
  for(int v=0;v<N;v++){
    A O,I;int a=0,b=0;
    for(int u=0;u<N;u++)if(u!=v){
      if(e[v]>>u&1u)O[a++]=u;else I[b++]=u;
    }
    assert(a==K&&b==K);
    int so=arcs(e,O),si=arcs(e,I);
    int ro=rep[so],ri=rep[si];
    uint32_t pref=uint32_t(ro<<15)|uint32_t(ri);
    if(pref>best.pair)continue;
    A X,Y;
    for(int j=0;j<K;j++){X[j]=O[inverse_rel[so][j]];Y[j]=I[inverse_rel[si][j]];}
    U zmin=UINT64_MAX;
    for(const A& po:aut[ro])for(const A& pi:aut[ri]){
      U z=0;
      for(int i=0;i<K;i++)for(int j=0;j<K;j++)z=(z<<1)|((e[X[po[i]]]>>Y[pi[j]])&1u);
      zmin=std::min(zmin,z);
    }
    best=std::min(best,Key{pref,zmin});
  }
  return best;
}
Adj parse(const std::string& s){
  Adj e{};
  assert(s.size()==M);
  for(int a=0,i=0;a<N;a++)for(int b=a+1;b<N;b++,i++){
    assert(s[i]=='0'||s[i]=='1');
    if(s[i]=='1')e[a]|=1u<<b;else e[b]|=1u<<a;
  }
  for(auto n:e)assert(__builtin_popcount(n)==6);
  return e;
}
bool trans(const Adj& e,int t){
  unsigned W=0;for(int v:tri[t])W|=1u<<v;
  for(int v:tri[t])if(__builtin_popcount(e[v]&W)==2)return true;
  return false;
}
int main(int argc,char**argv){
  if(argc!=3)return 2;
  U max=std::strtoull(argv[2],nullptr,10);
  init();
  Adj car{};for(int v=0;v<N;v++)for(int k=1;k<=K;k++)car[v]|=1u<<((v+k)%N);
  auto ck=canon(car);
  for(int s=0;s<T;s++)if(trans(car,s)){
    int odd=0;auto [a,b,c]=tri[s];
    for(auto [x,y]:{std::pair{a,b},std::pair{a,c},std::pair{b,c}}){
      int d=y-x;if(!(car[x]>>y&1u))d=N-d;
      assert(d<=K);odd+=d%2;
    }
    assert(odd%2==0);
  }
  assert((N*(1+3+5))%2==1);
  std::ifstream wf(argv[1],std::ios::binary);assert(wf.good());
  std::vector<Key> C;C.reserve(max);
  unsigned char record[54];
  std::string s;U p=0,full=0,carousel=0,other25=0,other24=0,no25=0,tt=0;
  while(p<max&&std::cin>>s){
    Adj e=parse(s);
    auto k=canon(e);C.push_back(k);
    assert(wf.read(reinterpret_cast<char*>(record),sizeof(record)));
    int mark=record[0];assert(mark>=0&&mark<=4&&record[1]==0);
    if(k==ck){assert(mark==2);carousel++;}
    else assert(mark!=2);
    if(mark==1)full++;
    if(mark==3){other25++;std::cout<<"noncarousel_lower_only "<<p<<std::endl;}
    if(mark==4){other24++;std::cout<<"lower24 "<<p<<std::endl;}
    if(mark==0){no25++;std::cout<<"unverified "<<p<<std::endl;}
    int z=mark==0?0:mark==1?26:mark==4?24:25;
    tt+=z;U E0=0,E1=0;
    for(int j=0;j<(mark?26:0);j++){
      int t=record[2+2*j]+256*record[3+2*j];assert(t>=0&&t<T);
      assert(trans(e,t)==(j<z));
      auto [a,b,c]=tri[t];
      for(int x:{ee[a][b],ee[a][c],ee[b][c]}){
        if(x<64){U mask=U(1)<<x;assert(!(E0&mask));E0|=mask;}
        else{U mask=U(1)<<(x-64);assert(!(E1&mask));E1|=mask;}
      }
    }
    if(mark)assert(E0==UINT64_MAX&&E1==(U(1)<<(M-64))-1);
    p++;
    if(p%100000==0)std::cout<<"verified "<<p<<" full "<<full<<" carousel "<<carousel<<" lower25 "<<other25<<std::endl;
  }
  assert(wf.peek()==EOF&&p==max);
  std::sort(C.begin(),C.end());
  assert(std::adjacent_find(C.begin(),C.end())==C.end());
  std::cout<<"final entries "<<p<<" distinct "<<C.size()<<" full "<<full<<" car "<<carousel
           <<" lower25 "<<other25<<" lower24 "<<other24<<" unresolved "<<no25<<" literal_triangles "<<tt<<std::endl;
  return no25?4:0;
}
