/* Positive proof of near-regular exceptional transfer.  Enumerates only
   inverse repair paths from the eleven non-full order-13 regular classes. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=__uint128_t;
using V=uint64_t;
constexpr int N=13,M=78,T=286;
const U ALL=(U(1)<<M)-1;
int eid[N][N];
struct Triangle{int a,b,c;U m,cy,rev;};
std::array<Triangle,T> tt;
std::array<std::vector<int>,M> per;
struct Path{int a,b,c;U ab,bc;};
std::vector<Path> possible;
U bits(const std::string& z){
  assert(z.size()==M);U v=0;
  for(int i=0;i<M;i++){assert(z[i]=='0'||z[i]=='1');if(z[i]=='1')v|=U(1)<<i;}
  return v;
}
bool arc(U m,int a,int b,U pos){return bool(m&pos)==(a<b);}
bool tr(U m,int t){
  auto p=tt[t];U z=m&p.m;
  return z!=p.cy&&z!=p.rev;
}
int pc(U z){return __builtin_popcountll((V)z)+__builtin_popcountll((V)(z>>64));}
void init(){
  int i=0;for(int a=0;a<N;a++)for(int b=a+1;b<N;b++,i++)eid[a][b]=eid[b][a]=i;
  int t=0;
  for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++,t++){
    int i=eid[a][b],j=eid[a][c],k=eid[b][c];
    U x=U(1)<<i,y=U(1)<<j,z=U(1)<<k;
    tt[t]={a,b,c,x|y|z,x|z,y};for(int q:{i,j,k})per[q].push_back(t);
  }
  for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(a!=b){
    U ab=U(1)<<eid[a][b];
    possible.push_back({a,b,-1,ab,0});
    for(int c=0;c<N;c++)if(c!=a&&c!=b)possible.push_back({a,b,c,ab,U(1)<<eid[b][c]});
  }
}
std::vector<U> flips(U b,int minlen){
  std::vector<U> all;
  for(auto p:possible)if(arc(b,p.a,p.b,p.ab)&&(p.c<0||arc(b,p.b,p.c,p.bc))){
    U f=p.ab|p.bc,m=b^f;int a=p.a,c=p.c<0?p.b:p.c;
    for(auto q:possible)if(q.a!=c&&(q.c<0?q.b:q.c)!=a&&
       arc(m,q.a,q.b,q.ab)&&(q.c<0||arc(m,q.b,q.c,q.bc))){
      U v=f^q.ab^q.bc;
      if(pc(v)>=minlen)all.push_back(v);
    }
  }
  std::sort(all.begin(),all.end());all.erase(std::unique(all.begin(),all.end()),all.end());
  return all;
}
std::vector<int> avail(U m,U left){
  std::vector<int> a;
  // At most 18--24 edges for the local repair. Loop over all 286
  // possible triples and test inclusion by a single wide mask operation.
  for(int j=0;j<T;j++)if((left&tt[j].m)==tt[j].m&&tr(m,j))a.push_back(j);
  return a;
}
bool addSmall(const std::vector<int>& a,int need,U used,std::vector<int>& P,unsigned i=0){
  if(!need)return true;
  for(;i<a.size();i++)if(!(used&tt[a[i]].m)){
    P.push_back(a[i]);if(addSmall(a,need-1,used|tt[a[i]].m,P,i+1))return true;P.pop_back();
  }
  return false;
}
struct Trial{std::vector<int>p;int kind;};
Trial fix(U m,const std::vector<int>& base){
  std::vector<int>P;
  U left=ALL;for(int t:base)if(tr(m,t)){
    P.push_back(t);left^=tt[t].m;
  }
  if(P.size()>=22)return{P,0};
  int missing=22-P.size();
  if(addSmall(avail(m,left),missing,0,P))return{P,1};
  int k=P.size();
  for(int i=0;i<k;i++){
    std::vector<int> q=P;q.erase(q.begin()+i);
    if(addSmall(avail(m,left|tt[P[i]].m),missing+1,0,q))return{q,2};
  }
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
    std::vector<int> q=P;q.erase(q.begin()+j);q.erase(q.begin()+i);
    if(addSmall(avail(m,left|tt[P[i]].m|tt[P[j]].m),missing+2,0,q))return{q,3};
  }
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int l=j+1;l<k;l++){
    std::vector<int> q=P;q.erase(q.begin()+l);q.erase(q.begin()+j);q.erase(q.begin()+i);
    if(addSmall(avail(m,left|tt[P[i]].m|tt[P[j]].m|tt[P[l]].m),missing+3,0,q))return{q,4};
  }
  return{{},5};
}
int main(){
  init();
  long id;int k;std::string s;
  V total=0,fail=0;
  while(std::cin>>id>>k>>s){
    assert(k==24||k==25);
    auto m0=bits(s);std::vector<int>P(k);U used=0;
    for(auto& v:P){assert(std::cin>>v);assert(tr(m0,v)&&!(tt[v].m&used));used|=tt[v].m;}
    auto cases=flips(m0,k-21);
    std::array<V,6> counts{};
    for(U f:cases){
      U m=m0^f;auto z=fix(m,P);counts[z.kind]++;
      if(z.kind){
        std::cout<<(z.kind==5?"UNRESOLVED ":"REPAIR ")<<id<<" "<<std::hex<<(V)(f>>64)<<" "<<(V)f<<std::dec<<" "<<z.kind;
        if(z.kind!=5){
          assert(z.p.size()==22);U E=0;
          for(int v:z.p){assert(tr(m,v)&&!(tt[v].m&E));E|=tt[v].m;std::cout<<" "<<v;}
        }
        std::cout<<"\n";
      }
    }
    std::cout<<"BASE "<<id<<" "<<k<<" "<<cases.size();
    for(auto c:counts)std::cout<<" "<<c;
    std::cout<<std::endl;
    total+=cases.size();fail+=counts[5];
  }
  std::cout<<"FINAL "<<total<<" unresolved "<<fail<<std::endl;
  return fail?4:0;
}
