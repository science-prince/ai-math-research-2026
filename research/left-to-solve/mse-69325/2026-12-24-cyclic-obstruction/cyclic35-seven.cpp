#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using std::array;using std::vector;
using W=uint16_t;
constexpr int q=7,C=5,G=7;
using row=array<W,G>;
static W diff[128][128];
static unsigned long long probes,nodes;
static vector<row> A[C];static int take[C];
static bool uniqueIntra(const row &r) {
 W used=0;
 for(int g=0;g<G;g++) for(int x=0;x<q;x++) if(r[g]>>x&1)
   for(int y=x+1;y<q;y++) if(r[g]>>y&1){
     W b=1<<std::min(y-x,q-y+x); if(used&b)return false;used|=b;
   }
 return true;
}
static bool canonical(const row &r){
 for(int u=2;u<q;u++){
  row s{};
  for(int g=0;g<G;g++) for(int x=0;x<q;x++) if(r[g]>>x&1)s[g]|=1<<(u*x%q);
  if(s<r)return false;
 }
 return true;
}
static void gen(int c,row p){
 int norm=-1;
 if(c==0){
  for(int i=0;i<G;i++)if(p[i]&&(norm<0||p[i]<p[norm]))norm=i;
  assert(norm>=0);--p[norm];
 }
 vector<int> x;for(int i=0;i<G;i++)for(int k=0;k<p[i];k++)x.push_back(i);
 int ini=(c==0);
 assert(x.size()==(size_t)(q-ini));assert(std::is_sorted(x.begin(),x.end()));
 do{
  row r{};if(ini)r[norm]=1;
  for(int i=ini;i<q;i++)r[x[i-ini]]|=1<<i;
  if(uniqueIntra(r) && (!ini||canonical(r)))A[c].push_back(r);
 }while(std::next_permutation(x.begin(),x.end()));
}
static bool compatible(const row &a,const row &b){
 ++probes; W seen=1;
 for(int g=0;g<G;g++){
  W v=diff[a[g]][b[g]];
  if(v==1023 || (v&seen))return false;
  seen|=v;
 }
 return true;
}
static bool dfs(int mask,array<vector<int>,C> const &domains){
 ++nodes;
 if(!mask)return true;
 int i=-1; for(int c=0;c<C;c++) if(mask>>c&1) if(i<0||domains[c].size()<domains[i].size())i=c;
 int rest=mask^(1<<i);
 for(int x:domains[i]){
  array<vector<int>,C> next;
  bool ok=true;
  for(int c=0;c<C;c++)if(rest>>c&1){
   next[c].reserve(domains[c].size());
   for(int y:domains[c])if(compatible(A[i][x],A[c][y]))next[c].push_back(y);
   if(next[c].empty()){ok=false;break;}
  }
  if(ok){take[i]=x;if(dfs(rest,next))return true;}
 }
 return false;
}
int main(){
 for(int a=0;a<128;a++)for(int b=0;b<128;b++){
  W s=0;
  for(int x=0;x<q;x++)if(a>>x&1)for(int y=0;y<q;y++)if(b>>y&1){
   W f=1<<((q+y-x)%q);
   if(s&f) {s=1023;break;}
   s|=f;
  }
  diff[a][b]=s;
 }
 int id=0;
 while(true){
  array<row,C> p{};
  for(auto &r:p)for(auto &x:r)if(!(std::cin>>x))return 0;
  ++id; nodes=probes=0;
  array<vector<int>,C> d;
  for(int i=0;i<C;i++){
   A[i].clear();gen(i,p[i]);for(int x=0;x<(int)A[i].size();x++)d[i].push_back(x);
  }
  std::cout<<"template "<<id<<" domains";for(auto &v:A)std::cout<<" "<<v.size();
  std::cout<<std::endl;
  if(dfs((1<<C)-1,d)){
   std::cout<<"FOUND "<<id<<"\n";
   for(int g=0;g<G;g++){

    for(int c=0;c<C;c++)for(int x=0;x<q;x++)if(A[c][take[c]][g]>>x&1)std::cout<<c*q+x<<" ";
    std::cout<<"\n";
   }return 0;
  }
  std::cout<<"none, nodes "<<nodes<<" probes "<<probes<<std::endl;
 }
}
