/* Enumerate exact worst expected packing losses for one-way 6+7 cut reversals. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
constexpr int A=6,B=7,L=6;
using Edges=std::array<std::array<int,2>,L>;
using Row=std::array<int,A>;
constexpr Edges LEAVES[]={
  {{{0,1},{1,2},{2,3},{3,4},{4,5},{5,0}}},
  {{{0,1},{1,2},{2,0},{3,4},{4,5},{5,3}}},
  {{{0,1},{1,2},{2,0},{0,3},{3,4},{4,0}}},
};
struct Study{
  Edges E;int W[1<<B]{};
  explicit Study(Edges e):E(e){
    int deg[B]{};
    for(auto x:E){deg[x[0]]++;deg[x[1]]++;}
    for(int k=0;k<(1<<B);k++)
      for(int i=0;i<B;i++)if(k>>i&1)W[k]+=6-deg[i];
  }
  int lossMax(const Row& r) const {
    int val=0, c[B]{};
    for(int i=0;i<A;i++){
      for(int j=0;j<i;j++)val+=std::max(W[r[i]&~r[j]],W[r[j]&~r[i]]);
      for(int j=0;j<B;j++)if(r[i]>>j&1)c[j]|=1<<i;
    }
    for(auto e:E)val+=5*std::max(__builtin_popcount(unsigned(c[e[0]]&~c[e[1]])),
                                __builtin_popcount(unsigned(c[e[1]]&~c[e[0]])));
    return val;
  }
};
struct Stat{
  uint64_t count=0;int top=-1;Row ex{};
  void add(int q,Row r){count++;if(q>top){top=q;ex=r;}}
};
Study S0(LEAVES[0]),S1(LEAVES[1]),S2(LEAVES[2]);
Study S[]={S0,S1,S2};
Stat Q[3][13]{}, ME[3][7][4]{};
std::vector<int> masks;
void boundedD2(Row& r,int i,int start,int k,std::array<int,B> cc){
  if(i==A){
    for(int j=0;j<3;j++)Q[j][k].add(S[j].lossMax(r),r);
    return;
  }
  for(int j=start;j<(int)masks.size();j++){
    int m=masks[j];bool can=true;
    auto cur=cc;
    for(int b=0;b<B;b++)if(m>>b&1&&++cur[b]>2){can=false;break;}
    if(can){r[i]=m;boundedD2(r,i+1,j,k+__builtin_popcount(unsigned(m)),cur);}
  }
}
void addExtras(Row& a,int s,int n,int start,int tot){
  if(!n){for(int j=0;j<3;j++)ME[j][s][tot].add(S[j].lossMax(a),a);return;}
  for(int e=start;e<A*B;e++){
    int i=e/B,j=e%B,bit=1<<j;
    if(a[i]&bit)continue;
    a[i]|=bit;addExtras(a,s,n-1,e+1,tot);a[i]^=bit;
  }
}
void show(const char *k,int j,int s,int n,Stat st){
  std::cout<<k<<" type "<<j<<" s "<<s<<" n "<<n<<" cases "<<st.count<<" max30 "<<st.top<<" row_masks";
  for(int m:st.ex)std::cout<<" "<<m;
  std::cout<<"\n";
}
int main(){
  for(int m=0;m<(1<<B);m++)if(__builtin_popcount(unsigned(m))<=2)masks.push_back(m);
  Row a{};
  boundedD2(a,0,0,0,{});
  for(int mask=0;mask<(1<<B);mask++){
    int k=0;a.fill(0);
    for(int j=0;j<B;j++)if(mask>>j&1){
      if(k==A){k++;break;}
      a[k++]=1<<j;
    }
    if(k>A)continue;
    for(int r=0;r<=3;r++)addExtras(a,k,r,0,r);
  }
  for(int j=0;j<3;j++){
    for(int n=0;n<=12;n++)show("deg2",j,0,n,Q[j][n]);
    for(int s=3;s<=6;s++)for(int n=0;n<=3;n++)show("matching+extra",j,s,n,ME[j][s][n]);
  }
}
