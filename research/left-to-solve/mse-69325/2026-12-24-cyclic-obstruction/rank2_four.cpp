#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using std::array;using std::vector;
constexpr int Q=9,G=8,C=4,FULL=(1<<Q)-1;
using Masks=array<int,G>;
using Profile=array<Masks,C>;
static constexpr array<Masks,2> shapes={Masks{0,0,3,5,6,9,10,12},Masks{0,1,2,4,7,9,10,12}};
static int tr[1<<Q][Q], labels[C][G],chosen[C];
static Masks shape;
static vector<int> masks[Q+1];
static vector<Masks> dom[C];
static unsigned long long nodes,checks,matrices,trials,successes;
int plus(int x,int y){return (x%3+y%3)%3+3*((x/3+y/3)%3);}
int phase(int s,int x){
 int a=x%3,b=x/3;
 return (s==0?a:s==1?b:s==2?a+b:a+2*b)%3;
}
void fill(int i,int g,int left,int used,array<int,C> seen,const Masks&p,Masks&v,int anchor){
 if(g==G){
  assert(left==0 && seen[0]==7 && seen[1]==7 && seen[2]==7 && seen[3]==7);
  dom[i].push_back(v);return;
 }
 for(int a:masks[p[g]]){
  if((a&left)!=a||(g==anchor&&!(a&1)))continue;
  int u=used;bool ok=true;
  for(int d : {1,3,4,5}){
   int n=std::popcount(unsigned(a&tr[a][d]));
   if(n>1||(n&&(u>>d&1))){ok=false;break;}
   if(n)u|=1<<d;
  }
  if(!ok)continue;
  auto next=seen;
  for(int s=0;s<C&&ok;s++)if(shape[g]>>s&1)
   for(int x=0;x<Q;x++)if(a>>x&1){
    int b=1<<((phase(s,x)+3-labels[s][g])%3);
    if(next[s]&b){ok=false;break;}next[s]|=b;
   }
  if(!ok)continue;
  v[g]=a;fill(i,g+1,left^a,u,next,p,v,anchor);
 }
}
bool compatible(const Masks&a,const Masks&b){
 ++checks;
 for(int d=0;d<Q;d++){
  int n=0;
  for(int g=0;g<G;g++)if(a[g]&&b[g]){
   n+=std::popcount(unsigned(a[g]&tr[b[g]][d]));
   if(n>1)return false;
  }
 }
 return true;
}
bool hunt(int rest,const array<vector<int>,C>&v){
 ++nodes;
 if(rest==0)return true;
 int a=-1;
 for(int j=C-1;j>=0;j--)if((rest>>j&1)&&(a<0||v[j].size()<v[a].size()))a=j;
 int here=rest^(1<<a);
 for(int x:v[a]){
  array<vector<int>,C>w;
  bool ok=true;chosen[a]=x;
  for(int j=C-1;j>=0;j--)if(here>>j&1){
   w[j].reserve(v[j].size());
   for(int y:v[j])if(compatible(dom[a][x],dom[j][y]))w[j].push_back(y);
   if(w[j].empty()){ok=false;break;}
  }
  if(ok&&hunt(here,w))return true;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=2||(argv[1][0]!='1'&&argv[1][0]!='2')||argv[1][1])return 2;
 shape=shapes[argv[1][0]-'1'];
 for(int m=0;m<=FULL;m++){
  masks[std::popcount(unsigned(m))].push_back(m);
  for(int t=0;t<Q;t++)for(int x=0;x<Q;x++)
   if(m>>x&1)tr[m][t]|=1<<plus(x,t);
 }
 for(;;){
  Profile p{};
  for(auto&r:p)for(int&x:r)if(!(std::cin>>x))goto done;
  ++matrices;
  for(int t=0;t<16;t++){
   for(int s=0;s<C;s++){
    int r0=0, v[]={0,1+(t>>s&1),2-(t>>s&1)};
    for(int g=0;g<G;g++)if(shape[g]>>s&1)labels[s][g]=v[r0++];
    assert(r0==3);
   }
   array<vector<int>,C>v;
   for(int c=0;c<C;c++){
    dom[c].clear();Masks cur{};int a=-1;
    for(int g=G-1;g>=0;g--)if(p[c][g]&&(a<0||p[c][g]<p[c][a]))a=g;
    assert(a>=0);
    fill(c,0,FULL,0,{},p[c],cur,a);
    for(int i=0;i<(int)dom[c].size();i++)v[c].push_back(i);
   }
   ++trials;
   if(!hunt(15,v))continue;
   ++successes;
   std::cout<<"FOUND shape "<<argv[1]<<" matrix "<<matrices<<" short type "<<t<<"\n";
   for(int g=0;g<G;g++){
    for(int c=0;c<C;c++){
     if(shape[g]>>c&1)std::cout<<36+c*3+labels[c][g]<<" ";
     for(int x=0;x<Q;x++)if(dom[c][chosen[c]][g]>>x&1)std::cout<<c*Q+x<<" ";
    }
    std::cout<<"\n";
   }
   return 0;
  }
 }
 done:
 std::cout<<"shape "<<argv[1]<<" matrices "<<matrices<<" trials "<<trials<<" nodes "<<nodes
          <<" checks "<<checks<<" successes "<<successes<<"\n";
}
