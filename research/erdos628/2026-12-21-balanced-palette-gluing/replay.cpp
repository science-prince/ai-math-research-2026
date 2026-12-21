#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=7;
using P=array<int,N>;
vector<P> ps;
void enum_parts(P &p,int i,int m) {
  if(i==N){ps.push_back(p);return;}
  for(int c=0;c<=m+1;++c){p[i]=c;enum_parts(p,i+1,max(m,c));}
}
bool valid(const P &p,const P &q) {
  unsigned present=0;
  for(int i=0;i<N;++i){present|=1u<<i;}
  unsigned lmask[N]={},rmask[N]={};
  for(int i=0;i<N;++i){
    lmask[p[i]]|=1u<<i;
    rmask[q[i]]|=1u<<i;
  }
  auto branch=[&](unsigned mask, bool left){
    unsigned seen=0;
    for(int i=0;i<N;++i)if(mask&(1u<<i)) seen|=1u<<(left?q[i]:p[i]);
    return bool(seen&(seen-1));
  };
  // Independently look for a legal sequence of star contractions and, where
  // useful, a one-edge split. State: remaining edge groups and budgets.
  bool memo[128][3][3]={};
  auto search=[&](auto self,unsigned u,int l,int r)->bool{
    if(memo[u][l][r])return false;
    bool any=false;
    for(int j=0;j<N;++j){
      unsigned x=u&lmask[j],y=u&rmask[j];
      if(branch(x,true)){any=true;if(r&&self(self,u&~x,l,r-1))return true;}
      if(branch(y,false)){any=true;if(l&&self(self,u&~y,l-1,r))return true;}
    }
    if(!any)return true;
    // Remove a two-edge star by a split only if it is an isolated component
    // of the remaining incidence graph; both opposite labels are then safe.
    for(int j=0;j<N;++j)for(int side=0;side<2;++side){
      if(side?!r:!l)continue;
      unsigned x=u&(side?rmask[j]:lmask[j]);
      unsigned seen=0;bool isolated=true;
      for(int i=0;i<N;++i)if(x&(1u<<i)){
        int c=side?p[i]:q[i];seen|=1u<<c;
        unsigned opposite=u&(side?lmask[c]:rmask[c]);
        if(opposite&~x){isolated=false;break;}
      }
      if(isolated&&__builtin_popcount(seen)==2&&
         self(self,u&~x,l-!side,r-side))return true;
    }
    memo[u][l][r]=true;return false;
  };
  return search(search,present,2,2);
}
int main(){
  P p{};enum_parts(p,1,0); long long n=0;
  for(auto &x:ps)for(auto &y:ps){assert(valid(x,y));++n;}
  cout<<ps.size()<<" partitions, "<<n<<" ordered pairs, all fit fresh-color budgets (2,2)\n";
}
