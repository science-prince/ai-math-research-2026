#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <limits>
#include <vector>
#include <set>

using Vec = std::array<int64_t,8>;
constexpr int FULL=(1<<25)-1;
static int64_t narrowing(__int128 x) {
  if (x > std::numeric_limits<int64_t>::max() || x < -std::numeric_limits<int64_t>::max())
    std::abort();
  return static_cast<int64_t>(x);
}
struct B {
  std::array<Vec,8> rows{};
  uint8_t piv=0;
  bool reduce(Vec& v) const {
    for (int j=0;j<8;j++) if (v[j]) {
      if (!(piv&(1<<j))) return false; // Earlier nonzero coordinates cannot be skipped.
      auto vj=v[j],rj=rows[j][j]; int64_t d=std::gcd(vj,rj);
      for (int k=j;k<8;k++) v[k]=narrowing((__int128)v[k]*(rj/d)-(__int128)rows[j][k]*(vj/d));
      int64_t g=0; for (auto z:v) g=std::gcd(g,z);
      if(g!=0 && g!=1) for(auto& z:v) z/=g;
    }
    for(auto z:v) if(z!=0) return false;
    return true;
  }
  // Returns the rank newly added. 0 for an identity.
  int add(Vec v) {
    if (reduce(v)) return 0;
    int j=0; while(v[j]==0) ++j;
    auto d=v[j]>0 ? 0 : -1;
    int64_t g=0; for(auto z:v) g=std::gcd(g,z);
    if(d<0) g=-g;
    if(g!=1) for(auto& z:v) z/=g;
    assert(!(piv&(1<<j)));
    rows[j]=v; piv|=1<<j; return 1;
  }
  bool vanish(Vec v) const { return reduce(v); }
};
Vec sum[25];
int deps[25],remheight[25],L;
Vec subs(int a,int b) {
  Vec r{}; for(int j=0;j<8;j++) r[j]=sum[a][j]-sum[b][j]; return r;
}
Vec ap(int a,int b,int c) {
  Vec r{}; for(int j=0;j<8;j++) r[j]=sum[a][j]-2*sum[b][j]+sum[c][j]; return r;
}
bool emit=false;
long long visits[26]{},leaves=0,identities=0,hits=0,rel=0,split=0,mono=0,apcount=0;
std::vector<int> anchors;
bool sign_forbidden(const B& b) {
  for (int i=0;i<8;i++) if(b.piv&(1<<i)) {
    bool neg=false;
    for(auto z:b.rows[i]) if(z<0) {neg=true; break;}
    if(!neg) return true; 
  }
  return false;
}
bool bad_complete(const B& b) {
  // A gap cannot vanish.
  for(int j=0;j<8;j++){
    Vec v{};v[j]=1;
    if(b.vanish(v)) {mono++;return true;}
  }
  for (int i=0;i<(int)anchors.size();i++) for(int j=i+1;j<(int)anchors.size();j++) {
    if(b.vanish(subs(anchors[i],anchors[j]))) {identities++;return true;}
  }
  for(int i=0;i<(int)anchors.size();i++) for(int j=i+1;j<(int)anchors.size();j++)
    for(int k=j+1;k<(int)anchors.size();k++)
      if (b.vanish(ap(anchors[i],anchors[j],anchors[k])))
        for(int l=k+1;l<(int)anchors.size();l++) 
          if (b.vanish(ap(anchors[j],anchors[k],anchors[l]))) {apcount++;return true;}
  return false;
}
void dfs(int seen,int d,const B& b,bool root_sym=true) {
  ++visits[d];
  if(seen==FULL) {
    if(bad_complete(b)) return;
    ++leaves;
    if(emit){ 
      std::cout << "LEAF " << d << " rank=" << __builtin_popcount((unsigned)b.piv) << " :";
      for(auto a:anchors) std::cout << ' ' << a;
      std::cout << " |";
      for(int j=0;j<8;j++) if(b.piv&(1<<j)){
        for(auto z:b.rows[j])std::cout << ' ' << z;
        std::cout << ';';
      }
      std::cout << "\n";
    }
    return;
  }
  if(d==L) return;
  int can=0,h=0;
  for(unsigned left=FULL^seen;left;left&=left-1) {
    int k=__builtin_ctz(left);
    h=std::max(h,remheight[k]);
    if((deps[k]&seen)==deps[k]) can|=1<<k;
  }
  if(d+h>L) return;
  int must=0;
  for(unsigned left=can;left;left&=left-1) {
    int k=__builtin_ctz(left);
    if(d+remheight[k]==L) must|=1<<k;
  }
  for(int take=can;take;take=(take-1)&can) {
    if((must&take)!=must) continue;
    if(d==1 && take==(1<<5) && root_sym) continue;  // transposition
    B c=b;
    int f=__builtin_ctz((unsigned)take);
    bool ok=true;
    int rank=0;
    for(unsigned left=take&(take-1);left;left&=left-1){
      int k=__builtin_ctz(left);
      rank+=c.add(subs(k,f));
    }
    if(rank && sign_forbidden(c)) {rel++;continue;}
    for(auto a:anchors) if(c.vanish(subs(a,f))) {ok=false;split++;break;}
    if(!ok) continue;
    // Prune forbidden AP4 among classes already committed early.
    if(rank){
      for(int i=0;i<(int)anchors.size() && ok;i++) for(int j=i+1;j<(int)anchors.size() && ok;j++)
        for(int k=j+1;k<(int)anchors.size();k++)
          if(c.vanish(ap(anchors[i],anchors[j],anchors[k])) && c.vanish(ap(anchors[j],anchors[k],f))) {ok=false;apcount++;break;}
    }
    if(!ok) continue;
    anchors.push_back(f);
    dfs(seen|take,d+1,c,root_sym);
    anchors.pop_back();
  }
}
int main(int argc,char**argv){
  emit=argc>2;
  L=argc>1?atoi(argv[1]):13; if (L<9 || L>16) return 1;
  for(int a=0;a<5;a++) for(int b=0;b<5;b++){
    int i=5*a+b;
    if(a>0) deps[i]|=1<<(i-5);
    if(b>0) deps[i]|=1<<(i-1);
    remheight[i]=9-a-b;
    for(int j=0;j<a;j++) sum[i][j]=1;
    for(int j=0;j<b;j++) sum[i][4+j]=1;
  }
  dfs(0,0,B{});
  std::cout<<"nonpruned leaves: "<<leaves<<" conflict "<<identities<<" monotone "<<mono<<" ap4 "<<apcount<<" signs "<<rel<<" rank-split "<<split<<"\n";
  std::cout<<"nodes:"; for(int j=0;j<=L;j++) std::cout<<' '<<visits[j]; std::cout<<'\n';
}
