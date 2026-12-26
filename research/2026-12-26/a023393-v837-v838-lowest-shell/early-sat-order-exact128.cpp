#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <vector>
#include <unordered_map>
using I=__int128_t;
using namespace std;
constexpr int T=1000000, SEP=4000000;
using A=array<int,3>;
struct Box { A l,h; int depth=0; uint64_t path=1; };
struct Mat { int w[7][7]{}; };
struct Stats { uint64_t nodes=0, splits=0, orderEmpty=0, closed=0, residual=0, orderProbes=0, positive=0; };
struct GateMemo {
  static constexpr int64_t S=1000000000000000LL;
  unordered_map<uint64_t,int> memo;
  uint64_t exactChecks=0;
  static I up(I x,I d){return (x+d-1)/d;}
  static I coeff(int k){
    const I x=I(k)*3141592654LL;
    const I low2=x*x/S, high2=up(x*x,S);
    const I low4=low2*low2/S, high4=up(high2*high2,S);
    const I high6=up(high4*high2,S);
    return S-up(high2,2)+low4/24-up(high6,720);
  }
  int bound(int a,int A,int b,int B){
    if(a>b || (a==b && A>B)) {swap(a,b);swap(A,B);}
    uint64_t key=(((((uint64_t)a)<<12)|A)<<24)|(((uint64_t)b<<12)|B);
    auto it=memo.find(key); if(it!=memo.end())return it->second;
    long double q=-1.e100L;
    for(int u:{a,A})for(int v:{b,B})
      q=max(q,(long double)(u*u+v*v-SEP)/(2.L*u*v));
    if(q>=1){memo.emplace(key,0);return 0;}
    int k=(int)floorl(acosl(max(0.L,q))*T/acosl(-1.L));
    for(;k>0;--k){
      I c=coeff(k); bool ok=true;
      for(int u:{a,A})for(int v:{b,B}){
        ++exactChecks;
        if(I(u*u+v*v-SEP)*S>I(2LL*u*v)*c)ok=false;
      }
      if(ok)break;
    }
    memo.emplace(key,k);return k;
  }
};
using Order=array<int,7>;
vector<Order> all_orders(int low){
 vector<vector<int>> o(1);
 o[0].push_back(low);
 o[0].push_back(low-1);
 for(int j=low+1;j<7;++j)o[0].push_back(j);
 for(int x=0;x<low-1;++x){
   vector<vector<int>> z;
   for(auto a:o)for(size_t i=1;i<=a.size();++i){auto b=a;b.insert(b.begin()+i,x);z.push_back(b);}
   o.swap(z);
 }
 assert(o.size()==(low==2?6:30));
 vector<Order> v;for(auto a:o){Order z{};copy(a.begin(),a.end(),z.begin());v.push_back(z);}return v;
}
bool positive_cycle(const Order &p,const Mat &g){
 int d[7][7];
 for(int i=0;i<7;++i)for(int j=0;j<7;++j)
   d[i][j]=i==j?0:g.w[p[i]][p[j]]-(i>j?T:0);
 for(int k=0;k<7;++k){
   for(int i=0;i<7;++i)for(int j=0;j<7;++j)
     d[i][j]=max(d[i][j],d[i][k]+d[k][j]);
   for(int i=0;i<7;++i)if(d[i][i]>0)return true;
 }
 return false;
}
int floor_sqrt(int x){
 if(x<=0)return 0;
 int a=(int)sqrt((double)x);
 while((a+1)*(a+1)<=x)++a;
 while(a*a>x)--a;
 return a;
}
bool norm(Box &b,int low){
 for(int j=low-2;j>=0;--j)b.h[j]=min(b.h[j],b.h[j+1]);
 b.l[0]=max(b.l[0],floor_sqrt(SEP-b.h[1]*b.h[1]));
 b.l[1]=max(b.l[1],floor_sqrt(SEP-b.h[0]*b.h[0]));
 for(int j=1;j<low;++j)b.l[j]=max(b.l[j],b.l[j-1]);
 for(int j=0;j<low;++j)if(b.l[j]>b.h[j])return false;
 return b.h[0]*b.h[0]+b.h[1]*b.h[1]>=SEP;
}
void source_box(ostream& f,const Box& b,int v,int low,char result,int extra){
 f<<v<<' '<<low<<' '<<result<<' '<<b.path<<' '<<extra;
 for(int i=0;i<low;++i)f<<' '<<b.l[i]<<' '<<b.h[i];
 f<<'\n';
}
Stats run(int v,int low,int j,int limit,GateMemo& memo,ostream& f){
 auto orders=all_orders(low);
 Stats st;vector<Box> stack;
 stack.push_back({{1000,1414,1999},{j,j,j},0,1});
 while(!stack.empty()){
    Box orig=stack.back();stack.pop_back(); ++st.nodes;
    Box b=orig;
    if(!norm(b,low)){++st.orderEmpty;source_box(f,orig,v,low,'E',0);continue;}
    Mat g;
    for(int p=0;p<7;++p)for(int q=p+1;q<7;++q){
      int a=p<low?b.l[p]:v,A=p<low?b.h[p]:v;
      int c=q<low?b.l[q]:v,C=q<low?b.h[q]:v;
      g.w[p][q]=g.w[q][p]=memo.bound(a,A,c,C);
    }
    int survive=-1;
    for(int a=0;a<(int)orders.size();++a){
      ++st.orderProbes;
      if(positive_cycle(orders[a],g))++st.positive;
      else {survive=a;break;}
    }
    if(survive<0){++st.closed;source_box(f,orig,v,low,'C',0);continue;}
    int k=0;for(int i=1;i<low;++i)if(b.h[i]-b.l[i]>b.h[k]-b.l[k])k=i;
    if(b.h[k]-b.l[k]<=1 || b.depth>=39 || st.nodes>=uint64_t(limit)){
      ++st.residual;source_box(f,orig,v,low,'U',survive);
      // This certificate does not claim a true packing. Stop the open experiment immediately.
      for(auto q:stack){++st.residual;source_box(f,q,v,low,'U',-1);}
      break;
    }
    int c=(b.h[k]+b.l[k])/2;
    // Partition the *original closed box* with a shared boundary; normalizations are derived bounds only.
    Box a=orig,z=orig; a.h[k]=c;z.l[k]=c;
    assert(orig.l[k]<c&&c<orig.h[k]);
    a.path=2*orig.path;z.path=2*orig.path+1;++a.depth;++z.depth;
    ++st.splits;source_box(f,orig,v,low,'S',k*10000+c);
    stack.push_back(z);stack.push_back(a);
 }
 return st;
}
int main(int argc,char**argv){
 if(argc<3)throw runtime_error("usage: model out V1 [V2...]");
 ofstream f(argv[1]); if(!f)throw runtime_error("ledger not writable");
 GateMemo memo;
 for(int i=2;i<argc;++i){
   const int v=stoi(argv[i]);
   assert(3200<=v&&v<=3500);
   const int j=(v*v-SEP+v-1)/v;
   assert(j<v && j<2586);
   const int out=memo.bound(v,v,v,v);
   assert(6*out>T);
   for(int low:{2,3}){
     if((low==3&&j<=1999)||(low==2&&j<=1414)) continue;
     const auto x=run(v,low,j,50000,memo,f);
     cout<<"V "<<v<<" J "<<j<<" LOW "<<low<<" d "<<out
         <<" nodes "<<x.nodes<<" splits "<<x.splits<<" empty "<<x.orderEmpty
         <<" closed "<<x.closed<<" unresolved "<<x.residual
         <<" probes "<<x.orderProbes<<" positive "<<x.positive
         <<" exactCornerChecks "<<memo.exactChecks<<" memo "<<memo.memo.size()<<flush<<endl;
   }
 }
}

