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
    uint64_t key=(((((uint64_t)a)<<13)|A)<<26)|(((uint64_t)b<<13)|B);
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
int floor_sqrt(int x){
 if(x<=0)return 0;
 int a=(int)sqrt((double)x);
 while((a+1)*(a+1)<=x)++a;
 while(a*a>x)--a;
 return a;
}
struct RBox {
  array<int,7> l,h;
  uint64_t path=1;
  int depth=0;
};
struct Bounds {
  int w[14][14]{};
};
struct OrderState {
  array<int,14> o{};
  int d[14][14]{};
  int n=0;
};
struct Angular {
  uint64_t tried=0, rejected=0, complete=0;
  int cap=0;
  array<int,14> witness{};
  bool tooMany=false;
};
bool tighten(RBox &b){
 for(int j=5;j>=0;--j)b.h[j]=min(b.h[j],b.h[j+1]);
 for(int i=0;i<2;++i)b.l[i]=max(b.l[i],floor_sqrt(SEP-b.h[1-i]*b.h[1-i]));
 for(int j=1;j<7;++j)b.l[j]=max(b.l[j],b.l[j-1]);
 for(int i=0;i<7;++i)if(b.h[i]<b.l[i])return false;
 return b.h[0]*b.h[0]+b.h[1]*b.h[1]>=SEP;
}
Bounds edge_bounds(RBox const &b,GateMemo &memo,bool virt){
 Bounds g;
 const int v=b.h[6], j=(v*v-SEP+v-1)/v;
 assert(v>=3330 && v<=3500 && j<=2358 && j>1414);
 for(int i=0;i<14;++i)for(int k=i+1;k<14;++k){
  int li=i<7?b.l[i]:5013,hi=i<7?b.h[i]:5013;
  int lk=k<7?b.l[k]:5013,hk=k<7?b.h[k]:5013;
  int w=memo.bound(li,hi,lk,hk);
  if(virt && k<7){
    // q preserves the original angles only for the seven inner rays.
    // It never replaces either physical radius in an exterior cross-edge.
    auto s=[&](int t,int a,int z)->pair<int,int>{
      if(t>=2)return {v,v}; // actual r2 >= 2.358 >= j
      if(a>=j)return {v,v};
      if(z<j || (j==2358 && z<=j))return {a,z}; // theorem gives r0,r1 < 2.358
      return {a,v};
    };
    auto [a,A]=s(i,li,hi);auto [c,C]=s(k,lk,hk);
    w=max(w,memo.bound(a,A,c,C));
  }
  g.w[i][k]=g.w[k][i]=w;
 }
 return g;
}
bool initial(OrderState &x,Bounds const &g){
 x.n=8;x.o={7,6,8,9,10,11,12,13};
 for(int i=0;i<x.n;++i)for(int j=0;j<x.n;++j)
  x.d[i][j]=i==j?0:g.w[x.o[i]][x.o[j]]-(j<i?T:0);
 for(int k=0;k<x.n;++k){
   for(int i=0;i<x.n;++i)for(int j=0;j<x.n;++j)
     x.d[i][j]=max(x.d[i][j],x.d[i][k]+x.d[k][j]);
   for(int i=0;i<x.n;++i)if(x.d[i][i]>0)return false;
 }
 return true;
}
bool try_insert(OrderState const &x,int loc,int b,Bounds const &g,OrderState &z){
 int A[14],B[14],f[14],h[14];
 for(int i=0;i<x.n;++i){
  const int v=g.w[b][x.o[i]];
  f[i]=v-(i>=loc?T:0);
  h[i]=v-(i<loc?T:0);
 }
 for(int i=0;i<x.n;++i){
  A[i]=B[i]=-100*T;
  for(int j=0;j<x.n;++j){
   A[i]=max(A[i],x.d[i][j]+f[j]);
   B[i]=max(B[i],h[j]+x.d[j][i]);
  }
  if(A[i]+B[i]>0)return false;
 }
 z.n=x.n+1;z.o[loc]=b;z.d[loc][loc]=0;
 for(int i=0;i<x.n;++i){
   int p=i+(i>=loc);z.o[p]=x.o[i];z.d[p][loc]=A[i];z.d[loc][p]=B[i];
   for(int j=0;j<x.n;++j)z.d[p][j+(j>=loc)]=max(x.d[i][j],A[i]+B[j]);
 }
 return true;
}
bool can_fit(OrderState const &s,Bounds const &g,Angular &c){
 if(s.n==14){++c.complete;c.witness=s.o;return true;}
 constexpr int priority[]={5,4,3,2,1,0};
 const int p=priority[s.n-8];
 for(int pos=1;pos<=s.n;++pos){
  if(c.tried>=uint64_t(c.cap)){c.tooMany=true;return true;}
  ++c.tried;
  OrderState x;
  if(!try_insert(s,pos,p,g,x)){++c.rejected;continue;}
  if(can_fit(x,g,c))return true;
 }
 return false;
}
char angular(RBox const &b,int lim,GateMemo &mem,Angular &out,bool virt){
 auto G=edge_bounds(b,mem,virt);OrderState x;
 if(!initial(x,G))return 'C';
 out.cap=lim;
 if(!can_fit(x,G,out))return 'C';
 return out.tooMany?'B':'W';
}
void emit(ostream &o,RBox const &b,char flag,int val,int start,int end,Angular const &c){
 o<<start<<' '<<end<<' '<<flag<<' '<<b.path<<' '<<val<<' '<<c.tried<<' '<<c.rejected;
 for(int j=0;j<7;++j)o<<' '<<b.l[j]<<' '<<b.h[j];
 if(flag=='W'||flag=='U')for(int x:c.witness)o<<' '<<x;
 o<<'\n';
}
int main(int argc,char** argv){
 if(argc!=5)throw runtime_error("usage: mixed_out maxBox maxOrders VIRT");
 ofstream file(argv[1]);if(!file)throw runtime_error("no output");
 const int maxBoxes=stoi(argv[2]),maxAngles=stoi(argv[3]);const bool virt=stoi(argv[4])!=0;
 assert(1<=maxBoxes&&maxBoxes<=30000);
 GateMemo mem;
 for(int a:{3330,3360,3400,3440,3470}){
  const int b=a==3330?3360:a==3360?3400:a==3400?3440:a==3440?3470:3500;
  RBox root{{1000,1414,2358,2586,2828,3113,a},{2358,2358,b,b,b,b,b},1,0};
  vector<RBox> work{root};
  uint64_t visited=0,closed=0,splits=0,residual=0,empty=0,tried=0,rejected=0,orderCaps=0;
  while(!work.empty()){
   const RBox raw=work.back();work.pop_back();RBox z=raw;
   ++visited;Angular c;
   if(!tighten(z)){++empty;emit(file,raw,'E',0,a,b,c);continue;}
   char result=angular(z,maxAngles,mem,c,virt);
   tried+=c.tried;rejected+=c.rejected;orderCaps+=result=='B';
   if(result=='C'){++closed;emit(file,raw,'C',0,a,b,c);continue;}
   int i=0;
   for(int j=1;j<7;++j)if(z.h[j]-z.l[j]>z.h[i]-z.l[i])i=j;
   if(visited>=uint64_t(maxBoxes)||raw.depth>=30||z.h[i]-z.l[i]<2){
    ++residual;emit(file,raw,'U',result,a,b,c);
    for(auto q:work){++residual;emit(file,q,'N',0,a,b,Angular{});}
    break;
   }
   const int t=(z.h[i]+z.l[i])/2;assert(raw.l[i]<t&&t<raw.h[i]);
   RBox L=raw,R=raw;L.h[i]=t;R.l[i]=t;
   L.path=2*raw.path;R.path=2*raw.path+1;++L.depth;++R.depth;
   ++splits;emit(file,raw,'S',i*10000+t,a,b,c);
   work.push_back(R);work.push_back(L);
  }
  cout<<"BAND "<<a<<' '<<b<<" virt "<<virt<<" visited "<<visited<<" splits "<<splits
      <<" exactOrderClosed "<<closed<<" empty "<<empty<<" residual "<<residual
      <<" angularAttempts "<<tried<<" rejected "<<rejected<<" orderCaps "<<orderCaps
      <<" cornerChecks "<<mem.exactChecks<<" cache "<<mem.memo.size()<<endl;
 }
}

