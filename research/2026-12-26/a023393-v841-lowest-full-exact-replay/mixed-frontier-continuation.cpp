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
#include <memory>
#include <unordered_set>
#include <sstream>
using Key=uint32_t;
struct Bans {
  shared_ptr<const Bans> previous;
  unordered_set<Key> closed;
};
bool inherited(const shared_ptr<const Bans>& p,Key k){
  for(auto q=p;q;q=q->previous)if(q->closed.count(k))return true;
  return false;
}
struct TraceStats {
 Angular a;
 uint64_t reused=0;
 unordered_set<Key> fresh;
};
bool search(OrderState const &s, Bounds const &g,TraceStats &c,Key key,
            shared_ptr<const Bans> const &parents){
 if(s.n==14){++c.a.complete;c.a.witness=s.o;return true;}
 constexpr int priority[]={5,4,3,2,1,0};
 const int p=priority[s.n-8];
 for(int pos=1;pos<=s.n;++pos){
  Key k=(key<<4)|static_cast<Key>(pos);
  if(c.fresh.count(k)||inherited(parents,k)){++c.reused;continue;}
  if(c.a.tried>=uint64_t(c.a.cap)){c.a.tooMany=true;return true;}
  ++c.a.tried;
  OrderState x;
  if(!try_insert(s,pos,p,g,x)){++c.a.rejected;c.fresh.insert(k);continue;}
  if(search(x,g,c,k,parents))return true;
 }
 c.fresh.insert(key);
 return false;
}
struct Work {
 RBox b;
 Bounds parent;
 bool hasParent=false;
 shared_ptr<const Bans> bans;
};
Bounds weights(Work const &p, RBox const &x,GateMemo &memo){
 auto g=edge_bounds(x,memo,false);
 if(p.hasParent)for(int i=0;i<14;++i)for(int j=0;j<14;++j)
  g.w[i][j]=max(g.w[i][j],p.parent.w[i][j]);
 return g;
}
bool witness_dead(RBox raw, Work const &old,array<int,14> const &order,GateMemo &memo){
 if(!tighten(raw))return true;
 auto g=weights(old,raw,memo);
 int d[14][14];
 for(int i=0;i<14;++i)for(int j=0;j<14;++j)
  d[i][j]=i==j?0:g.w[order[i]][order[j]]-(j<i?T:0);
 for(int k=0;k<14;++k){
  for(int i=0;i<14;++i)for(int j=0;j<14;++j)
   d[i][j]=max(d[i][j],d[i][k]+d[k][j]);
  for(int i=0;i<14;++i)if(d[i][i]>0)return true;
 }
 return false;
}
void printBox(ostream &o,int a,int b,char f,RBox const& x,int split,TraceStats const& st){
 o<<a<<' '<<b<<' '<<f<<' '<<x.path<<' '<<split<<' '<<st.a.tried<<' '<<st.a.rejected<<' '<<st.reused;
 for(int i=0;i<7;++i)o<<' '<<x.l[i]<<' '<<x.h[i];
 if(f=='U'&&st.a.complete)for(int v:st.a.witness)o<<' '<<v;
 o<<'\n';
}
int main(int argc,char** argv){
 if(argc!=6)throw runtime_error("Usage: old_ledger new_ledger first_band_start max_boxes order_budget");
 ifstream old(argv[1]);ofstream out(argv[2]);if(!old||!out)throw runtime_error("bad ledger");
 const int selected=stoi(argv[3]), maxBoxes=stoi(argv[4]),budget=stoi(argv[5]);
 assert(220<=maxBoxes&&maxBoxes<=8000&&1600<=budget&&budget<=60000);
 vector<Work> todo;string s;int bandEnd=0;
 while(getline(old,s)){
  istringstream x(s);int a,b,v;char k;uint64_t path,tries,rejs;
  x>>a>>b>>k>>path>>v>>tries>>rejs;
  if(a!=selected||!(k=='U'||k=='N'))continue;
  Work c{};c.b.path=path;
  uint64_t j=path;while(j>>=1)++c.b.depth;
  for(int j=0;j<7;++j)x>>c.b.l[j]>>c.b.h[j];
  assert(bool(x) && path>=1 && c.b.l[6]>=a && c.b.h[6]<=b);
  todo.push_back(c);bandEnd=b;
 }
 if(todo.empty())throw runtime_error("no exact frontier in selected band");
 const auto seeds=todo.size();
 GateMemo memo;
 uint64_t visited=0,closed=0,empty=0,splits=0,residual=0,newTry=0,reused=0,rejects=0,angleCaps=0,rotations=0;
 while(!todo.empty()){
  Work w=move(todo.back());todo.pop_back();RBox z=w.b;
  ++visited;TraceStats t;
  if(visited>uint64_t(maxBoxes)){++residual;printBox(out,selected,bandEnd,'N',w.b,0,t);continue;}
  if(!tighten(z)){++empty;printBox(out,selected,bandEnd,'E',w.b,0,t);continue;}
  auto G=weights(w,z,memo);
  OrderState o;t.a.cap=budget;
  const bool possible=initial(o,G)&&search(o,G,t,1,w.bans);
  newTry+=t.a.tried;rejects+=t.a.rejected;reused+=t.reused;angleCaps+=t.a.tooMany;
  if(!possible){++closed;printBox(out,selected,bandEnd,'C',w.b,0,t);continue;}
  int idx=-1,best=-1,cut=0;
  for(int j=0;j<7;++j){
   const int width=z.h[j]-z.l[j];if(width<2)continue;
   const int c=(z.h[j]+z.l[j])/2;
   int q=0;
   if(!t.a.tooMany){
    RBox a=w.b,b=w.b;a.h[j]=c;b.l[j]=c;
    q=witness_dead(a,w,t.a.witness,memo)+witness_dead(b,w,t.a.witness,memo);
   }
   if(q*2000+width>best){idx=j;cut=c;best=q*2000+width;}
  }
  if(idx<0||w.b.depth>=30){++residual;printBox(out,selected,bandEnd,'U',w.b,0,t);continue;}
  assert(w.b.l[idx]<cut&&cut<w.b.h[idx]);
  const int encoded=idx*10000+cut;
  printBox(out,selected,bandEnd,'S',w.b,encoded,t);++splits;
  rotations+=!t.a.tooMany;
  auto ban=make_shared<Bans>();
  ban->previous=w.bans;ban->closed=move(t.fresh);
  Work a=w,b=w;
  a.b.h[idx]=cut;b.b.l[idx]=cut;
  a.b.path*=2;b.b.path=b.b.path*2+1;++a.b.depth;++b.b.depth;
  a.parent=b.parent=G;a.hasParent=b.hasParent=true;
  a.bans=b.bans=ban;
  todo.push_back(move(b));todo.push_back(move(a));
 }
 cout<<"V840 "<<selected<<' '<<bandEnd<<" seeds "<<seeds<<" visited "<<visited
     <<" split "<<splits<<" closed "<<closed<<" empty "<<empty<<" residual "<<residual
     <<" newAngular "<<newTry<<" reused "<<reused<<" rejected "<<rejects
     <<" angleCaps "<<angleCaps<<" survivorGuided "<<rotations<<" exactCorners "<<memo.exactChecks<<endl;
}

