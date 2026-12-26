#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <tuple>
#include <vector>
using namespace std;
constexpr int T=1000000, S=4000000, OUT=5013;
using A=array<int,7>;
using B=array<int,14>;
struct Box{A lo,hi;};
struct E{int to,wrap;};
int chart[36][14][14], order[36][14];
vector<E> es[36][14];
double c6[500001];
int sqrtfloor(int a){if(a<=0)return 0;int b=int(sqrt(a));while((b+1)*(b+1)<=a)++b;while(b*b>a)--b;return b;}
void normalize(Box &b) {
 for(int k=5;k>=0;--k)b.hi[k]=min(b.hi[k+1],b.hi[k]);
 b.lo[0]=max(b.lo[0],sqrtfloor(S-b.hi[1]*b.hi[1]));
 b.lo[1]=max(b.lo[1],sqrtfloor(S-b.hi[0]*b.hi[0]));
 for(int k=1;k<7;++k)b.lo[k]=max(b.lo[k-1],b.lo[k]);
}
int empty(const Box& b){
 for(int k=0;k<7;++k)if(b.hi[k]<b.lo[k])return k;
 if(b.hi[0]*b.hi[0]+b.hi[1]*b.hi[1]<S)return 7;
 return -1;
}
double Q(int a,int b){return double(a*a+b*b-S)/(2*a*b);}
int gate(double q){
 if(q>=1)return 0;
 q=max(0.,q)+1.e-13;
 int k=int(lower_bound(c6,c6+500001,q,greater<double>())-c6)-1;
 return max(0,k);
}
struct Choice{int score=-10*T;vector<int> path;};
using M=array<array<int,14>,14>;
M weights(const Box& b,int q){
 B l,u; for(int i=0;i<14;++i){l[i]=i<7?b.lo[i]:OUT;u[i]=i<7?b.hi[i]:OUT;}
 M w{};
 for(int i=0;i<14;++i)for(auto e:es[q][i]){
   int a=min(i,e.to),j=max(i,e.to);
   w[i][e.to]=gate(max(Q(l[a],u[j]),Q(u[a],u[j])))-T*e.wrap;
 }
 return w;
}
Choice scan(const M&w,int q,bool needPath){
 Choice y;
 for(int si=0;si<14;++si){
  int s=order[q][si]; B d,p;
  d.fill(-10*T);p.fill(-1);d[s]=0;
  for(int j=si+1;j<14;++j){
   int a=order[q][j];
   for(int k=si;k<j;++k){
    int v=order[q][k];
    if(chart[q][v][a]==0 && d[v]+w[v][a]>d[a]){
      d[a]=d[v]+w[v][a];p[a]=v;
    }
   }
   if(p[a]>=0 && chart[q][a][s]==1 && d[a]+w[a][s]>y.score){
     y.score=d[a]+w[a][s];
     if(needPath){y.path={a}; for(int v=p[a];v>=0;v=p[v])y.path.push_back(v);
       reverse(y.path.begin(),y.path.end());}
   }
  }
 }
 return y;
}
Choice general(const M&w,int q){
 B d{},p; p.fill(-1);
 for(int t=0;t<14;++t){
   bool up=false;
   for(int u=0;u<14;++u)for(auto e:es[q][u])if(d[u]+w[u][e.to]>d[e.to]){
     d[e.to]=d[u]+w[u][e.to];p[e.to]=u;up=true;}
   if(!up)return {};
 }
 Choice best;
 for(int i=0;i<14;++i){
    int v=i;
    for(int m=0;m<14 && v>=0;++m)v=p[v];
    if(v<0)continue;
    vector<int> z={v};
    for(int y=p[v]; y>=0 && y!=v; y=p[y]){
      if(z.size()>=14){z.clear();break;} z.push_back(y);
    }
    if(z.empty())continue;
    reverse(z.begin(),z.end());int g=0;
    for(int k=0;k<(int)z.size();++k)g+=w[z[k]][z[(k+1)%z.size()]];
    if(g>best.score)best={g,z};
 }
 return best;
}
using W=vector<array<int,3>>;
struct Group{int score=-10*T;W steps;};
using G=array<array<array<int,14>,14>,7>;
int low(const Box&b,int i){return i<7?b.lo[i]:OUT;}
int hi(const Box&b,int i){return i<7?b.hi[i]:OUT;}
vector<int> partners(const Box&b,int c,int u){
 if(c<u)return {hi(b,u)};
 const int l=low(b,u),h=min(hi(b,c),hi(b,u));
 assert(l<=h);
 return l==h?vector<int>{l}:vector<int>{l,h};
}
int profile(const vector<int>& p,int x){
 int k=500000;for(int c:p)k=min(k,gate(Q(c,x)));return k;
}
int pair_weight(const Box& b,int c,int u,int v){
 auto a=partners(b,c,u),d=partners(b,c,v);
 const int L=low(b,c),U=hi(b,c);assert(L>0);
 int z=min(profile(a,L)+profile(d,L),profile(a,U)+profile(d,U));
 for(const auto* e:{&a,&d})for(int p:*e)for(int s:{p-2000,p+2000})
   if(L<s&&s<U)z=min(z,profile(a,s)+profile(d,s));
 return z;
}
G grouped_weights(const Box&b,int q) {
 G out;
 for(int c=0;c<7;++c){
  for(auto a:es[q][c])for(auto d:es[q][c])
    if(a.to<d.to)out[c][a.to][d.to]=out[c][d.to][a.to]=pair_weight(b,c,a.to,d.to);
 }
 return out;
}
Group grouping(const Box&b,const M&w,int q,bool need){
 G gw=grouped_weights(b,q);
 Group best;
 for(int si=0;si<14;++si){
  int s=order[q][si];B d,p,mid;d.fill(-10*T);p.fill(-1);mid.fill(-1); d[s]=0;
  auto go=[&](int j){return order[q][(j+si)%14];};
  for(int j=1;j<14;++j){
   const int v=go(j);
   for(int i=0;i<j;++i){
    const int u=go(i);
    if(p[u]<0 && i!=0)continue;
    if(chart[q][u][v]>=0){
      const int z=d[u]+w[u][v]+T*chart[q][u][v];
      if(z>d[v]){d[v]=z;p[v]=u;mid[v]=-1;}
    }
    for(int k=i+1;k<j;++k){
      int c=go(k);
      if(c>=7||chart[q][u][c]<0||chart[q][c][v]<0)continue;
      const int z=d[u]+gw[c][u][v];
      if(z>d[v]){d[v]=z;p[v]=u;mid[v]=c;}
    }
   }
   if(chart[q][v][s]>=0 && p[v]>=0 && d[v]+w[v][s]+T*chart[q][v][s]-T>best.score){
    best.score=d[v]+w[v][s]+T*chart[q][v][s]-T;
    if(need){best.steps={{{v,-1,s}}};
      for(int x=v;p[x]>=0;x=p[x])best.steps.push_back({p[x],mid[x],x});
      reverse(best.steps.begin(),best.steps.end());}
   }
  }
 }
 return best;
}
struct Stat{int n=0,leaf=0,radial=0,unresolved=0,multiple=0,minimum=10*T,maxDepth=0;};
void writeArr(const A&a){cout<<"[";for(int i=0;i<7;++i)cout<<(i?",":"")<<a[i];cout<<"]";}
int eval(Box b,int q){
 normalize(b);
 if(empty(b)>=0)return 10*T;
 auto w=weights(b,q);auto p=scan(w,q,false);return p.score>0?p.score:grouping(b,w,q,false).score;
}
void recur(Box b,int q,Stat &s,int cap,int depth){
 normalize(b);
 if(int j=empty(b);j>=0){++s.radial;cout<<"["<<j<<"]";return;}
 if(++s.n>cap||depth>200){++s.unresolved;cout<<"[-3,";writeArr(b.lo);cout<<",";writeArr(b.hi);cout<<"]";return;}
 s.maxDepth=max(s.maxDepth,depth);
 auto w=weights(b,q);Choice c=scan(w,q,true);
 if(c.score<=0){auto g=general(w,q);if(g.score>0){c=g;++s.multiple;}}
 if(c.score>0){
  ++s.leaf;s.minimum=min(s.minimum,c.score);cout<<"[-1,"<<c.path[0];
  for(int i=0;i<(int)c.path.size();++i){int a=c.path[i],z=c.path[(i+1)%c.path.size()];
    cout<<","<<z<<","<<w[a][z]+T*chart[q][a][z];}
  cout<<"]";
  return;
 }
 Group better=grouping(b,w,q,true);
 if(better.score>0){
  int margin=0;
  ++s.leaf;++s.multiple;
  cout<<"[-4";
  for(auto step:better.steps){
    int a=step[0],c=step[1],z=step[2];
    if(c<0){int v=w[a][z]+T*chart[q][a][z];cout<<",["<<a<<","<<z<<","<<v<<"]";
      margin+=v-T*chart[q][a][z];}
    else{int v=pair_weight(b,c,a,z);cout<<",["<<a<<","<<c<<","<<z<<","<<v<<"]";
      margin+=v-T*(chart[q][a][c]+chart[q][c][z]);}
  }
  assert(margin==better.score);
  s.minimum=min(s.minimum,margin);cout<<"]";return;
 }
 tuple<int,int,int> best(-1,-10*T,-10*T);int ax=-1,cut=0;Box L{},R{};
 for(int i=0;i<7;++i){
   if(b.hi[i]-b.lo[i]<2)continue;
   int k=(b.lo[i]+b.hi[i])/2;Box l=b,r=b;l.hi[i]=k;r.lo[i]=k;
   const int u=eval(l,q),v=eval(r,q);
   auto f=tuple(int(u>0)+int(v>0),min(u,v),max(u,v));
   if(f>best){best=f;ax=i;cut=k;L=l;R=r;}
 }
 if(ax<0){++s.unresolved;cout<<"[-3,";writeArr(b.lo);cout<<",";writeArr(b.hi);cout<<","<<c.score<<"]";return;}
 cout<<"[-2,"<<ax<<","<<cut<<",";recur(L,q,s,cap,depth+1);cout<<",";recur(R,q,s,cap,depth+1);cout<<"]";
}
int main(int argc,char**argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int band=argc>1?atoi(argv[1]):0, cap=argc>2?atoi(argv[2]):1800, only=argc>3?atoi(argv[3]):-1;
 for(int k=0;k<=500000;++k){double x=3.141592653589794*k/1000000.;
   double z=x*x;c6[k]=1+z*(-.5+z*(1./24-z/720));}
 for(int q=0;q<36;++q){
   for(auto& a:chart[q])fill(a,a+14,-1);
   for(int v=0;v<2;++v){
    int n;cin>>n;vector<int> z(n);
    for(int& a:z)cin>>a;
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){assert(chart[q][z[i]][z[j]]!=1);
      chart[q][z[i]][z[j]]=0;chart[q][z[j]][z[i]]=1;}
   }
   B incoming{};
   for(int i=0;i<14;++i)for(int j=0;j<14;++j)if(chart[q][i][j]>=0){
     es[q][i].push_back({j,chart[q][i][j]});incoming[j]+=chart[q][i][j]==0;}
   for(int i=0;i<14;++i){
     int p=0;while(p<14&&incoming[p]!=0)++p;assert(p<14);
     order[q][i]=p;incoming[p]=-1;
     for(auto e:es[q][p])if(!e.wrap)--incoming[e.to];
   }
 }
 for(int ix=0;ix<6;++ix)for(int q=0;q<36;++q){
   if(only>=0&&ix*36+q!=only)continue;
   Box b{A{ix<3?1000:1200,ix%3==0?1414:ix%3==1?1550:1700,2193,2635,2828,3113,band==1?3785:3740},
         A{ix<3?1200:1420,ix%3==0?1550:ix%3==1?1700:1850,band==1?3031:3034,band==1?3090:3107,
            band==1?3183:3195,band==1?3183:3195,band==0?3785:3793}};
   if(argc==18){assert(only>=0);for(int j=0;j<7;++j){b.lo[j]=atoi(argv[4+j]);b.hi[j]=atoi(argv[11+j]);}}
   Stat s;
   cout<<"{\"key\":["<<ix<<","<<q<<"],\"tree\":";
   recur(b,q,s,cap,0);
   cout<<",\"stat\":["<<s.n<<","<<s.leaf<<","<<s.radial<<","<<s.unresolved<<","<<s.multiple<<","<<s.minimum<<","<<s.maxDepth<<"]}\n";
   cout.flush();
 }
}
