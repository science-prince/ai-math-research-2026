#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <climits>
using namespace std;
using U=uint64_t;
constexpr U XM=((1ull<<9)-1)<<27;
constexpr U ALL=(1ull<<12)-1;
int pop(U t){return __builtin_popcountll(t);}int lo(U t){return __builtin_ctzll(t);}
array<array<int,45>,27>P;
U change(U b,int g){U out=0;for(;b;b&=b-1)out|=1ull<<P[g][lo(b)];return out;}
struct C{int f;U b,u;array<U,27>o;U clash;};
vector<C>A;vector<int> best,now;
vector<U> vB;
long long trials;
bool compatible(int i,int j){for(U c:A[j].o)if(pop(A[i].b&c)>=6)return false;return true;}
void search(const vector<int>& L){
 ++trials;
 if(now.size()>best.size())best=now;
 if(now.size()==6)return;
 for(int k=0;k<(int)L.size()&&now.size()+L.size()-k>best.size();k++){
    auto v=L[k];vector<int> out;out.reserve(L.size()-k);
    for(int j=k+1;j<(int)L.size();j++)if(compatible(v,L[j]))out.push_back(L[j]);
    now.push_back(v);search(out);now.pop_back();
    if(best.size()==6)return;
 }
}

int cap,budget;
set<U> seen;
bool solve(vector<int> left,array<U,2> rem,U bad) {
 ++trials; if(trials>cap)return true;
 if(!rem[0]&&!rem[1]){
    if(seen.insert(bad).second){cout<<"pass "<<pop(bad)<<" "<<bad;for(auto i:now)cout<<" "<<A[i].b;cout<<endl;}
    return seen.size()>=40;
 }
 array<int,24> deg{};vector<int> valid;
 for(int i:left){
   const auto& a=A[i];
   if(pop(a.clash|bad)<=budget&&(a.u&rem[a.f])==a.u){
     valid.push_back(i);for(U t=a.u;t;t&=t-1)deg[12*a.f+lo(t)]++;
   }
 }
 int pick=-1,minp=INT_MAX;
 for(int f=0;f<2;f++)for(U t=rem[f];t;t&=t-1){
   int c=12*f+lo(t);
   if(deg[c]<minp){minp=deg[c];pick=c;}
 }
 if(!minp)return false;
 assert(pick>=0);
 vector<int> next;
 for(int i:valid)if(A[i].f==pick/12&&(A[i].u>>(pick%12)&1))next.push_back(i);
 sort(next.begin(),next.end(),[&](int i,int j){
   int p=pop(A[i].clash|bad),q=pop(A[j].clash|bad);
   return p!=q?p<q:i<j;
 });
 for(int i:next){
   const auto& a=A[i];
   auto r=rem;r[a.f]^=a.u;vector<int> out;
   const U b=bad|a.clash;
   for(int j:valid)if((A[j].u&r[A[j].f])==A[j].u&&pop(A[j].clash|b)<=budget&&compatible(i,j))out.push_back(j);
   now.push_back(i);if(solve(out,r,b))return true;now.pop_back();
 }
 return false;
}
int main(int ac,char**av){
 assert(ac==3);
 int maxbud=atoi(av[1]);cap=atoi(av[2]);

 int n;cin>>n;vB.resize(n);
 for(U& b:vB)cin>>b;
 array<U,2> X;for(U & a:X)cin>>a;
 for(auto&p:P)for(int& i:p)cin>>i;
 assert(cin);
 array<U,18>E;for(auto &m:E)cin>>m;assert(cin);
 for(int f=0;f<2;f++){
   U a=X[f];int h=0, stab=1;for(int g=1;g<27;g++)if(change(a,g)==a){if(!h)h=g;stab++;}
   assert(h&&stab==3);
   array<int,45>cy;cy.fill(-1);int nc=0;
   vector<int> Ext;for(int i=0;i<45;i++)if(!(XM>>i&1)){
      Ext.push_back(i);if(cy[i]<0){
        int j=P[h][i],k=P[h][j];assert(i!=j&&i!=k&&j!=k&&P[h][k]==i);cy[i]=cy[j]=cy[k]=nc++;
      }
   }
   assert(nc==12&&Ext.size()==36);
   vector<pair<U,int>> F;for(U b:vB)if(int p=pop(b&a);p>=2)F.emplace_back(b,6-p);
   const int start=A.size();
   array<int,12> deg{};
   for(int d=0;d<36;d++)for(int e=d+1;e<36;e++)for(int h1=e+1;h1<36;h1++)for(int k=h1+1;k<36;k++){
      int i=Ext[d],j=Ext[e],l=Ext[h1],v=Ext[k];U t=(1ull<<cy[i])|(1ull<<cy[j])|(1ull<<cy[l])|(1ull<<cy[v]);
      if(pop(t)<4)continue;
      U u=(1ull<<i)|(1ull<<j)|(1ull<<l)|(1ull<<v);
      if(any_of(F.begin(),F.end(),[&](auto q){return pop(u&q.first)>=q.second;}))continue;
      C c{f,a|u,t,{}};bool ok=true;
      for(int g=0;g<27;g++){U b=change(c.b,g);c.o[g]=b;
         if((change(a,g)==a&&b<c.b)||(g&&pop(c.b&b)>=6)){ok=false;break;}
      }
      if(ok){
        for(U z=t;z;z&=z-1)deg[lo(z)]++;
        for(int t=0;t<18;t++)for(U u:c.o)if(pop(u&E[t])>=6){c.clash|=1ull<<t;break;}
        A.push_back(c);
      }
   }
   cout<<"anchor "<<a<<" orbits "<<A.size()-start<<" deg ";
   for(int d:deg)cout<<d<<" ";cout<<endl;
 }

 for(budget=0;budget<=maxbud;budget++){
   trials=0;now.clear();seen.clear();
   vector<int> L;for(int i=0;i<(int)A.size();i++)if(pop(A[i].clash)<=budget)L.push_back(i);
   solve(L,{ALL,ALL},0);
   cout<<"budget "<<budget<<" compatible "<<L.size()<<" distinct repair masks "<<seen.size()<<" "<<"nodes "<<trials<<endl;
   if(seen.size()>=40)break;
 }
}
