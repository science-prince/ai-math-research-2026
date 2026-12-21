#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U XM=((1ull<<9)-1)<<27;
constexpr U ALL=(1ull<<12)-1;
int pop(U t){return __builtin_popcountll(t);}int lo(U t){return __builtin_ctzll(t);}
array<array<int,45>,27>P;
U change(U b,int g){U out=0;for(;b;b&=b-1)out|=1ull<<P[g][lo(b)];return out;}
struct C{int f;U b,u;array<U,27>o;};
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
int main(){
 int n;cin>>n;vB.resize(n);
 for(U& b:vB)cin>>b;
 array<U,2> X;for(U & a:X)cin>>a;
 for(auto&p:P)for(int& i:p)cin>>i;
 assert(cin);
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
        A.push_back(c);
      }
   }
   cout<<"anchor "<<a<<" orbits "<<A.size()-start<<" deg ";
   for(int d:deg)cout<<d<<" ";cout<<endl;
 }
 vector<int> L;for(int i=0;i<(int)A.size();i++)L.push_back(i);search(L);
 cout<<"max "<<best.size()<<" nodes "<<trials<<'\n';
 for(int j:best)cout<<"add "<<A[j].f<<" "<<A[j].b<<'\n';
}
