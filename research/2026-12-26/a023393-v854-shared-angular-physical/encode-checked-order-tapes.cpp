#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int T=1000000;
using Order=array<int,14>;
using Matrix=array<array<int,8>,8>;
struct Track{int d=0,n=0;array<int,16> path{};};
struct S{uint64_t tests=0,cuts=0,children=0,reuse=0;size_t bytes=0;};
int tag(int i){return min(i,7);}
int edge(const Matrix& W,const Order& o,int a,int b){
 if(a==b)return 0;
 return W[tag(o[a])][tag(o[b])]-(b<a?T:0);
}
optional<vector<int>> witness(const Matrix &W,const Order&o,int n){
 array<Track,14>A{},B{};
 for(int j=0;j<n;++j){A[j].path[0]=j;A[j].n=1;}
 int last=-1;
 for(int k=0;k<n;++k){
  copy_n(A.data(),n,B.data());last=-1;
  for(int i=0;i<n;++i)for(int j=0;j<n;++j){
   const int v=A[i].d+edge(W,o,i,j);
   if(v>B[j].d){
    B[j]=A[i];B[j].d=v;B[j].path[B[j].n++]=j;last=j;
   }
  }
  if(last<0)return {};
  swap(A,B);
 }
 vector<int> p(A[last].path.begin(),A[last].path.begin()+A[last].n);
 while(true){
  int m=15,i=-1,j=-1;
  for(int a=0;a<(int)p.size();++a)for(int b=a+1;b<(int)p.size();++b)
   if(p[a]==p[b]&&b-a<m){i=a;j=b;m=b-a;}
  if(i<0)throw runtime_error("Bellman path did not contain a positive loop");
  int v=0;for(int a=i;a<j;++a)v+=edge(W,o,p[a],p[a+1]);
  if(v>0)return vector<int>(p.begin()+i,p.begin()+j);
  p.erase(p.begin()+i+1,p.begin()+j+1);
 }
}
void numeral(string& t,int i){assert(0<=i&&i<=15);t.push_back(char('A'+i));}
void write_path(string&t,const vector<int>&p){numeral(t,static_cast<int>(p.size()));for(int x:p)numeral(t,x);}
Order insert_at(Order o,int k,int loc,int x){
 for(int i=k;i>loc;--i)o[i]=o[i-1];
 o[loc]=x;return o;
}
bool hit(const Matrix&W,const Order&b,int position,const vector<int>&old){
 int p=position,score=0;
 for(int j:old){
  int q=j+(j>=position);score+=edge(W,b,p,q);p=q;
 }
 return score+edge(W,b,p,position)>0;
}
void build(const Matrix&W,const Order&o,int n,string&t,S&s,bool prefixKnown=false){
 if(!prefixKnown){
  ++s.tests;
  if(auto p=witness(W,o,n)){numeral(t,0);write_path(t,*p);++s.cuts;return;}
 }
 if(n==14)throw runtime_error("unclosed full angular order in exact replay");
 set<vector<int>> cuts;
 array<Order,15> adj{};
 array<bool,15> ok{};
 int label=13-n;
 for(int i=1;i<=n;++i){
   adj[i]=insert_at(o,n,i,label);++s.tests;
   auto p=witness(W,adj[i],n+1);
   if(!p){ok[i]=true;continue;}
   auto q=find(p->begin(),p->end(),i);
   if(q==p->end())throw runtime_error("witness does not contain the just inserted vertex");
   rotate(p->begin(),q,p->end());
   p->erase(p->begin());
   for(int&j:*p){assert(j!=i);j-=j>i;}
   assert(hit(W,adj[i],i,*p));
   cuts.insert(*p);
 }
 vector<vector<int>> compact;
 array<bool,15> covered=ok;
 while(true){
   int remaining=0;for(int i=1;i<=n;++i)if(!covered[i])++remaining;
   if(!remaining)break;
   int best=0;const vector<int>* selected=nullptr;
   for(auto&c:cuts){
    int count=0;
    for(int i=1;i<=n;++i)if(!covered[i]&&hit(W,adj[i],i,c))++count;
    if(count>best||(count==best&&selected&&c.size()<selected->size())){best=count;selected=&c;}
   }
   if(!selected||best==0)throw runtime_error("could not compact the full rejection set");
   compact.push_back(*selected);
   for(int i=1;i<=n;++i)if(!covered[i]&&hit(W,adj[i],i,*selected))covered[i]=true;
 }
 assert(compact.size()<=size_t(n));
 numeral(t,1+static_cast<int>(compact.size()));
 for(auto&u:compact){write_path(t,u);++s.cuts;}
 for(int i=1;i<=n;++i){
  bool cut=false;for(auto&u:compact)cut=cut||hit(W,adj[i],i,u);
  assert(cut!=ok[i]);
  if(!cut){++s.children;build(W,adj[i],n+1,t,s,true);}
 }
}
int main(int argc,char**argv){
 if(argc!=3)throw runtime_error("arguments: gate-file output");
 ifstream f(argv[1]);ofstream z(argv[2]);if(!f||!z)throw runtime_error("files unavailable");
 int band,path,ct=0;S total;
 while(f>>band>>path){
  Matrix W;
  for(auto&r:W)for(int &x:r){f>>x;assert(bool(f)&&0<=x&&x<=500000);}
  S x;string tape;
  build(W,Order{7,6,8,9,10,11,12,13},8,tape,x);
  assert(!tape.empty()&&tape.size()<200000);
  z<<band<<' '<<path<<' '<<x.tests<<' '<<x.cuts<<' '<<x.children<<' '<<tape<<'\n';
  ++ct;total.tests+=x.tests;total.cuts+=x.cuts;total.children+=x.children;total.bytes+=tape.size();
 }
 assert(ct==647);cout<<"ENCODED "<<ct<<" tapes "<<total.bytes<<" characters tests "<<total.tests
                    <<" compactPaths "<<total.cuts<<" livePrefixes "<<total.children<<endl;
}

