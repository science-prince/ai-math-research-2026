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
#include <unordered_map>
using namespace std;
constexpr int T=1000000;
using Order=array<int,14>;
using Matrix=array<array<int,8>,8>;
struct Track{int d=0,n=0;array<int,16> path{};};
struct S{uint64_t tests=0,cuts=0,children=0,reuse=0;size_t bytes=0;};
int tag(int i){return i;}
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


uint64_t key(const Order&o,int n){
 uint64_t r=1;
 for(int i=0;i<n;++i)r=(r<<3)|uint64_t(o[i]);
 return r;
}
struct State {
 bool checked=false;
 optional<vector<int>> path;
 string optimal;
};
struct Next {
 int label=0;
 set<vector<int>> unique;
 array<Order,15> adj{};
 array<bool,15> live{};
};
struct Optimizer {
 const Matrix&W;
 S& stats;
 unordered_map<uint64_t,State> book;
 const optional<vector<int>>& cached(const Order&o,int n){
   State& v=book[key(o,n)];
   if(!v.checked){v.checked=true;v.path=witness(W,o,n);++stats.tests;}
   return v.path;
 }
 Next next(const Order&o,int n,int x){
  Next q;q.label=x;
  for(int i=1;i<=n;++i){
     q.adj[i]=insert_at(o,n,i,x);
     auto& pp=cached(q.adj[i],n+1);
     if(!pp){q.live[i]=true;continue;}
     auto p=*pp;
     auto a=find(p.begin(),p.end(),i);
     if(a==p.end())throw runtime_error("local positive cut does not contain inserting ray");
     rotate(p.begin(),a,p.end());p.erase(p.begin());
     for(int&j:p){assert(j!=i);j-=j>i;}
     assert(hit(W,q.adj[i],i,p));
     q.unique.insert(p);
  }
  return q;
 }
 vector<vector<int>> choose_cuts(const Next&q,int n){
   vector<vector<int>> t;
   array<bool,15> done=q.live;
   for(;;){
    int remain=0; for(int i=1;i<=n;++i)if(!done[i])++remain;
    if(!remain)return t;
    const vector<int>* best=nullptr; int gain=0;
    for(auto&c:q.unique){
      int m=0;
      for(int i=1;i<=n;++i)if(!done[i]&&hit(W,q.adj[i],i,c))++m;
      if(m>gain||(m==gain&&best&&c.size()<best->size())){gain=m;best=&c;}
    }
    if(!best||gain<=0)throw runtime_error("fixed witness family didn't cover a known positive row");
    t.push_back(*best);
    for(int i=1;i<=n;++i)if(!done[i]&&hit(W,q.adj[i],i,*best))done[i]=true;
   }
 }
 const string& solve(const Order&o,int n,unsigned todo){
  State& state=book[key(o,n)];
  if(!state.optimal.empty())return state.optimal;
  if(auto& cut=cached(o,n);cut){
     numeral(state.optimal,0);write_path(state.optimal,*cut);++stats.cuts;
     return state.optimal;
  }
  if(!todo)throw runtime_error("No proof of full order under known exact matrix");
  string best;
  for(int x=6;x>=1;--x)if(todo&(1u<<x)){
    auto q=next(o,n,x);
    auto cuts=choose_cuts(q,n);
    string str;
    assert(cuts.size()<15);
    numeral(str,1+static_cast<int>(cuts.size()));numeral(str,x);
    for(auto&c:cuts)write_path(str,c);
    if(!best.empty()&&str.size()+n>=best.size())continue;
    bool abandon=false;
    for(int i=1;i<=n;++i){
      int sel=0;
      for(int j=0;j<(int)cuts.size();++j)if(hit(W,q.adj[i],i,cuts[j])){sel=j+1;break;}
      assert((!sel)==q.live[i]);numeral(str,sel);
      if(!sel){ ++stats.children;str+=solve(q.adj[i],n+1,todo^(1u<<x)); }
      if(!best.empty()&&str.size()+n-i>=best.size()){abandon=true;break;}
    }
    if(!abandon&&(best.empty()||str.size()<best.size()))best=move(str);
  }
  if(best.empty())throw runtime_error("proof search produced no valid tree");
  state.optimal=move(best);
  return state.optimal;
 }
};
int main(int argc,char**argv){
 if(argc!=4)throw runtime_error("arguments: exact-gates source-output mode");
 ifstream f(argv[1]);ofstream z(argv[2]);if(!f||!z)throw runtime_error("files unavailable");
 int id,ct=0,mode=stoi(argv[3]);S total;
 assert(mode==2);
 while(f>>id){
  Matrix W;
  for(auto&r:W)for(int &x:r){f>>x;assert(bool(f)&&0<=x&&x<=500000);}
  S s;Optimizer opt{W,s,{}};string t=opt.solve(Order{0,7,0,0,0,0,0,0},8,126);
  assert(!t.empty()&&t.size()<200000);
  z<<id<<' '<<s.tests<<' '<<s.cuts<<' '<<s.children<<' '<<t<<'\n';
  ++ct;total.tests+=s.tests;total.cuts+=s.cuts;total.children+=s.children;total.bytes+=t.size();
 }
 assert(ct==308);
 cout<<"OPTIMAL-CATALOG "<<mode<<" "<<ct<<" traces "<<total.bytes<<" digits "<<total.tests
     <<" witness checks "<<total.cuts<<" cuts "<<total.children<<" live prefixes\n";
}
