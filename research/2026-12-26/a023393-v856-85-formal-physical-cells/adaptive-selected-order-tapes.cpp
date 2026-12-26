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

struct Next {
 int label=0,open=42;
 set<vector<int>> unique;
 array<Order,15> adj{};
 array<bool,15> live{};
};
Next find_next(const Matrix&W,const Order&o,int n,int label,S&s){
 Next q;q.label=label;q.open=0;
 for(int i=1;i<=n;++i){
   q.adj[i]=insert_at(o,n,i,label);++s.tests;
   auto p=witness(W,q.adj[i],n+1);
   if(!p){q.live[i]=true;++q.open;continue;}
   auto a=find(p->begin(),p->end(),i);
   if(a==p->end())throw runtime_error("witness misses appended vertex");
   rotate(p->begin(),a,p->end());p->erase(p->begin());
   for(int&j:*p){assert(j!=i);j-=j>i;}
   assert(hit(W,q.adj[i],i,*p));
   q.unique.insert(*p);
 }
 return q;
}
void build(const Matrix&W,const Order&o,int n,unsigned todo,string&t,S&s,int mode,bool prefixKnown=false){
 if(!prefixKnown){
  ++s.tests;
  if(auto p=witness(W,o,n)){numeral(t,0);write_path(t,*p);++s.cuts;return;}
 }
 if(!todo)throw runtime_error("unclosed full angular order in exact on-demand replay");
 assert(n>=8&&n<14);
 Next q;
 for(int x=6;x>=1;--x)if(todo&(1u<<x)){
   Next a=find_next(W,o,n,x,s);
   if(a.open<q.open||(a.open==q.open&&a.unique.size()<q.unique.size()))q=move(a);
   if(mode==0||q.open==0)break;
 }
 assert(q.label>=1&&q.label<=6);
 vector<vector<int>> compact;
 array<bool,15> done=q.live;
 for(;;){
  int remaining=0;
  for(int i=1;i<=n;++i)if(!done[i])++remaining;
  if(!remaining)break;
  int gain=0;const vector<int>* best=nullptr;
  for(auto&c:q.unique){
   int count=0;
   for(int i=1;i<=n;++i)if(!done[i]&&hit(W,q.adj[i],i,c))++count;
   if(count>gain||(count==gain&&best&&c.size()<best->size())){gain=count;best=&c;}
  }
  if(!best||gain<=0)throw runtime_error("couldn't cover witness rows");
  compact.push_back(*best);
  for(int i=1;i<=n;++i)if(!done[i]&&hit(W,q.adj[i],i,*best))done[i]=true;
 }
 assert(compact.size()<=size_t(n));
 numeral(t,1+static_cast<int>(compact.size()));numeral(t,q.label);
 for(auto&u:compact){write_path(t,u);++s.cuts;}
 for(int i=1;i<=n;++i){
  int selected=0;
  for(int j=0;j<(int)compact.size();++j)if(hit(W,q.adj[i],i,compact[j])){selected=j+1;break;}
  assert((!selected)==q.live[i]);
  numeral(t,selected);
  if(!selected){++s.children;build(W,q.adj[i],n+1,todo^(1u<<q.label),t,s,mode,true);}
 }
}
int main(int argc,char**argv){
 if(argc!=4)throw runtime_error("arguments: exact-gates source-output mode");
 ifstream f(argv[1]);ofstream z(argv[2]);if(!f||!z)throw runtime_error("files unavailable");
 int id,ct=0,mode=stoi(argv[3]);S total;
 assert(mode==0||mode==1);
 while(f>>id){
  Matrix W;
  for(auto&r:W)for(int &x:r){f>>x;assert(bool(f)&&0<=x&&x<=500000);}
  S s;string t;build(W,Order{0,7,0,0,0,0,0,0},8,126,t,s,mode);
  assert(!t.empty()&&t.size()<200000);
  z<<id<<' '<<s.tests<<' '<<s.cuts<<' '<<s.children<<' '<<t<<'\n';
  ++ct;total.tests+=s.tests;total.cuts+=s.cuts;total.children+=s.children;total.bytes+=t.size();
 }
 assert(ct==308);
 cout<<"ADAPTIVE "<<mode<<" "<<ct<<" traces "<<total.bytes<<" digits "<<total.tests
     <<" witness checks "<<total.cuts<<" cuts "<<total.children<<" live prefixes\n";
}
