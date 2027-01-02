/* Direct element-order enumeration for small untwisted permutation products.
   No cycle-product formula is used in multiplication or order calculation. */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using U=uint64_t;
struct Table{
  unsigned n;std::vector<unsigned> m,iv,ord;std::vector<std::vector<int>> p;
  unsigned mul(unsigned a,unsigned b)const{return m[a*n+b];}
};
Table permGroup(int r,bool even){
  Table T;
  std::vector<int> a(r);std::iota(a.begin(),a.end(),0);
  do{
    int ct=0;for(int i=0;i<r;i++)for(int j=i+1;j<r;j++)ct+=a[j]<a[i];
    if(!even||!(ct&1))T.p.push_back(a);
  }while(std::next_permutation(a.begin(),a.end()));
  T.n=T.p.size();T.m.resize(T.n*T.n);T.iv.resize(T.n);T.ord.resize(T.n);
  std::map<std::vector<int>,unsigned> at;
  for(unsigned i=0;i<T.n;i++)at[T.p[i]]=i;
  for(unsigned i=0;i<T.n;i++)for(unsigned j=0;j<T.n;j++){
    for(int k=0;k<r;k++)a[k]=T.p[i][T.p[j][k]];
    unsigned z=at.at(a);T.m[i*T.n+j]=z;if(!z)T.iv[i]=j;
  }
  for(unsigned i=0;i<T.n;i++){
    unsigned e=1,z=i;while(z){z=T.mul(z,i);e++;assert(e<=T.n);}T.ord[i]=e;
  }
  return T;
}
Table cyclic(int n){
  Table T;T.n=n;
  for(int i=0;i<n;i++){
    T.iv.push_back((n-i)%n);T.ord.push_back(n/std::gcd(i,n));
    for(int j=0;j<n;j++)T.m.push_back((i+j)%n);
  }
  return T;
}
Table klein(){
  Table T;T.n=4;
  for(unsigned i=0;i<4;i++){
    T.iv.push_back(i);T.ord.push_back(i?2:1);
    for(unsigned j=0;j<4;j++)T.m.push_back(i^j);
  }
  return T;
}
std::vector<std::vector<int>> regularAct(const Table& K){
  std::vector<std::vector<int>> P(K.n,std::vector<int>(K.n));
  for(unsigned k=0;k<K.n;k++)for(unsigned x=0;x<K.n;x++)P[k][x]=K.mul(k,x);
  return P;
}
std::vector<std::vector<int>> cyclicAct(const Table& K,int m,int fix=0){
  assert(K.n%unsigned(m)==0);
  std::vector<std::vector<int>> P(K.n,std::vector<int>(m+fix));
  for(unsigned k=0;k<K.n;k++)for(int x=0;x<m+fix;x++)P[k][x]=x<m?(x+k)%m:x;
  return P;
}
unsigned countRoots(const Table& G,U n){
  unsigned f=0;for(unsigned d:G.ord)f+=n%d==0;return f;
}
U powN(U a,unsigned m){U v=1;while(m--)v*=a;return v;}
struct Block{
  Table H;std::vector<std::vector<int>> P;
};
struct Elem{
  std::array<unsigned char,16> f{};unsigned k=0;
  bool operator==(const Elem&) const=default;
};
struct Group{
  Table K;std::vector<Block>B;std::vector<int> off;
  std::vector<std::array<unsigned,16>> ix;
  std::vector<unsigned> which;
  U card;
  Group(Table K,std::vector<Block>B):K(K),B(B),ix(K.n),card(K.n){
    int z=0;
    for(auto& b:B){
      int m=b.P[0].size();off.push_back(z);assert(z+m<=16&&b.H.n<256);
      card*=powN(b.H.n,m);
      for(unsigned k=0;k<K.n;k++){
        assert(std::is_permutation(b.P[k].begin(),b.P[k].end(),b.P[0].begin(),b.P[0].end()));
        for(unsigned l=0;l<K.n;l++)for(int x=0;x<m;x++)
          assert(b.P[K.mul(k,l)][x]==b.P[k][b.P[l][x]]);
        for(int x=0;x<m;x++)ix[k][z+x]=z+b.P[K.iv[k]][x];
      }
      for(int x=0;x<m;x++)which.push_back(off.size()-1);
      z+=m;
    }
  }
  Elem mul(const Elem&a,const Elem&b)const{
    Elem c;c.k=K.mul(a.k,b.k);unsigned j=0;
    for(auto h:which){
      c.f[j]=B[h].H.mul(a.f[j],b.f[ix[a.k][j]]);j++;
    }
    return c;
  }
  Elem pow(Elem a,U n)const{
    Elem b;
    while(n){if(n&1)b=mul(b,a);n>>=1;if(n)a=mul(a,a);}
    return b;
  }
  Elem next(Elem a)const{
    for(int j=0;j<(int)which.size();j++){
      if(++a.f[j]<B[which[j]].H.n)return a;
      a.f[j]=0;
    }
    a.k++;return a;
  }
};
void audit(const std::string& label,Table K,std::vector<Block>B){
  Group G(K,B);U max=G.card;assert(max<1000000);
  std::vector<U> pf,div;
  for(U i=1;i*i<=max;i++)if(max%i==0){div.push_back(i);if(i*i!=max)div.push_back(max/i);}
  std::sort(div.begin(),div.end());
  std::map<U,unsigned>D;for(unsigned i=0;i<div.size();i++)D[div[i]]=i;
  U rest=max;
  for(U p=2;p*p<=rest;p++)if(rest%p==0){pf.push_back(p);while(rest%p==0)rest/=p;}
  if(rest>1)pf.push_back(rest);
  std::vector<std::vector<U>> hist(K.n,std::vector<U>(div.size()));
  Elem a,id;
  for(U i=0;i<max;i++,a=G.next(a)){
    U d=max;
    for(U p:pf)while(d%p==0&&G.pow(a,d/p)==id)d/=p;
    assert(G.pow(a,d)==id);
    hist[a.k][D.at(d)]++;
  }
  assert(a.k==K.n);
  U checks=0,rootsAtEquality=0,equalityCount=0,moved=0,strict=0;
  for(U n:div){
    U d=std::gcd(n,U(K.n)),r=n/d,alpha=1,hits=0,witness=0;
    std::vector<U> u;
    for(auto& b:B){
      u.push_back(std::gcd(r,U(b.H.n)));alpha*=powN(u.back(),b.P[0].size());
    }
    assert(alpha%r==0);
    U Kroots=countRoots(K,d);assert(Kroots>=d);
    for(unsigned k=0;k<K.n;k++){
      U direct=0;
      for(unsigned j=0;j<div.size();j++)if(n%div[j]==0)direct+=hist[k][j];
      if(n%K.ord[k]){assert(direct==0);continue;}
      U calculated=1,ratio=1;unsigned i=0;
      for(auto& b:B){
        unsigned c=0,m=b.P[k].size();
        std::vector<bool> seen(m);
        for(unsigned x=0;x<m;x++)if(!seen[x]){
          unsigned len=0,z=x;
          do{assert(!seen[z]);seen[z]=true;len++;z=b.P[k][z];}while(z!=x);
          assert(n%len==0);
          calculated*=powN(b.H.n,len-1)*countRoots(b.H,n/len);c++;
        }
        ratio*=powN(b.H.n/u[i++],m-c);
      }
      assert(direct==calculated&&direct>=alpha*ratio);
      hits+=direct;witness+=ratio>1;moved+=ratio>1;checks++;
    }
    assert(hits>=alpha*(Kroots+witness)&&hits>=n);strict+=hits>n;
    if(hits==n){
      rootsAtEquality+=hits;equalityCount++;
      assert(Kroots==d&&r==alpha&&witness==0);
      for(unsigned i=0;i<B.size();i++)assert(countRoots(B[i].H,n)==u[i]);
      // Skip quadratic closure at the entire group, but check mixed factor/root
      // description element-by-element and closure of every proper equality case.
      if(n!=max){
        std::vector<Elem> X;Elem e;
        for(U i=0;i<max;i++,e=G.next(e)){
          bool expected=n%K.ord[e.k]==0;unsigned h=0;
          for(unsigned j=0;j<G.which.size();j++){
            h=G.which[j];expected&=u[h]%B[h].H.ord[e.f[j]]==0;
          }
          bool actual=G.pow(e,n)==id;
          assert(expected==actual);if(actual)X.push_back(e);
        }
        assert(X.size()==n);
        for(const Elem& g:X) for(const Elem& h:X)assert(G.pow(G.mul(g,h),n)==id);
      }
    }
  }
  std::cout<<label<<" order "<<max<<" divisor_checks "<<div.size()<<" fibers "<<checks
    <<" strict "<<strict<<" moved_partial_fibers "<<moved<<" equality_exponents "<<equalityCount
    <<" equality_roots_total "<<rootsAtEquality<<std::endl;
}
int main(){
  auto S2=permGroup(2,false),S3=permGroup(3,false),A5=permGroup(5,true);
  auto C2=cyclic(2),C3=cyclic(3),C4=cyclic(4),C6=cyclic(6),V4=klein();
  audit("A5 wreath C2", C2, {{A5,regularAct(C2)}});
  audit("A5 wreath C3", C3, {{A5,regularAct(C3)}});
  audit("C2 permutational S3",S3,{{C2,S3.p}});
  audit("S3 permutational S3",S3,{{S3,S3.p}});
  audit("C3 wreath V4",V4,{{C3,regularAct(V4)}});
  audit("C2 nonfaithful C4",C4,{{C2,cyclicAct(C4,2,1)}});
  audit("C3 times A5 mixed C2", C2, {{C3,cyclicAct(C2,2)},{A5,cyclicAct(C2,2)}});
  audit("C2 times C3 mixed C6", C6, {{C2,cyclicAct(C6,2)},{C3,cyclicAct(C6,3)}});
  audit("A5 with a fixed coord C2", C2, {{A5,cyclicAct(C2,2,1)}});
  audit("trivial coordinate set",S3,{});
  std::cout<<"EXIT0 direct multiplication, fiber bounds, equality reconstruction and subgroup tests\n";
}
