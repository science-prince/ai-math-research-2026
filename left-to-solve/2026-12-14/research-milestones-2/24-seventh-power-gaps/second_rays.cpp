// Separately implemented bit-parallel audit of unordered ray tests.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
using namespace std;
constexpr int L=100000;
using word=uint64_t;
struct Mod {
  int p;
  vector<int> a;
  vector<word> masks;
  Mod(int q):p(q){
    a.resize(3*p);
    for(int t=0;t<3*p;t++){
      int b=1;
      for(int j=0;j<7;j++)b=b*t%p;
      a[t]=b;
    }
  }
  bool possible(int d,int g,int w)const{
    int h=(g-d+p)%p;
    for(int x=p-1;x>=0;x--)
      if((a[x+g]+a[x+w]-a[x]-a[x+w+h])%p==0)return true;
    return false;
  }
  void prepare(int delta, const vector<int>&v, int blocks){
     int d=delta%p;
     if(d==0){masks.clear();return;}
     masks.assign(p*blocks,0);
     vector<word> column(p*blocks,0);
     for(size_t i=0;i<v.size();i++)column[(v[i]%p)*blocks+i/64]|=word(1)<<(i%64);
     for(int i=0;i<p;i++)for(int j=0;j<p;j++)if(possible(d,i,j))
        for(int b=0;b<blocks;b++)masks[i*blocks+b]|=column[j*blocks+b];
  }
};
int main(){
 vector<char> prime(L+1,1);vector<int> spf(L+1);
 for(int i=2;i<=L;i++)if(prime[i]){
   for(int j=i;j<=L;j+=i){spf[j]=i;if(j>i)prime[j]=0;}
 }
 vector<Mod> small,big;
 for(int q=11;q<=239;q++)if(prime[q]){
   if(q<=47)small.emplace_back(q);else big.emplace_back(q);
 }
 // Group by a multiplicative key instead of looping over possible prime supports.
 int key[L+1],epsilon[L+1];
 for(int g=1;g<=L;g++){
    int m=g,z=1;
    while(m>1){
      int p=spf[m],v=0;
      while(m%p==0){v++;m/=p;}
      if(p%7==1)continue;
      if(p!=7)v%=6;
      while(v--)z*=p;
    }
    key[g]=z;m=g;
    while(m%3==0)m/=3;
    epsilon[g]=m%3;
 }
 long long n=0,total=0,smallLeft=0;
 int wide=0;
 map<int,long long> killed;
 for(int d=42;d<L;d+=42){
    vector<int> v;
    for(int h=1;h+d<=L;h++){
      int g=h+d;
      if(key[g]==key[h]&&epsilon[g]==epsilon[h])v.push_back(g);
    }
    int r=(int)v.size();
    n+=r;wide=max(wide,r);total+=1LL*r*(r+1)/2;
    int blocks=(r+63)/64;if(!blocks)continue;
    for(auto& m:small)m.prepare(d,v,blocks);
    vector<word> left(blocks);
    for(int i=0;i<r;i++){
       const int g=v[i];
       for(int b=i/64;b<blocks;b++)left[b]=~word(0);
       left[i/64]<<=i%64;
       if(r%64)left.back()&=(word(1)<<(r%64))-1;
       for(auto& m:small){
         if(m.masks.empty())continue;
         auto a=m.masks.data()+(g%m.p)*blocks;
         for(int b=i/64;b<blocks;b++)left[b]&=a[b];
       }
       for(int b=i/64;b<blocks;b++){
          for(word l=left[b];l;l&=l-1){
            int j=b*64+__builtin_ctzll(l),w=v.at(j);
            smallLeft++;
            bool ok=false;
            for(const auto& m:big)if(d%m.p&&!m.possible(d%m.p,g%m.p,w%m.p)){
               ok=true;killed[m.p]++;break;
            }
            if(!ok){printf("SURVIVOR d=%d g=%d w=%d\n",d,g,w);return 1;}
          }
       }
    }
 }
 for(auto [q,c]:killed)printf("q=%d : %lld\n",q,c);
 printf("PASS independent maxwidth=%d pairs=%lld triples=%lld after47=%lld\n",wide,n,total,smallLeft);
}
