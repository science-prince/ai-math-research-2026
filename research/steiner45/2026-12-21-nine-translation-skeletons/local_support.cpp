#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <array>
using U=uint64_t;
const U FULL=(1ULL<<45)-1;
std::array<std::array<int,45>,45> tab;
bool elementary;
int neg[45];
U bit(int x){return 1ULL<<x;}
int pc(U a){return __builtin_popcountll(a);}
void table(bool e){
 for(int a=0; a<45; ++a)for(int b=0; b<45; ++b){
   int p=(a%5+b%5)%5;int y=a/5,z=b/5;
   int q=e?(y%3+z%3)%3+3*((y/3+z/3)%3):(y+z)%9;
   tab[a][b]=p+5*q;
   if(tab[a][b]==0)neg[a]=b;
 }
}
U shift(U m,int g){
 U v=0;
 while(m){
   int a=__builtin_ctzll(m);m&=m-1;
   v|=bit(tab[g][a]);
 }
 return v;
}
U canonical(U m){
 U r=FULL;
 for(int g=0; g<45; ++g) if(m&bit(tab[g][0])){
   // -g maps this member of the translate family onto zero.
   int h=neg[g];
   r=std::min(r,shift(m,h));
 }
 return r;
}
std::vector<U> all_anchored(){
 std::vector<U> W;
 for(int a=1;a<45;++a)for(int b=a+1;b<45;++b)
 for(int c=b+1;c<45;++c)for(int d=c+1;d<45;++d)
 for(int e=d+1;e<45;++e){
  U T=1|bit(a)|bit(b)|bit(c)|bit(d)|bit(e);
  if(canonical(T)==T)W.push_back(T);
 }
 return W;
}
U next(U &r){
 r^=r>>12;r^=r<<25;r^=r>>27;
 return r*UINT64_C(2685821657736338717);
}
bool good(U B, const std::vector<U>& near){
 for(U N:near)if(pc(N&B)>5)return false;
 // A translate by -g has the same intersection count as g.
 for(int g=1;g<45;++g){
  int h=neg[g];
  if(g<h&&pc(shift(B,g)&B)>5)return false;
 }
 return true;
}
int main(int argc,char** argv){
 assert(argc==2);
 std::ifstream f(argv[1]);int cases;f>>cases;assert(cases==9);
 std::vector<U> W;
 for(int cs=0;cs<cases;++cs){
  std::string kind,word;int nb;f>>kind>>word>>nb;
  if(cs==0||cs==2){
    elementary=(kind=="elementary");table(elementary);W=all_anchored();
    assert(W.size()==(elementary?181020:181006));
  }
  std::vector<U> S(nb);
  for(auto& N:S){f>>N;assert(pc(N)==9);}
  // Independently verify that the given skeleton is invariant under translations.
  std::sort(S.begin(),S.end());
  for(U N:S)for(int g=0;g<45;++g)
    assert(std::binary_search(S.begin(),S.end(),shift(N,g)));
  uint64_t existing=0,ext=0,tries=0,fallback=0,hash=UINT64_C(14695981039346656037);
  std::vector<U> near;
  int xs[39];
  for(U T:W){
    near.clear();
    bool done=false;
    for(U N:S){
      int k=pc(T&N);
      if(k==6){done=true;break;}
      if(k>=3)near.push_back(N);
    }
    if(done){++existing;continue;}
    int j=0;
    for(int x=0;x<45;x++)if(!(T&bit(x)))xs[j++]=x;
    assert(j==39);
    U random=(T<<7)^UINT64_C(1368279508458368345),B=0;
    for(int k=0;k<48;++k){
       int a=next(random)%39,b=next(random)%39,c=next(random)%39;
       if(a==b||a==c||b==c) continue;
       U v=T|bit(xs[a])|bit(xs[b])|bit(xs[c]);++tries;
       if(good(v,near)){B=v;break;}
    }
    if(!B){
      ++fallback;
      for(int a=0;a<39&&!B;++a)for(int b=a+1;b<39&&!B;++b)
      for(int c=b+1;c<39&&!B;++c){
       U v=T|bit(xs[a])|bit(xs[b])|bit(xs[c]);++tries;
       if(good(v,near))B=v;
      }
    }
    if(!B){std::cout<<"obstruction "<<kind<<' '<<word<<" 6-mask "<<T<<'\n';return 1;}
    assert(pc(B)==9 && (B&T)==T);
    hash=(hash^B)*UINT64_C(1099511628211);
    ++ext;
  }
  std::cout<<kind<<' '<<word<<" forced "<<existing<<" admitted individually "<<ext
           <<" attempts "<<tries<<" exhaustive fallbacks "<<fallback
           <<" witness hash "<<hash<<" total "<<W.size()<<std::endl;
 }
}
