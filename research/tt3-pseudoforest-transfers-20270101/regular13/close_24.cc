/* Positive witness only. Test the complements of two edge-disjoint
   cyclic triangles for the one fractional-24 member left by the pilot. */
#define main catalogue_driver
#include "pack_regular13.cc"
#undef main

int main(){
  std::string r;assert(std::cin>>r);
  init();load(r);
  DL d;
  U tested=0,all=0;constexpr U cap=80000;
  for(int a=0;a<NT;a++)if(!tt[a])for(int b=a+1;b<NT;b++)if(!tt[b]){
    bool omit[M]={};bool ok=true;
    for(int e:edges[a])omit[e]=true;
    for(int e:edges[b]){ok&=!omit[e];omit[e]=true;}
    if(!ok)continue;
    tested++;
    int cols[M],n=0;
    for(int i=0;i<M;i++)cols[i]=omit[i]?0:++n;
    d.reset(n,cap);
    for(int j=0;j<NT;j++)if(tt[j]){
      auto [x,y,z]=edges[j];
      if(cols[x]&&cols[y]&&cols[z])d.add({cols[x],cols[y],cols[z]},j);
    }
    if(d.search()){
      all+=d.nodes;assert(d.depth==24);
      std::cout<<"OK24 "<<a<<" "<<b<<" tests "<<tested<<" nodes "<<all<<" chosen";
      for(int i=0;i<24;i++)std::cout<<" "<<d.chosen[i];
      std::cout<<std::endl;return 0;
    }
    all+=d.nodes;
  }
  std::cout<<"NO_WITNESS "<<tested<<" "<<all<<std::endl;return 3;
}
