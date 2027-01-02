#define main regular13_driver
#include "../pack_regular13.cc"
#undef main
#include <map>
#include <vector>

bool remaining(int j,int omit){
  auto [a,b,c]=vertices[j];return a!=omit&&b!=omit&&c!=omit;
}
bool twenty(DL& z,int omit,U cap,unsigned seed){
  int ids[M]={},lab[N]={},m=0,x=0;
  for(int e=0;e<M;e++)if(::x[e]!=omit&&::y[e]!=omit)ids[e]=++m;
  assert(m==66);
  for(int j=0;j<N;j++)if(j!=omit)lab[j]=m+(++x);
  z.reset(78,cap);
  std::vector<int> rows;
  for(int j=0;j<NT;j++)if(tt[j]&&remaining(j,omit))rows.push_back(j);
  for(int e=0;e<M;e++)if(ids[e])rows.push_back(NT+e);
  if(seed)for(int j=rows.size()-1;j>0;j--){
    seed^=seed<<13;seed^=seed>>17;seed^=seed<<5;
    std::swap(rows[j],rows[seed%(j+1)]);
  }
  for(int w:rows)if(w<NT){
    auto [a,b,c]=edges[w];assert(ids[a]&&ids[b]&&ids[c]);z.add({ids[a],ids[b],ids[c]},w);
  }else{
    int e=w-NT;z.add({ids[e],lab[::x[e]],lab[::y[e]]},w);
  }
  return z.search();
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 std::ifstream g(argv[1]);assert(g.good());
 std::map<long,std::pair<int,int>> cap;
 long id;int root,w;
 while(g>>id>>root>>w)assert(cap.emplace(id,std::pair{root,w}).second);
 init();DL D;std::string s;int n;U t=0,small=0,fail=0;
 while(std::cin>>id>>n>>s){
   load(s);std::vector<int>P(n);for(int& v:P)assert(std::cin>>v);
   for(int a=0;a<N;a++){
     if(cap.count(id)&&a==cap[id].first){
       std::vector<int> keep;for(int v:P)if(remaining(v,a))keep.push_back(v);
       assert((int)keep.size()==cap[id].second);
       std::cout<<"CENTER "<<id<<" "<<a<<" "<<keep.size();
       for(int v:keep)std::cout<<" "<<v;
       std::cout<<std::endl;small++;continue;
     }
     U nodes=0;bool found=false;bool miss=false;
     for(unsigned k=0;k<3;k++){
       bool yes=twenty(D,a,250000,k?unsigned(id)^(k*0xf0238a15u)^unsigned(a+1):0);
       nodes+=D.nodes;
       if(yes){found=true;break;}
       if(!D.capped){miss=true;break;}
     }
     if(!found){
        fail++;std::cout<<(miss?"MISS20 ":"CAP20 ")<<id<<" "<<a<<" "<<nodes<<std::endl;
        continue;
     }
     assert(D.depth==26);
     std::cout<<"OK20 "<<id<<" "<<a<<" "<<nodes;
     int tr=0,lv=0;
     for(int i=0;i<D.depth;i++){
       auto v=D.chosen[i];std::cout<<" "<<v;tr+=v<NT;lv+=v>=NT;
     }
     assert(tr==20&&lv==6);std::cout<<std::endl;t++;
   }
 }
 std::cout<<"FINAL twenty "<<t<<" center "<<small<<" unverified "<<fail<<std::endl;
 return fail?4:0;
}
