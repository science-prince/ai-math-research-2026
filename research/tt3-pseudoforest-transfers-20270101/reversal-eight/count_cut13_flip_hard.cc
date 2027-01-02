#define main budget_main
#include "cut13_flip_budget.cc"
#undef main
#include <set>
#include <utility>

std::array<std::set<Row>,3> HARD;
std::vector<std::array<int,B>> AUT[3];
void autos(int id){
  std::array<int,B> p{};for(int i=0;i<B;i++)p[i]=i;
  bool g[B][B]{};for(auto e:LEAVES[id])g[e[0]][e[1]]=g[e[1]][e[0]]=true;
  do{
    bool ok=true;
    for(auto e:LEAVES[id])if(!g[p[e[0]]][p[e[1]]]){ok=false;break;}
    if(ok)AUT[id].push_back(p);
  }while(std::next_permutation(p.begin(),p.end()));
}
Row canon(Row r,int id){
  std::sort(r.begin(),r.end());Row key=r;
  for(auto p:AUT[id]){
    Row b{};
    for(int i=0;i<A;i++)for(int j=0;j<B;j++)if(r[i]>>j&1)b[i]|=1<<p[j];
    std::sort(b.begin(),b.end());
    key=std::min(key,b);
  }
  return key;
}
void addHard(Row r){
  for(int j=0;j<3;j++)if(S[j].lossMax(r)>=150)HARD[j].insert(canon(r,j));
}
void recurD2(Row& r,int i,int lo,int m,std::array<int,B> cnt){
  if(i==A){addHard(r);return;}
  for(int j=lo;j<(int)masks.size();j++){
    int z=masks[j], nl=m+__builtin_popcount(unsigned(z));
    if(nl>8)continue;
    bool ok=true;auto cc=cnt;
    for(int b=0;b<B;b++)if(z>>b&1&&++cc[b]>2){ok=false;break;}
    if(ok){r[i]=z;recurD2(r,i+1,j,nl,cc);}
  }
}
void recurM(Row& r,int n,int st){
  if(!n){addHard(r);return;}
  for(int i=st;i<A*B;i++){
    int u=i/B,b=1<<(i%B);
    if(r[u]&b)continue;
    r[u]|=b;recurM(r,n-1,i+1);r[u]^=b;
  }
}
int hard_main(){
  for(int i=0;i<3;i++)autos(i);
  for(int m=0;m<(1<<B);m++)if(__builtin_popcount(unsigned(m))<=2)masks.push_back(m);
  Row a{};recurD2(a,0,0,0,{});
  for(int i=0;i<3;i++)std::cout<<"D2 hard "<<i<<" "<<HARD[i].size()<<" automorphisms "<<AUT[i].size()<<"\n";
  for(int v=0;v<(1<<B);v++){
    a.fill(0);int k=0;
    for(int b=0;b<B;b++)if(v>>b&1){if(k==A){k++;break;}a[k++]=1<<b;}
    if(k>A)continue;
    for(int r=0;r<=2;r++)recurM(a,r,0);
  }
  for(int i=0;i<3;i++){
    std::cout<<"total hard "<<i<<" "<<HARD[i].size()<<"\n";
    for(auto r:HARD[i]){
      std::cout<<"case "<<i<<" "<<S[i].lossMax(r);
      for(int m:r)std::cout<<" "<<m;
      std::cout<<"\n";
    }
  }
}
