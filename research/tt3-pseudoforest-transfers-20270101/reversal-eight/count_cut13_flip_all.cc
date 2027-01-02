#include "count_cut13_flip_hard.cc"

static int cap;
static uint64_t profiles[43]{};
static int tr[3][72][128]{};
Row canonFast(Row r,int j){
  Row key=r;
  for(int k=0;k<(int)AUT[j].size();k++){
    Row q{};
    for(int i=0;i<A;i++)q[i]=tr[j][k][r[i]];
    std::sort(q.begin(),q.end());
    key=std::min(key,q);
  }
  return key;
}
void each(Row& r,int i,int lo,int m){
  if(i==A){
    profiles[m]++;
    for(int j=0;j<3;j++)if(S[j].lossMax(r)>=150)HARD[j].insert(canonFast(r,j));
    return;
  }
  for(int j=lo;j<128;j++){
    int nl=m+__builtin_popcount(unsigned(j));
    if(nl>cap)continue;
    r[i]=j;
    each(r,i+1,j,nl);
  }
}
int main(int argc,char**argv){
  if(argc!=2)return 2;
  cap=std::stoi(argv[1]);
  if(cap<1||cap>12)return 2;
  for(int j=0;j<3;j++){
    autos(j);
    if(AUT[j].size()>72)return 1;
    for(int k=0;k<(int)AUT[j].size();k++){
      auto p=AUT[j][k];
      for(int m=0;m<128;m++)for(int b=0;b<7;b++)if(m>>b&1)tr[j][k][m]|=1<<p[b];
    }
  }
  Row r{};each(r,0,0,0);
  for(int i=0;i<=cap;i++)std::cout<<"reversal_edges "<<i<<" profiles "<<profiles[i]<<"\n";
  for(int j=0;j<3;j++){
    std::cout<<"total hard "<<j<<" "<<HARD[j].size()<<"\n";
    for(auto x:HARD[j]){
      std::cout<<"case "<<j<<" "<<S[j].lossMax(x);
      for(int m:x)std::cout<<" "<<m;
      std::cout<<"\n";
    }
  }
}
