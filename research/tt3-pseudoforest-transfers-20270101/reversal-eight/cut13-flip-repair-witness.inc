#include "cut13-flip-old-augment-witness.inc"
static uint64_t repairCalls=0,repairSuccess=0,repairAdds1=0,repairAdds2=0,usedRemove[4]{};
static int ctz(uint64_t x){return __builtin_ctzll(x);}
static bool recurseAdd(const std::vector<uint64_t>& a,std::size_t j,int k,uint64_t used,
                       std::vector<uint64_t>& out){
  if(!k)return true;
  for(;j+(k-1)<a.size();j++){
    uint64_t t=a[j];if(used&t)continue;
    out.push_back(t);
    if(recurseAdd(a,j+1,k-1,used|t,out))return true;
    out.pop_back();
  }
  return false;
}
static bool augment(std::vector<uint64_t>& pack,const std::vector<uint64_t>& poss){
  const int n=pack.size();
  int owner[63];std::fill(owner,owner+63,-1);
  for(int j=0;j<n;j++)
    for(auto f=pack[j];f;f&=f-1){
      int p=ctz(f);
      if(owner[p]>=0)throw std::runtime_error("initial packing repeats edge");
      owner[p]=j;
    }
  std::vector<std::pair<uint32_t,uint64_t>> blocked;
  blocked.reserve(poss.size());
  for(const auto& t:poss){
    uint32_t d=0;
    for(auto f=t;f;f&=f-1){int j=owner[ctz(f)];if(j>=0)d|=1u<<j;}
    if(!d){pack.push_back(t);usedRemove[0]++;return true;}
    if(std::find(pack.begin(),pack.end(),t)==pack.end()&&pc(d)<=3)
      blocked.emplace_back(d,t);
  }
  std::vector<uint64_t> choices,add;
  choices.reserve(poss.size());
  auto test=[&](uint32_t m,int q){
    choices.clear();
    for(auto [d,t]:blocked)if(!(d&~m))choices.push_back(t);
    if(int(choices.size())<q+1)return false;
    add.clear();
    if(!recurseAdd(choices,0,q+1,0,add))return false;
    std::vector<uint64_t> update=add;
    for(int i=0;i<n;i++)if(!(m>>i&1))update.push_back(pack[i]);
    pack.swap(update);usedRemove[q]++;
    return true;
  };
  for(int p=0;p<n;p++)if(test(1u<<p,1))return true;
  for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)if(test((1u<<p)|(1u<<q),2))return true;
  for(int p=0;p<n;p++)for(int q=p+1;q<n;q++)for(int z=q+1;z<n;z++)
    if(test((1u<<p)|(1u<<q)|(1u<<z),3))return true;
  return false;
}
static bool repair(int type,const Row& r,uint32_t orient,unsigned id,unsigned originalSize){
  repairCalls++;
  int ids[13][13],k=0;
  std::memset(ids,-1,sizeof ids);
  bool arc[13][13]{};
  auto assign=[&](int u,int v,bool yes){if(ids[u][v]!=-1)throw std::runtime_error("duplicate layout arc");
    ids[u][v]=ids[v][u]=k++;arc[u][v]=yes;arc[v][u]=!yes;};
  for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)assign(i,j,orient>>PA[i][j]&1);
  for(int i=0;i<6;i++)for(int j=0;j<7;j++)assign(i,6+j,!(r[i]>>j&1));
  for(const auto&e:BY[type]){
    const int u=std::min(e[0],e[1]),v=std::max(e[0],e[1]);
    assign(u+6,v+6,orient>>PB[u][v]&1);
  }
  if(k!=63)throw std::runtime_error("wrong layout edge count");
  auto tri=[&](int i,int j,int h)->uint64_t{
    if(ids[i][j]<0||ids[i][h]<0||ids[j][h]<0)return 0;
    if((arc[i][j]&&arc[j][h]&&arc[h][i])||(arc[i][h]&&arc[h][j]&&arc[j][i]))return 0;
    return (1ull<<ids[i][j])|(1ull<<ids[i][h])|(1ull<<ids[j][h]);
  };
  std::vector<uint64_t> tts,pack;
  tts.reserve(285);pack.reserve(21);
  const auto& p=perm[id];
  for(const auto& t:AX[type])if(uint64_t f=tri(p[t[0]],p[t[1]],6+t[2]))pack.push_back(f);
  for(const auto& t:BY[type])if(uint64_t f=tri(6+t[0],6+t[1],p[t[2]]))pack.push_back(f);
  if(pack.size()!=originalSize)throw std::runtime_error("literal and bit-mask loss disagree");
  for(int u=0;u<13;u++)for(int v=u+1;v<13;v++)for(int w=v+1;w<13;w++)
    if(uint64_t f=tri(u,v,w))tts.push_back(f);
  while(pack.size()<17)if(!augment(pack,tts))return withOld(type,r,ids,tts,pack,orient);
  uint64_t used=0;
  for(auto t:pack){
    if(t&used||std::find(tts.begin(),tts.end(),t)==tts.end())throw std::runtime_error("bad repair witness");
    used|=t;
  }
  repairSuccess++;
  if(originalSize==16)repairAdds1++;
  if(originalSize==15)repairAdds2++;
  return true;
}
