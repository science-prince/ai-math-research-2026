using Big=__uint128_t;
static int low(Big b){
  const uint64_t a=uint64_t(b);
  return a?__builtin_ctzll(a):64+__builtin_ctzll(uint64_t(b>>64));
}
static uint64_t oldCalls=0, oldVerified=0, oldContingencies=0, oldFails=0;
using Tri7=std::array<int,3>;
static std::vector<std::vector<Tri7>> branches[3];
static const auto& old_branches(int type){
  auto & all=branches[type];
  if(!all.empty())return all;
  int ids[7][7]{},k=0;
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)ids[i][j]=ids[j][i]=k++;
  int left=(1<<21)-1;
  for(const auto&e:BY[type])left^=1<<ids[e[0]][e[1]];
  std::vector<std::pair<int,Tri7>> T;
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int z=j+1;z<7;z++){
    const int d=(1<<ids[i][j])|(1<<ids[i][z])|(1<<ids[j][z]);
    if(!(d&~left))T.push_back({d,{i,j,z}});
  }
  std::vector<Tri7>P;
  auto gen=[&](auto&& self,int rem)->void{
    if(!rem){all.push_back(P);return;}
    int b=rem&-rem;
    for(const auto&[d,e]:T)if(d&b&&!(d&~rem)){
      P.push_back(e);self(self,rem^d);P.pop_back();
    }
  };
  gen(gen,left);
  if(all.empty())throw std::runtime_error("no old decomposition");
  return all;
}
static bool recB(const std::vector<Big>& A,std::size_t j,int k,Big used,std::vector<Big>& out){
  if(!k)return true;
  for(;j+(k-1)<A.size();j++){
    Big b=A[j];if(used&b)continue;
    out.push_back(b);
    if(recB(A,j+1,k-1,used|b,out))return true;
    out.pop_back();
  }
  return false;
}
static bool addB(std::vector<Big>& pack,const std::vector<Big>& poss){
  const int n=pack.size();
  int owner[78]; std::fill(owner,owner+78,-1);
  for(int j=0;j<n;j++)for(Big f=pack[j];f;f&=f-1){
    const int e=low(f);if(owner[e]!=-1)throw std::runtime_error("bad seeded old pack");owner[e]=j;
  }
  std::vector<std::pair<uint32_t,Big>> C;
  for(Big t:poss){
    uint32_t d=0;
    for(Big f=t;f;f&=f-1){int j=owner[low(f)];if(j>=0)d|=1u<<j;}
    if(!d){pack.push_back(t);return true;}
    if(pc(d)<=3&&std::find(pack.begin(),pack.end(),t)==pack.end())C.push_back({d,t});
  }
  std::vector<Big> choices,add;
  auto test=[&](uint32_t m,int q){
    choices.clear();
    for(auto [d,t]:C)if(!(d&~m))choices.push_back(t);
    if(int(choices.size())<q+1)return false;
    add.clear();
    if(!recB(choices,0,q+1,0,add))return false;
    for(int j=0;j<n;j++)if(!(m>>j&1))add.push_back(pack[j]);
    pack.swap(add);
    return true;
  };
  for(int i=0;i<n;i++)if(test(1u<<i,1))return true;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(test((1u<<i)|(1u<<j),2))return true;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)
    if(test((1u<<i)|(1u<<j)|(1u<<k),3))return true;
  return false;
}
static bool withOld(int type,const Row&r,int ids[13][13],const std::vector<uint64_t>& ct,
                    const std::vector<uint64_t>& cp,uint32_t direction){
  oldCalls++;
  int q=63;
  std::vector<Big> base;
  for(uint64_t t:ct)base.push_back(Big(t));
  for(int u=0;u<7;u++)for(int v=u+1;v<7;v++)
    if(ids[6+u][6+v]<0){
      ids[6+u][6+v]=ids[6+v][6+u]=q++;
      for(int a=0;a<6;a++)if(((r[a]>>u&1)==(r[a]>>v&1))){
        const auto t=(Big(1)<<ids[a][6+u])|(Big(1)<<ids[a][6+v])|(Big(1)<<ids[6+u][6+v]);
        base.push_back(t);
      }
    }
  if(q!=78)throw std::runtime_error("bad old layout");
  for(const auto&B:old_branches(type)){
    oldContingencies++;
    std::vector<Big> pack(cp.begin(),cp.end()),C=base;
    for(const auto&t:B){
      auto[a,b,c]=t;
      Big d=(Big(1)<<ids[a+6][b+6])|(Big(1)<<ids[b+6][c+6])|(Big(1)<<ids[c+6][a+6]);
      pack.push_back(d);C.push_back(d);
    }
    while(pack.size()<22)if(!addB(pack,C)){oldFails++;return false;}
    Big used=0;
    for(Big x:pack){
      if(x&used||std::find(C.begin(),C.end(),x)==C.end())throw std::runtime_error("invalid old repair");
      used|=x;
    }
    if(oldContingencies<=32){
      std::array<std::array<int,2>,78> endpoints{};
      for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)endpoints[ids[i][j]]={i,j};
      std::cout<<"literal_old "<<type<<" "<<direction;
      for(int x:r)std::cout<<" "<<x;
      for(const auto& t:B)std::cout<<" "<<((t[0]+6)*169+(t[1]+6)*13+t[2]+6);
      for(Big d:pack){
        int V=0;
        for(Big f=d;f;f&=f-1){auto e=endpoints[low(f)];V|=(1<<e[0])|(1<<e[1]);}
        if(pc(V)!=3)throw std::runtime_error("bad literal triangle");
        int a=__builtin_ctz(unsigned(V));V&=V-1;
        int b=__builtin_ctz(unsigned(V));V&=V-1;
        int c=__builtin_ctz(unsigned(V));std::cout<<" "<<(a*169+b*13+c);
      }
      std::cout<<"\n";
    }
  }
  oldVerified++;return true;
}
