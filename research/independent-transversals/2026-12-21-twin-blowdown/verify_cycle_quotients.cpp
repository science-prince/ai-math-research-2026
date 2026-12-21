#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <limits>
#include <numeric>
#include <vector>
using namespace std;
using Color = array<int,12>;
using Hist = array<uint64_t,4097>;

vector<vector<int>> partitions(int n,int at=1) {
  if(n==0) return {{}};
  vector<vector<int>> r;
  for(int l=at;l<=n;++l) for(auto p:partitions(n-l,l)) {
    p.insert(p.begin(),l);r.push_back(p);
  }
  return r;
}

int canon(const vector<int>& lens, const Color& c) {
  array<int,3> rho{0,1,2};
  int best=1<<24;
  do {
    int code=0,off=0;
    vector<int> seqs;
    for(size_t t=0;t<lens.size();) {
      size_t u=t;
      int k=lens[t],m=1;
      for(int j=0;j<k;++j)m*=3;
      seqs.clear();
      while(u<lens.size() && lens[u]==k) {
        int val=0;
        for(int j=0;j<k;++j)val=3*val+rho[c[off+j]];
        int mv=val;
        for(int j=1;j<k;++j){val=(val*3)%m+val/(m/3);mv=min(mv,val);}
        seqs.push_back(mv); off+=k; ++u;
      }
      sort(seqs.begin(),seqs.end());
      for(int v:seqs)code=code*m+v;
      t=u;
    }
    best=min(best,code);
  } while(next_permutation(rho.begin(),rho.end()));
  return best;
}

int code(const Color& c){int r=0;for(int x:c)r=3*r+x;return r;}

int direct(const Color& lc,const Color& rc,const array<int,12>& p) {
  array<vector<int>,3>L,R;
  for(int x=0;x<12;++x){L[lc[x]].push_back(x);R[rc[x]].push_back(x);}
  int s=0;
  for(int x:L[0])for(int y:L[1])for(int z:L[2])
    for(int a:R[0])for(int b:R[1])for(int c:R[2]) {
      bool good=true;
      for(int u:{x,y,z})for(int v:{a,b,c})if(u==v||p[u]==v)good=false;
      s+=good;
    }
  return s;
}

int main() {
  vector<vector<int>> ps=partitions(12);
  assert(ps.size()==77);
  vector<Color> colors;Color init{0,0,0,0,1,1,1,1,2,2,2,2};
  do{colors.push_back(init);}while(next_permutation(init.begin(),init.end()));
  assert(colors.size()==34650);
  array<int,4096> ids;ids.fill(-1);
  vector<int> triple;
  for(int i=0;i<12;++i)for(int j=i+1;j<12;++j)for(int k=j+1;k<12;++k) {
    int m=(1<<i)|(1<<j)|(1<<k);ids[m]=int(triple.size());triple.push_back(m);
  }
  assert(triple.size()==220);
  vector<array<unsigned char,64>> rlists;
  vector<Color> rcolors;
  for(auto c:colors) if(c[0]==0 && (find(c.begin(),c.end(),1)<find(c.begin(),c.end(),2))) {
    array<vector<int>,3> idx;
    for(int i=0;i<12;++i)idx[c[i]].push_back(i);
    array<unsigned char,64> r; int h=0;
    for(int i:idx[0])for(int j:idx[1])for(int k:idx[2]) {
      int v=ids[(1<<i)|(1<<j)|(1<<k)]; assert(v>=0);
      r[h++]=static_cast<unsigned char>(v);
    }
    assert(h==64); rlists.push_back(r);rcolors.push_back(c);
  }
  assert(rlists.size()==5775);
  int allmin=4097,second=4097,nonC4=4097;
  uint64_t allcase=0,alleq=0,audits=0;
  for(const auto& lens:ps) {
    array<int,12> p,ip;
    int off=0;
    for(int k:lens){for(int i=0;i<k;++i)p[off+i]=off+(i+1)%k;off+=k;}
    for(int i=0;i<12;++i)ip[p[i]]=i;
    Hist hist{}; int left=0;
    array<int,220> f;
    for(int i=0;i<220;++i) {
      int m=0;
      for(int k=0;k<12;++k)if((triple[i]>>k)&1)m|=(1<<k)|(1<<ip[k]);
      f[i]=m;
    }
    for(auto lc:colors)if(code(lc)==canon(lens,lc)) {
      ++left;
      array<int,3> masks{0,0,0};
      for(int i=0;i<12;++i)masks[lc[i]]|=1<<i;
      array<unsigned char,220> w;
      for(int i=0;i<220;++i) {
        int z=1;
        for(int m:masks)z*=4-__builtin_popcount(m&f[i]);
        w[i]=static_cast<unsigned char>(z);
      }
      for(size_t r=0;r<rlists.size();++r) {
        int z=0;
        for(int j:rlists[r])z+=w[j];
        assert(0<=z&&z<=4096);
        ++hist[z];
        if((r==0&&left==1)||z==128||(r==919&&left%67==1)) {
          assert(z==direct(lc,rcolors[r],p)); ++audits;
        }
      }
    }
    assert(left>0);
    int a=int(find_if(hist.begin(),hist.end(),[](uint64_t v){return v>0;})-hist.begin());
    assert(a>=128 && a<=4096);
    bool c4=lens==vector<int>(6,2);
    if(c4) assert(a==128); else {assert(a>128);nonC4=min(nonC4,a);}
    cout<<"type";
    for(int l:lens)cout<<' '<<l;
    cout<<"; left "<<left<<"; cases "<<uint64_t(left)*rlists.size()
        <<"; minimum "<<a<<"; equality "<<hist[128]<<'\n';
    allcase+=uint64_t(left)*rlists.size();alleq+=hist[128];
    allmin=min(allmin,a);
    for(int b=129;b<=4096;++b)if(hist[b]){second=min(second,b);break;}
  }
  cout<<"TOTAL types "<<ps.size()<<" cases "<<allcase<<" minimum "<<allmin<<" equality "<<alleq
      <<" strict-min "<<second<<" non-C4-min "<<nonC4<<" independent-checks "<<audits<<'\n';
}
