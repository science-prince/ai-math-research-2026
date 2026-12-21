#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Assign=array<unsigned char,12>;
using Map=array<int,12>;

int enc(const Assign& a) {
  int i=0;for(auto v:a)i=3*i+v;return i;
}

vector<vector<int>> parts() {
  vector<vector<int>> out;
  for(int c1=0;c1<=12;++c1) {
    vector<int> base(c1,1);
    auto go=[&](auto&& self,int left,int lo,vector<int>& p)->void {
      if(left==0){out.push_back(p);return;}
      for(int k=lo;k<=left;++k){p.push_back(k);self(self,left-k,k,p);p.pop_back();}
    };
    go(go,12-c1,2,base);
  }
  sort(out.begin(),out.end());
  assert(out.size()==77);
  assert(adjacent_find(out.begin(),out.end())==out.end());
  return out;
}

array<int,3> masks(const Assign& a){
  array<int,3> m{};
  for(int i=0;i<12;++i)m[a[i]]|=1<<i;
  return m;
}

int main(){
  vector<Assign> a;
  Assign w{0,0,0,0,1,1,1,1,2,2,2,2};
  vector<int> codeId(531441,-1);
  do {codeId[enc(w)]=int(a.size());a.push_back(w);}while(next_permutation(w.begin(),w.end()));
  assert(a.size()==34650);
  // Exact right product table, independently built from every ordered 4+4+4 partition.
  // Each unlabeled right partition occurs six times.
  vector<array<unsigned char,4096>> tab;
  vector<Assign> rc;
  for(const Assign& t:a){
    auto m=masks(t);
    if(m[0]>m[1]||m[1]>m[2])continue;
    array<unsigned char,4096> z;
    for(int f=0;f<4096;++f)z[f]=static_cast<unsigned char>(
      __builtin_popcount(m[0]&~f)*__builtin_popcount(m[1]&~f)*__builtin_popcount(m[2]&~f));
    tab.push_back(z);rc.push_back(t);
  }
  assert(tab.size()==5775);
  uint64_t all=0,eq=0;
  int global=4097;
  for(auto p:parts()){
    vector<Map> gens;
    vector<int> start;
    Map id{};
    for(int i=0;i<12;++i)id[i]=i;
    Map match=id;
    int off=0;
    for(int k:p){
      start.push_back(off);
      Map u=id;
      for(int j=0;j<k;++j)u[off+j]=match[off+j]=off+(j+1)%k;
      if(k>1)gens.push_back(u);
      off+=k;
    }
    for(size_t i=1;i<p.size();++i)if(p[i]==p[i-1]){
      Map u=id;
      for(int j=0;j<p[i];++j)swap(u[start[i]+j],u[start[i-1]+j]);
      gens.push_back(u);
    }
    vector<unsigned char> visited(a.size(),0);
    vector<int> bfs;
    array<uint64_t,4097> stats{};
    int count=0;
    for(int i=0;i<int(a.size());++i)if(!visited[i]){
      ++count;
      bfs.clear();bfs.push_back(i);visited[i]=1;
      auto add=[&](const Assign& s){
        int j=codeId[enc(s)];assert(j>=0);
        if(!visited[j]){visited[j]=1;bfs.push_back(j);}
      };
      for(size_t k=0;k<bfs.size();++k){
        const auto& t=a[bfs[k]];
        for(const auto& g:gens){
          Assign y;
          for(int x=0;x<12;++x)y[x]=t[g[x]];
          add(y);
        }
        for(int t0=0;t0<2;++t0){
          Assign y;
          for(int x=0;x<12;++x)y[x]=(t[x]==t0)?t0+1:(t[x]==t0+1)?t0:t[x];
          add(y);
        }
      }
      array<vector<int>,3> pos;
      for(int u=0;u<12;++u)pos[a[i][u]].push_back(u);
      int nx=0;
      array<int,64> F;
      for(int x:pos[0])for(int y:pos[1])for(int z:pos[2]){
        F[nx++]=(1<<x)|(1<<match[x])|(1<<y)|(1<<match[y])|(1<<z)|(1<<match[z]);
      }
      assert(nx==64);
      for(size_t j=0;j<tab.size();++j){
        int score=0;
        for(int f:F)score+=tab[j][f];
        assert(score>=128 && score<=4096);
        if(score==128){
          assert(p==vector<int>(6,2));
          for(int k=0;k<6;++k){
            assert(a[i][2*k]==a[i][2*k+1]);
            assert(rc[j][2*k]==rc[j][2*k+1]);
          }
          array<array<int,3>,3> Q{};
          for(int k=0;k<6;++k)assert(++Q[a[i][2*k]][rc[j][2*k]]<=1);
        }
        ++stats[score];
      }
    }
    assert(count>0&&find(visited.begin(),visited.end(),0)==visited.end());
    int m=0;while(stats[m]==0)++m;
    cout<<"type";
    for(int l:p)cout<<' '<<l;
    cout<<"; left "<<count<<"; cases "<<uint64_t(count)*tab.size()
        <<"; minimum "<<m<<"; equality "<<stats[128]<<'\n';
    all+=uint64_t(count)*tab.size();
    eq+=stats[128];
    global=min(global,m);
  }
  cout<<"TOTAL "<<all<<" minimum "<<global<<" equality "<<eq<<'\n';
}
