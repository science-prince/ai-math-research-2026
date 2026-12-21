// Exact standalone replay, C++20. No package, randomization, or solver is used.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using std::array; using std::uint32_t; using std::uint64_t; using Word=uint64_t;
constexpr int p=41, nrows=240, ncols=8406, d=20;
constexpr Word field=(Word(1)<<p)-1;
constexpr uint32_t allDifferences=(uint32_t(1)<<20)-1;
constexpr Word bit(int x){return Word(1)<<x;}
void must(bool b, const char *msg){if(!b) throw std::runtime_error(msg);}

std::vector<int> points(Word s){
  std::vector<int> a;
  for(;s;s&=s-1) a.push_back(std::countr_zero(s));
  return a;
}
Word mask(std::initializer_list<int> s){
  Word t=0; for(int x:s) t|=bit(x); return t;
}
Word shift(Word s, int a){
  if(!a) return s;
  return ((s<<a)&field)|(s>>(p-a));
}
Word canonical(Word s){
  Word best=field;
  // Minimum bit representation can always be taken to contain point zero.
  for(Word u=s;u;u&=u-1){
    int x=std::countr_zero(u);
    best=std::min(best,shift(s,(p-x)%p));
  }
  return best;
}
Word multiply(Word s,int m){
  Word t=0; for(int x:points(s)) t|=bit((x*m)%p);
  return t;
}
template<class F> void subset_rec(int k,int lo,Word chosen,const F& f){
  if(k==0){ f(chosen); return; }
  for(int x=lo;x<=p-k;++x) subset_rec(k-1,x+1,chosen|bit(x),f);
}
template<class F> void all_orbits(int k,const F& f){
  subset_rec(k-1,1,1,[&](Word s){ if(canonical(s)==s) f(s); });
}
uint32_t differences(Word s){
  auto a=points(s); uint32_t z=0;
  for(int i=0;i<int(a.size());++i) for(int j=i+1;j<int(a.size());++j){
    int x=a[j]-a[i];
    uint32_t b=uint32_t(1)<<(std::min(x,p-x)-1);
    if(z&b) return 0;
    z|=b;
  }
  return z;
}
using Pair=array<Word,2>;
Pair make_pair(Word a,Word b){return {std::min(a,b),std::max(a,b)};}
Pair orbit_pair(Word a,Word b){return make_pair(canonical(a),canonical(b));}
Pair multiply(Pair s,int m){return orbit_pair(multiply(s[0],m),multiply(s[1],m));}
std::string text(Word s){
  std::ostringstream o; o<<"{"; bool comma=false;
  for(int x:points(s)){if(comma)o<<",";comma=true;o<<x;}
  o<<"}";return o.str();
}
std::map<Word,int> index3;
std::vector<int> triple_ids(Word s){
  auto a=points(s); std::vector<int> t;
  for(int i=0;i<int(a.size());++i)
    for(int j=i+1;j<int(a.size());++j)
      for(int k=j+1;k<int(a.size());++k)
        t.push_back(index3.at(canonical(bit(a[i])|bit(a[j])|bit(a[k]))));
  std::sort(t.begin(),t.end());
  return t;
}
using RowBits=array<Word,4>;
struct Option{ array<int,d> rows; RowBits bits={}; };
struct Depth{ uint64_t nodes=0, too_few=0, empty=0, branches=0, solved=0; };

bool disjoint(const RowBits& a,const RowBits& b){
  return ((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3]))==0;
}
struct Cover{
  const std::vector<Option>& opts;
  const int nr, width, blocks;
  array<Depth,13> stats={};
  explicit Cover(const std::vector<Option>& o,int r,int w)
     :opts(o),nr(r),width(w),blocks(r/w){must(r%w==0 && blocks<=12,"bad dimensions");}
  bool visit(const std::vector<int>& active,const RowBits& covered,int depth){
    auto& st=stats[depth]; ++st.nodes;
    if(depth==blocks){++st.solved;return true;}
    if(int(active.size())<blocks-depth){++st.too_few;return false;}
    array<int,nrows> counts={};
    for(int id:active)for(int j=0;j<width;++j)++counts[opts[id].rows[j]];
    int pivot=-1, best=int(active.size())+1;
    // Choose largest row ID to break ties, unlike the independent JS replay.
    for(int r=nr-1;r>=0;--r)
      if(!(covered[r/64]&bit(r%64))&&counts[r]<best){
        if(counts[r]==0){++st.empty;return false;}
        best=counts[r];pivot=r;
      }
    must(pivot>=0,"uncovered row missing unexpectedly");
    st.branches+=best;
    for(int id:active) if(opts[id].bits[pivot/64]&bit(pivot%64)){
      const auto& b=opts[id].bits;
      std::vector<int> next; next.reserve(active.size());
      for(int q:active)if(disjoint(opts[q].bits,b))next.push_back(q);
      RowBits c={};
      for(int i=0;i<4;++i)c[i]=covered[i]|b[i];
      if(visit(next,c,depth+1))return true;
    }
    return false;
  }
  bool run(){
    std::vector<int> active(opts.size());
    std::iota(active.begin(),active.end(),0);
    return visit(active,{},0);
  }
};
Option make_option(const std::vector<int>& rows){
  Option o; o.rows.fill(-1);
  must(rows.size()<=d,"option too large");
  for(int j=0;j<int(rows.size());++j){
    const int r=rows[j]; must(0<=r && r<nrows,"bad row");
    must(!(o.bits[r/64]&bit(r%64)),"duplicate row");
    o.rows[j]=r; o.bits[r/64]|=bit(r%64);
  }
  return o;
}
int main(){
  // Check the generic search with a satisfiable and an unsatisfiable instance.
  const std::vector<Option> yes{make_option({0,1}),make_option({2,3})};
  const std::vector<Option> no{make_option({0,1}),make_option({1,2}),make_option({1,3})};
  must(Cover(yes,4,2).run()&&!Cover(no,4,2).run(),"search smoke test failed");

  int orbit5=0,good5=0;
  std::map<uint32_t,std::vector<Word>> bydiff;
  all_orbits(5,[&](Word s){
    ++orbit5;
    if(auto diff=differences(s)){++good5;bydiff[diff].push_back(s);}
  });
  std::set<Pair> pairs;
  for(const auto& [m,a]:bydiff){
    uint32_t other=allDifferences^m;
    if(m<other&&bydiff.contains(other))
      for(Word s:a)for(Word t:bydiff.at(other))pairs.insert(make_pair(s,t));
  }
  must(orbit5==18278&&good5==4048&&bydiff.size()==2024&&pairs.size()==8,
       "unexpected 5-orbit counts");
  auto representative=orbit_pair(mask({0,1,4,11,29}),mask({0,2,8,17,22}));
  const auto literature=orbit_pair(mask({0,7,10,11,23}),mask({0,5,14,20,22}));
  std::set<Pair> multipliers;
  std::vector<int> stabilizer, literatureMap;
  for(int u=1;u<p;++u){
    auto image=multiply(representative,u);
    multipliers.insert(image);
    if(image==representative)stabilizer.push_back(u);
    if(image==literature)literatureMap.push_back(u);
  }
  must(multipliers==pairs&&stabilizer.size()==5&&literatureMap.size()==5,
       "affine or literature equivalence failed");
  std::cout<<"5-orbits "<<orbit5<<" internally legal "<<good5<<" masks "<<bydiff.size()
           <<" pairs "<<pairs.size()<<" multiplier classes 1\n";
  std::cout<<"multiplier stabilizer"; for(int u:stabilizer)std::cout<<" "<<u;
  std::cout<<"\nmultipliers to literature pair"; for(int u:literatureMap)std::cout<<" "<<u;
  std::cout<<"\n";

  all_orbits(3,[&](Word s){index3.emplace(s,int(index3.size()));});
  must(index3.size()==260,"unexpected triple-orbit count");
  int orbit6=0;
  std::vector<array<int,d>> allOptions;
  all_orbits(6,[&](Word s){
    ++orbit6;
    auto v=triple_ids(s);
    if(std::adjacent_find(v.begin(),v.end())!=v.end())return;
    array<int,d> a;std::copy(v.begin(),v.end(),a.begin());allOptions.push_back(a);
  });
  must(orbit6==109668&&allOptions.size()==76648,"unexpected 6-orbit counts");
  std::cout<<"3-orbits "<<index3.size()<<" 6-orbits "<<orbit6
           <<" internally legal 6-orbits "<<allOptions.size()<<"\n";

  uint64_t sum_nodes=0;
  // Solve all eight solutions of the difference condition, not only one
  // multiplier class, to provide a check against misuse of the stabilizer.
  for(const auto& a:pairs){
    auto u=triple_ids(a[0]), v=triple_ids(a[1]); u.insert(u.end(),v.begin(),v.end());
    std::set<int> old(u.begin(),u.end()); must(old.size()==20,"overlap in old rows");
    array<int,260> keep; keep.fill(-1);int next=0;
    for(int i=0;i<int(keep.size());++i)if(!old.contains(i))keep[i]=next++;
    must(next==nrows,"bad row count");
    std::vector<Option> opts;
    for(const auto& col:allOptions){
      std::vector<int> copy; copy.reserve(d);
      for(int i:col){if(keep[i]<0)break;copy.push_back(keep[i]);}
      if(int(copy.size())==d)opts.push_back(make_option(copy));
    }
    must(opts.size()==ncols,"bad option count");
    Cover c(opts,nrows,d);
    must(!c.run(),"a solution exists");
    std::cout<<"pair "<<text(a[0])<<" "<<text(a[1])<<": no exact cover; "
             <<old.size()<<" old rows, "<<next<<" remaining rows, "
             <<opts.size()<<" options. Depth=[nodes,too_few,empty,branches,solved] ";
    for(const auto& s:c.stats){
      if(!s.nodes)break;
      std::cout<<"["<<s.nodes<<","<<s.too_few<<","<<s.empty<<","<<s.branches
               <<","<<s.solved<<"] ";
      sum_nodes+=s.nodes;
    }
    std::cout<<"\n";
  }
  std::cout<<"PASS: all 8 exact-cover problems exhausted; "<<sum_nodes<<" total nodes.\n";
}

