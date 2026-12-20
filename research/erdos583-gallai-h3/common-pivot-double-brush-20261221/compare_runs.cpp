/* Exact ordinary-Walecki run census for the full common-pivot deletion mask. */
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <utility>
#include <vector>
static constexpr unsigned MaxN=14;
static int delta(int k) { return k%2 ? -(k+1)/2 : k/2; }
static std::pair<int,int> edge(int a,int b) { return {std::min(a,b),std::max(a,b)}; }
static uint64_t fact(unsigned i) { return i==0 ? 1 : i*fact(i-1); }
int main(int argc,char**argv){
    for(int k=1;k<argc;++k) {
        int n=std::stoi(argv[k]), m=n/2;
        assert(n>=8 && n%2==0 && n<=(int)MaxN);
        unsigned epos[MaxN][MaxN]{};
        std::set<std::pair<int,int>> seen;
        for (int r=0;r<m;++r)
            for(int j=0;j<n-1;++j) {
                int a=(r+n+delta(j))%n,b=(r+n+delta(j+1))%n;
                assert(seen.insert(edge(a,b)).second);
                epos[a][b]=epos[b][a]=r*MaxN+j;
            }
        assert(seen.size()==(unsigned)(n*(n-1)/2));
        std::vector<std::pair<int,int>> missing{{0,1},{0,m}};
        for(int a=3;a<n;a+=2) missing.emplace_back(a,1);
        for(int a=2;a<n;a+=2) missing.emplace_back(a,n-1);
        assert(missing.size()==(unsigned)n);
        std::array<int,MaxN> perm{}, best{};
        std::iota(perm.begin(),perm.begin()+n,0);
        std::vector<uint64_t> freq(n*(n-1)/2+1,0);
        auto shortest=(unsigned)(freq.size()-1);
        uint64_t all=0;
        unsigned full=(1u<<(n-1))-1;
        do {
            unsigned cuts[MaxN/2]{};
            for(auto [a,b]: missing) {
                const auto idx=epos[perm[a]][perm[b]];
                cuts[idx/MaxN] |= 1u<<(idx%MaxN);
            }
            unsigned score=0;
            for(int r=0;r<m;++r) {
                unsigned survivors=full^cuts[r];
                score+=std::popcount(survivors & ~(survivors<<1));
            }
            ++freq[score];
            ++all;
            if(score<shortest){shortest=score; best=perm;}
        } while(std::next_permutation(perm.begin()+1,perm.begin()+n));
        assert(all==fact(n-1));
        std::cout<<"n="<< n<<" labels="<<all<<" min="<<shortest<<" canon_min_labelings="
                 <<freq[shortest]<<" witness_label_perm=";
        for(int i=0;i<n;++i) std::cout<<(i?",":"")<<best[i];
        std::cout<<" histogram";
        for(unsigned i=0;i<freq.size();++i) if(freq[i]) std::cout<<" "<<i<<":"<<freq[i];
        std::cout<<std::endl;
    }
}
