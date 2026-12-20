#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
int pop(Mask a) { return __builtin_popcount(a); }

struct Profile {
    std::vector<Mask> mask;
    std::array<int,32> count{}, disjoint{};
    int incidences=0, repeated=0;
};
struct Case {
    int t, s, h, bound;
    bool crossCheck;
};
class LocalAudit {
    int t, q, r, bound;
    bool crossCheck;
    Mask full;
    std::vector<std::array<Mask,32>> perms;
    std::vector<std::pair<int,int>> pairs;
    std::uint64_t leaves=0, pruned=0, leftCount=0;

    bool isCanonical(const std::vector<Mask>& L) const {
        std::vector<Mask> transformed(L.size());
        for (auto& p:perms) {
            for (std::size_t i=0;i<L.size();i++) transformed[i]=p[L[i]];
            std::sort(transformed.begin(),transformed.end());
            if (transformed<L) return false;
        }
        return true;
    }

    bool hasInternalGraph(const Profile& a, const Profile& b) const {
        std::array<Mask,5> PN{};
        for(int i=0;i<t;i++){
            for(int k=0;k<q;k++) if(a.mask[k]&(1u<<i)) PN[i] |= 1u<<k;
            for(int k=0;k<r;k++) if(b.mask[k]&(1u<<i)) PN[i] |= 1u<<(q+k);
        }
        std::vector<std::pair<int,int>> allowed;
        for(auto [u,v]:pairs) if(!(PN[u]&PN[v])) allowed.emplace_back(u,v);
        for(int i=0;i<t;i++){
            int d=pop(PN[i]);
            for(auto [u,v]:allowed) if(u==i||v==i) ++d;
            if(d<5) return false;
        }
        for(Mask G=0; G<(1u<<allowed.size()); G++){
            std::array<Mask,5> I{},N{};
            for (std::size_t j=0;j<allowed.size();j++) if(G&(1u<<j)){
                auto [u,v]=allowed[j];
                I[u]|=1u<<v; I[v]|=1u<<u;
            }
            bool ok=true;
            for(int i=0;i<t;i++){
                if(pop(PN[i])+pop(I[i])<5)
                    ok=false;
                if(!I[i] && (!(PN[i]&((1u<<q)-1)) || !(PN[i]>>q)))
                    ok=false;
                for(int j=0;j<i;j++) if((I[i]&(1u<<j))&&(I[i]&I[j]))
                    ok=false;
                N[i]=PN[i]|(I[i]<<(q+r));
            }
            for(int i=0;i<t;i++)for(int j=0;j<t;j++)
                if(i!=j && !(N[i]&~N[j]))ok=false;
            if(ok)return true;
        }
        return false;
    }

    bool hasPrivateCrossGraph(const Profile& a,const Profile& b,
                              int lowerMissing,int upperMissing) const {
        std::vector<Mask> choices[12];
        std::array<Mask,12> row{},col{};
        for(int i=0;i<q;i++){
            Mask allowed=0;
            for(int j=0;j<r;j++)if(!(a.mask[i]&b.mask[j])) allowed|=1u<<j;
            const int dmin=std::max(0,4-pop(a.mask[i]));
            for(Mask z=allowed;;z=(z-1)&allowed){
                int k=pop(z);
                if(k>=dmin && k<r)choices[i].push_back(z);
                if(!z)break;
            }
        }
        auto dfs=[&](auto&& self,int i,int M)->bool{
            if(i==q){
                if(M<lowerMissing)return false;
                for(int j=0;j<r;j++){
                    int d=pop(col[j]);
                    if(d==q || d+pop(b.mask[j])<4)return false;
                    for(int k=0;k<r;k++)
                        if(j!=k && !(b.mask[j]&~b.mask[k]) && !(col[j]&~col[k]))return false;
                }
                return true;
            }
            for(Mask z:choices[i]){
                int newM=M+r-pop(z);
                // Every remaining row misses at least one opposite endpoint.
                if(newM+q-i-1>upperMissing)continue;
                bool comparable=false;
                for(int k=0;k<i;k++)
                    if((!(a.mask[i]&~a.mask[k]) && !(z&~row[k])) ||
                       (!(a.mask[k]&~a.mask[i]) && !(row[k]&~z))) comparable=true;
                if(comparable) continue;
                for(int j=0;j<r;j++)if(z&(1u<<j))col[j]|=1u<<i;
                row[i]=z;
                if(self(self,i+1,newM))return true;
                for(int j=0;j<r;j++)if(z&(1u<<j))col[j]&=~(1u<<i);
            }
            return false;
        };
        return dfs(dfs,0,0);
    }

    void oneLeft(Profile &a) {
        a.count.fill(0);a.disjoint.fill(0);a.incidences=0;a.repeated=0;
        for(Mask x:a.mask){++a.count[x];a.incidences+=pop(x);}
        std::vector<std::pair<int,Mask>> allowedB;
        std::vector<Mask> leftTypes;
        std::array<int,32> needed{},disjointLeft{};
        for(Mask x=1;x<=full;x++){
            for(Mask y:a.mask)a.disjoint[x]+=!(x&y);
            if(a.count[x]>=2)a.repeated+=a.count[x];
            if(a.count[x]){
                leftTypes.push_back(x);
                needed[x]=std::max(0,4-pop(x)+(a.count[x]>=2));
            }
            if(a.disjoint[x]>=std::max(0,4-pop(x)))
                allowedB.emplace_back(pop(x)-2*(q-a.disjoint[x]),x);
        }
        for(Mask x:leftTypes){
            if(needed[x]>0 &&
                std::none_of(allowedB.begin(),allowedB.end(),[&](auto p){return !(p.second&x);}))
                return;
        }
        std::sort(allowedB.begin(),allowedB.end(),std::greater<>());
        Profile b;
        auto chooseRight=[&](auto&& self,int remain,int lo,int val,int p,int F)->void {
            if(remain==0){
                ++leaves;
                int L=0,R=0;
                for(Mask x:leftTypes){
                    if(disjointLeft[x]<needed[x])return;
                    if(disjointLeft[x]==r || a.count[x]>=2)L+=a.count[x];
                }
                for(Mask x=1;x<=full;x++)if(b.count[x]){
                    if(a.disjoint[x]<std::max(0,4-pop(x)+(b.count[x]>=2)))return;
                    if(a.disjoint[x]==q || b.count[x]>=2)R+=b.count[x];
                }
                int low=std::max(q+r-4,F+std::max(L,R));
                if(a.incidences+p-2*low<=bound || !hasInternalGraph(a,b))return;
                if(crossCheck &&
                   !hasPrivateCrossGraph(a,b,low,(a.incidences+p-bound-1)/2))return;
                // A relaxed profile could exceed the claimed bound.
                std::cerr << "relaxed local cap counterexample, aborting" << std::endl;
                std::abort();
            }
            for(Mask x:leftTypes)if(disjointLeft[x]+remain<needed[x])return;
            for(int i=lo;i<(int)allowedB.size();i++){
                auto [V,x]=allowedB[i];
                // Later scores are <=V, and M >= F + a.repeated regardless of right choices.
                if(a.incidences+val+remain*V-2*a.repeated<=bound){
                    ++pruned;
                    break;
                }
                if(b.count[x] && a.disjoint[x]<std::max(0,5-pop(x)))continue;
                b.mask.push_back(x); ++b.count[x];
                for(Mask u:leftTypes)if(!(u&x))++disjointLeft[u];
                self(self,remain-1,i,val+V,p+pop(x),F+q-a.disjoint[x]);
                for(Mask u:leftTypes)if(!(u&x))--disjointLeft[u];
                --b.count[x]; b.mask.pop_back();
            }
        };
        chooseRight(chooseRight,r,0,0,0,0);
    }
public:
    explicit LocalAudit(Case c)
      : t(c.t),q(4+c.s),r(4+c.h),bound(c.bound),
        crossCheck(c.crossCheck),full((1u<<t)-1) {
        for(int i=0;i<t;i++)for(int j=i+1;j<t;j++)pairs.emplace_back(i,j);
        std::vector<int> p(t);
        std::iota(p.begin(),p.end(),0);
        do {
            std::array<Mask,32> pi{};
            for(Mask x=1;x<=full;x++)for(int i=0;i<t;i++)if(x&(1u<<i))pi[x]|=1u<<p[i];
            perms.push_back(pi);
        }while(std::next_permutation(p.begin(),p.end()));
    }
    void run(Case c) {
        Profile a;
        auto chooseLeft=[&](auto&& self,int remain,Mask lo)->void{
            if(!remain){
                if(isCanonical(a.mask)){ ++leftCount;oneLeft(a); }
                return;
            }
            for(Mask x=lo;x<=full;x++){
                a.mask.push_back(x);self(self,remain-1,x);a.mask.pop_back();
            }
        };
        chooseLeft(chooseLeft,q,1);
        std::cout << "local cap " << c.t << ' ' << c.s << ' ' << c.h << " <= " << c.bound
                  << "; left orbits " << leftCount << "; full right branches " << leaves
                  << "; budget breaks " << pruned << std::endl;
    }
};

int main(){
    for(Case c : std::array<Case,9>{{
        {4,0,0,8,false},{4,0,1,6,true},{4,0,2,8,false},
        {4,1,1,6,true},{4,1,2,8,false},{4,2,2,8,false},
        {5,0,1,15,false},{5,0,2,19,false},{5,1,1,15,false}
    }}) LocalAudit(c).run(c);
}
