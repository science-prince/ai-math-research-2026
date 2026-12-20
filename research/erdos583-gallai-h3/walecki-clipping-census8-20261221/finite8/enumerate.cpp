// Standalone exhaustive census of *all* simple graphs on 8 vertices, up to relabeling.
// 32 MiB bitset; orbit closure under adjacent transposition + rotation generates S_8.
// Does not use a convex relaxation or native Lean evaluation.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <algorithm>
using U=uint32_t;
constexpr int n=8, e=28;
constexpr U total=U(1)<<e, full=total-1;
int E[n][n], L[e], R[e];
U A[n], perms[2][4][128];
std::vector<U> bucket[e];
std::unordered_map<U,U> pathcode;
std::unordered_set<U> fail[5];
std::vector<U> orbits;

U shift(U g,int t) {
    return perms[t][0][g&127]|perms[t][1][(g>>7)&127]|
        perms[t][2][(g>>14)&127]|perms[t][3][g>>21];
}
U reach(U g) {
    U v=1;
    while(true) {
        U old=v;
        for (U u=old;u;u&=u-1) {
            int j=std::countr_zero(u);
            for(U b=g&A[j];b;b&=b-1) {
                int k=std::countr_zero(b);
                v|=U(1)<<(L[k]^R[k]^j);
            }
        }
        if(v==old) return v;
    }
}
bool h3complement(U g) {
    U h=full^g;
    // A graph fits inside a spanning cycle iff it has max degree ≤2
    // and no cycle component other than a spanning cycle.
    for(int u=0;u<n;u++) if(std::popcount(h&A[u])>=3) return true;
    U remaining=255;
    while(remaining) {
        U comp=U(1)<<std::countr_zero(remaining);
        while(true) {
            U old=comp;
            for(U q=old;q;q&=q-1) {
                int j=std::countr_zero(q);
                for(U b=h&A[j];b;b&=b-1) {
                    int k=std::countr_zero(b);
                    comp|=U(1)<<(L[k]^R[k]^j);
                }
            }
            if(comp==old) break;
        }
        if(comp!=255) {
            bool cycle=true;
            for(U q=comp;q;q&=q-1)
                cycle &= std::popcount(h&A[std::countr_zero(q)])==2;
            if(cycle) return true;
        }
        remaining &= ~comp;
    }
    return false;
}
void dfs(int p,int m,U v,U g,U code) {
    if(m>=2) pathcode[g]=code;
    for(int u=0;u<n;u++) if((v&(U(1)<<u))==0)
        dfs(u,m+1,v|(U(1)<<u),g|(U(1)<<E[p][u]),(code<<3)|U(u));
}
bool solve(U g,int k,std::vector<U>& P) {
    if(!g) return true;
    if(k==0) return false;
    if(auto x=pathcode.find(g);x!=pathcode.end()) {
        P.push_back(g); return true;
    }
    if(k==1 || std::popcount(g)>7*k || fail[k].contains(g)) return false;
    int odd=0, deg[n];
    for(int i=0;i<n;i++) {
        deg[i]=std::popcount(A[i]&g);
        odd+=deg[i]&1;
        if(deg[i]>2*k) return false;
    }
    if(odd>2*k) return false;
    int pivot=-1, high=-1;
    for(U b=g;b;b&=b-1) {
        int j=std::countr_zero(b), score=deg[L[j]]+deg[R[j]];
        if(score>high) pivot=j,high=score;
    }
    int need=std::max(1,std::popcount(g)-7*(k-1));
    for(U p:bucket[pivot]) {
        if(std::popcount(p)<need) break;
        if((p&g)==p&&solve(g^p,k-1,P)) {
            P.push_back(p); return true;
        }
    }
    fail[k].insert(g);
    return false;
}
int main() {
    int j=0;
    for(int v=1;v<n;v++) for(int u=0;u<v;u++) {
        E[v][u]=E[u][v]=j; L[j]=u; R[j]=v;
        A[u]|=U(1)<<j; A[v]|=U(1)<<j; j++;
    }
    for(int t=0;t<2;t++) {
        int p[n];
        for(int v=0;v<n;v++) p[v]=t==0?(v<2?v^1:v):(v+1)%n;
        for(int block=0;block<4;block++) for(U bits=0;bits<128;bits++)
          for(U b=bits;b;b&=b-1) {
            int m=block*7+std::countr_zero(b);
            perms[t][block][bits]|=U(1)<<E[p[L[m]]][p[R[m]]];
          }
    }
    for(int v=0;v<n;v++) dfs(v,1,U(1)<<v,0,8+U(v)); // 1 marker bit isolates leading zero labels
    for(auto [g,code]:pathcode) for(U b=g;b;b&=b-1) bucket[std::countr_zero(b)].push_back(g);
    for(auto& row:bucket) std::sort(row.begin(),row.end(),[](U a,U b) {
        return std::popcount(a)!=std::popcount(b)?std::popcount(a)>std::popcount(b):a<b;
    });
    std::vector<uint64_t> done(total/64);
    auto add=[&](U g) {
        auto &a=done[g>>6]; auto b=uint64_t(1)<<(g&63);
        if(a&b) return false;
        a|=b; return true;
    };
    uint64_t coverage=0, con_labelled=0, leaf_labelled=0;
    int reps=0,con=0,leaf=0,minima[5]={};
    for(U g=0;g<total;g++) if(add(g)) {
        orbits.clear(); orbits.push_back(g);
        for(size_t u=0;u<orbits.size();u++) for(int t=0;t<2;t++) {
            U h=shift(orbits[u],t);
            if(add(h)) orbits.push_back(h);
        }
        coverage+=orbits.size(); reps++;
        if(reach(g)!=255) {
            std::printf("%07x %zu 0 0\n",g,orbits.size());
            continue;
        }
        con++; con_labelled+=orbits.size();
        bool in=h3complement(g);
        if(in) {
            int maxd=0; for(int v=0;v<n;v++) maxd=std::max(maxd,std::popcount(g&A[v]));
            in=maxd>=3;
        }
        if(in) leaf++,leaf_labelled+=orbits.size();
        std::vector<U> P;
        int p=1;
        while(p<=4&&!solve(g,p,P)) p++;
        if(p>4) { std::fprintf(stderr,"No certificate: %x\n",g); return 1; }
        assert(int(P.size())==p);
        minima[p]++;
        std::printf("%07x %zu %d %d",g,orbits.size(),int(in),p);
        U union_mask=0;
        for(U h:P) {
            assert((union_mask&h)==0);
            union_mask |= h;
            std::printf(" %x",pathcode.at(h));
        }
        assert(union_mask==g);
        std::puts("");
    }
    assert(coverage==total);
    std::fprintf(stderr,"all orbits %d; labelled masks %llu; connected orbits %d (%llu labelled); literal H3 orbits %d (%llu labelled)\n",
        reps,(unsigned long long)coverage,con,(unsigned long long)con_labelled,leaf,(unsigned long long)leaf_labelled);
    std::fprintf(stderr,"exact path numbers 1–4: %d %d %d %d\n",minima[1],minima[2],minima[3],minima[4]);
}
