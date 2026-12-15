#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <numeric>
using namespace std;
constexpr int LIMIT=100000;
bool prime(int p){
    if(p<2)return false;
    for(int i=2;i*i<=p;i++)if(p%i==0)return false;
    return true;
}
int seventh(int x,int p){
    int a=x*x%p;
    return (a*a%p)*(a*x%p)%p;
}
// row[(g mod p)*p+(h mod p)] lists the permitted shifts modulo p.
struct Field {
    int p;
    vector<unsigned char> table;
    long long killed=0;
    explicit Field(int p):p(p),table(p*p*p,0){
       vector<vector<pair<int,int>>> B(p);
       for(int g=0;g<p;g++)for(int x=0;x<p;x++)
         B[(seventh(x+g,p)-seventh(x,p)+p)%p].emplace_back(g,x);
       for(auto &w:B)for(auto [g,x]:w)for(auto [h,y]:w)
         table[(g*p+h)*p+((y+p-x)%p)]=1;
    }
    const unsigned char *row(int g,int h) const {return table.data()+(g%p*p+h%p)*p;}
};
int code[LIMIT+1],unit[LIMIT+1];
int main(){
  vector<Field> fields;
  for(int p=11;p<=101;p++)if(prime(p))fields.emplace_back(p);
  vector<int> residual(LIMIT+1);
  iota(residual.begin(),residual.end(),0);
  for(int p=2;p<=LIMIT;p++)if(p%7!=1&&prime(p)){
     for(int i=p;i<=LIMIT;i+=p){
       while(residual[i]%p==0)residual[i]/=p;
     }
  }
  for(int i=1;i<=LIMIT;i++){code[i]=i;int n=i;while(n%3==0)n/=3;unit[i]=n%3;}
  for(int i=1;i<=LIMIT;i++){
     code[i]=i/residual[i];
     for(int p:{2,3,5}){int z=p*p*p;z*=z;while(code[i]%z==0)code[i]/=z;}
  }
  long long pairs=0,triples=0,fallback=0,miss=0,high=0;
  int nover=0,maxp=0;
  for(int d=42;d<LIMIT;d+=42){
    vector<int> a;
    for(int g=d+1;g<=LIMIT;g++){
      int h=g-d;
      if(code[g]!=code[h]||unit[g]!=unit[h])continue;
      a.push_back(g);
    }
    pairs+=a.size();triples+=a.size()*(a.size()+1)/2;
    high=max(high,(long long)a.size());
    for(size_t i=0;i<a.size();i++){
      int g=a[i],h=g-d;
      const unsigned char *row[32];int p[32],ix[32],k=0;
      for(int m=0;m<(int)fields.size();m++){
         auto& f=fields[m];if(d%f.p==0)continue;
         row[k]=f.row(g,h);p[k]=f.p;ix[k]=m;k++;
      }
      for(size_t j=i;j<a.size();j++){
         int G=a[j];int l=0;
         while(l<k&&row[l][G%p[l]])l++;
         if(l<k){fields[ix[l]].killed++;continue;}
         ++fallback;
         bool found=false;
         for(int q=103;q<=3001;q++)if(prime(q)&&d%q){
           bool possible=false;
           int x0=g%q,x1=G%q,x2=(G+h)%q;
           for(int x=0;x<q;x++)if((seventh(x+x0,q)+seventh(x+x1,q)-seventh(x,q)-seventh(x+x2,q))%q==0){
                possible=true;break;
           }
           if(!possible){found=true;maxp=max(maxp,q);break;}
         }
         if(!found){printf("unresolved g=%d h=%d G=%d\n",g,h,G);miss++;if(miss>20)return 2;}
      }
    }
    if(d%21000==0){printf("d=%d pairs=%lld triples=%lld fallback=%lld\n",d,pairs,triples,fallback);fflush(stdout);}
    nover++;
  }
  for(auto& f:fields)printf("q=%d : %lld\n",f.p,f.killed);
  printf("limit=%d buckets=%d maxwidth=%lld pairs=%lld triples=%lld fallback=%lld maxq=%d unresolved=%lld\n",LIMIT,nover,high,pairs,triples,fallback,maxp,miss);
  return miss?1:0;
}
