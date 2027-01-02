/* Independent DIMACS + positive-hint text LRAT verifier.
   Checks every addition by unit propagation; no SAT solver is called. */
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

struct Clause{std::vector<int> ls;bool active=false;};
std::vector<Clause> db(1);
std::vector<int8_t> value;
std::vector<uint32_t> tag;
uint32_t nonce=0;int vars=0;
uint64_t added=0, deleted=0, hinted=0, propagated=0, checked_lits=0;
bool refuted=false;

static void fail(const std::string&s){throw std::runtime_error(s);}
static void cnf(const std::string& p){
 std::ifstream f(p);if(!f)fail("missing CNF");
 std::string s;
 unsigned want=0,got=0;
 for(;std::getline(f,s);){
  std::istringstream in(s);char lead=0;
  if(!(in>>lead)||lead=='c')continue;
  if(lead=='p'){
   std::string k;if(vars||!(in>>k>>vars>>want)||k!="cnf"||vars<1||!want)fail("CNF header");
   continue;
  }
  if(!vars)fail("CNF missing header");
  std::istringstream lits(s);
  int x;
  Clause hold;hold.active=true;bool end=false;
  while(lits>>x){
   if(!x){end=true;break;}
   if(x>vars||x< -vars)fail("bad CNF literal");
   hold.ls.push_back(x);
  }
  if(!end||lits>>x)fail("bad CNF line");
  if(hold.ls.empty())refuted=true;
  db.push_back(std::move(hold));got++;
 }
 if(got!=want)fail("CNF clause count mismatch");
 value.resize(vars+1);tag.resize(vars+1);
 std::cout<<"CNF variables "<<vars<<" clauses "<<got<<"\n";
}

// 0 means unassigned, 1 true, -1 false.
static int state(int x){
 const int k=std::abs(x);if(k<1||k>vars)fail("literal out of range");
 return tag[k]!=nonce?0:(x>0?value[k]:-value[k]);
}
static bool setTrue(int x){
 const int k=std::abs(x);int v=state(x);
 if(v<0)return false;
 value[k]=x>0?1:-1;tag[k]=nonce;
 return true;
}
static void resize(uint64_t p){
 if(p>10'000'000)fail("unexpected proof index bound");
 if(p>=db.size())db.resize(p+1);
}
static bool lrat(const std::string& p){
 std::ifstream f(p);if(!f)fail("missing LRAT");
 std::string s;
 uint64_t lineno=0,last=db.size()-1;
 try{
  while(std::getline(f,s)){
   lineno++;
   if(s.empty()||s[0]=='c')continue;
   char* h=nullptr;int64_t id=std::strtoll(s.c_str(),&h,10);
   if(id<1||h==s.c_str())fail("bad line identifier");
   while(*h==' '||*h=='\t')++h;
   bool isDel=*h=='d';if(isDel)++h;
   auto next=[&](){
    char* j=nullptr;int64_t v=std::strtoll(h,&j,10);
    if(j==h)fail("missing terminator");
    h=j;return v;
   };
   auto noTrailing=[&](){
    while(*h==' '||*h=='\t'||*h=='\r')++h;
    if(*h)fail("unexpected trailing tokens");
   };
   if(isDel){
    for(int64_t d=next();d;d=next()){
     if(d<1||uint64_t(d)>=db.size()||!db[d].active)fail("invalid deletion");
     std::vector<int>().swap(db[d].ls);db[d].active=false;deleted++;
    }
    noTrailing();continue;
   }
   if(uint64_t(id)<=last)fail("addition identifiers not increasing");
   last=id;resize(id);
   if(++nonce==0)fail("generation index overflow");
   Clause c;c.active=true;bool conflict=false;
   for(int64_t t=next();t;t=next()){
     if(t< -vars||t>vars)fail("invalid proof literal");
     c.ls.push_back(t);if(!setTrue(-t))conflict=true;
   }
   for(int64_t t=next();t;t=next()){
    if(t<1||t>=id||uint64_t(t)>=db.size()||!db[t].active)fail("nonpositive or unavailable RUP hint");
    hinted++;
    if(conflict)continue;
    int free=0;bool ok=false,multiple=false;
    for(int y:db[t].ls){
     checked_lits++;const int z=state(y);
     if(z>0){ok=true;break;}
     if(z==0){if(free&&free!=y)multiple=true;else free=y;}
    }
    if(ok)continue;
    if(multiple)fail("hinted clause is not unit");
    if(free){if(!setTrue(free))fail("unit propagation invariant");propagated++;}
    else conflict=true;
   }
   noTrailing();
   if(!conflict)fail("addition lacks RUP contradiction");
   if(c.ls.empty())refuted=true;
   db[id]=std::move(c);added++;
  }
 }catch(const std::exception&e){std::cerr<<"LRAT line "<<lineno<<": "<<e.what()<<"\n";return false;}
 std::cout<<"additions "<<added<<" deletions "<<deleted<<" hints "<<hinted<<" propagated "<<propagated
          <<" checked_hint_literals "<<checked_lits<<" derived_empty "<<refuted<<"\n";
 return refuted;
}
int main(int argc,char**argv)try{
 if(argc!=3)fail("usage: check_lrat_rup input.cnf input.lrat");
 cnf(argv[1]);return lrat(argv[2])?0:1;
} catch(const std::exception&e){std::cerr<<e.what()<<"\n";return 1;}
