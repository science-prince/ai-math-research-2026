/* OEIS A354971 / bounded square-coverage audit.
   Replays from the published seeds. Space is independent of index. */
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <cstdio>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>

constexpr unsigned Q=448, M=Q*Q;
constexpr uint32_t K=1u<<20, MASK=K-1;
std::array<uint32_t,K> buf{}, cnt{};
std::array<uint64_t,M+1> first{};
std::array<uint32_t,M+1> recordBefore{};
std::array<unsigned,M+1> group{};
constexpr uint64_t MULT=2862933555777941757ull, INC=3037000493ull;
uint64_t digest=0;

static void include(uint64_t n, uint32_t v) {
  digest=digest*MULT+(uint64_t(v)^n)+INC;
}
int main(int argc,char **argv) try {
  if(argc!=3) throw std::runtime_error("usage: check_square_crossings INDEX_CAP CHECKPOINT_PATH");
  const std::string cp=argv[2];
  const uint64_t maxIndex=std::stoull(argv[1]);
  if(maxIndex<3||maxIndex==std::numeric_limits<uint64_t>::max())
    throw std::runtime_error("index cap outside checked range");
  for(unsigned q=1;q<=Q;q++)
    for(unsigned m=(q-1)*(q-1)+1;m<=q*q;m++)group[m]=q;
  buf[1]=1; first[1]=1; cnt[1]=1; cnt[0]=1;
  include(1,1); include(2,0);
  uint32_t record=1,prev=0,last=0,longest=1,run=1;
  uint64_t runStart=2,nhe=2,runStartLongest=1,nAtMax=1;
  unsigned missing=M-1,due=4,violations=0;
  // The C replay always starts from the published seeds independently.
  auto xfer = [&](auto& h,auto process) {
    auto item=[&](auto& v){process(h,reinterpret_cast<char*>(&v),sizeof v);};
    uint64_t magic=0x2027010203549711ull;
    uint32_t qpin=Q;
    item(magic);item(qpin);
    if(magic!=0x2027010203549711ull||qpin!=Q)throw std::runtime_error("wrong checkpoint scope");
    item(nhe);item(record);item(nAtMax);item(prev);item(last);item(longest);item(run);
    item(runStart);item(runStartLongest);item(missing);item(due);item(violations);item(digest);
    item(buf);item(cnt);item(first);item(recordBefore);
    if(!h)throw std::runtime_error("checkpoint I/O");
  };
  if(std::ifstream previous(cp,std::ios::binary);previous){
    xfer(previous,[](auto& h,char* a,size_t b){h.read(a,b);});
    if(previous.peek()!=EOF||nhe<3||nhe>maxIndex||prev>=K||record>=K)
      throw std::runtime_error("checkpoint appears invalid");
    std::cout << "resumed " << nhe << " " << std::hex << digest << std::dec << "\\n";
  }
  const uint64_t tick=50'000'000;
  for(uint64_t i=nhe+1;i<=maxIndex;i++){
    const uint64_t back=uint64_t(prev)+1;
    if(back>=K||back>=i) throw std::runtime_error("invalid history length");
    const uint32_t x=buf[(i-back)&MASK], v=cnt[x];
    if(!v||v>=K||v==std::numeric_limits<uint32_t>::max()||cnt[v]==std::numeric_limits<uint32_t>::max())
      throw std::runtime_error("range of value or counter exceeded");
    if(v<=M&&!first[v]){
      first[v]=i;
      recordBefore[v]=record;
      --missing;
      if(group[v]>=4&&record>=4u*group[v]*group[v]){
        if(violations<24)std::cout<<"failed_before_first "<<v<<" "<<i<<" record "<<record<<"\n";
        ++violations;
      }
    }
    if(v>record){
      record=v;nAtMax=i;
      while(due<=Q&&uint64_t(record)>=4ull*due*due){
        for(unsigned m=(due-1)*(due-1)+1;m<=due*due;m++)
          if(!first[m])throw std::runtime_error("refuted first-crossing coverage m="+std::to_string(m)+
                " at i="+std::to_string(i));
        ++due;
      }
    }
    if(v==last)++run;
    else{run=1;runStart=i;}
    if(run>longest){longest=run;runStartLongest=runStart;}
    buf[i&MASK]=v;
    ++cnt[v];prev=v;last=v;nhe=i;include(i,v);
    if(i%tick==0)std::cout<<"progress "<<i<<" "<<record<<" "<<missing<<" "<<longest<<" "<<
      std::hex<<digest<<std::dec<<"\n"<<std::flush;
    if(i%1000000000ull==0){
      std::ofstream ff(cp+".tmp",std::ios::binary|std::ios::trunc);
      xfer(ff,[](auto& h,char* a,size_t b){h.write(a,b);});
      ff.close();
      if(!ff||std::rename((cp+".tmp").c_str(),cp.c_str()))throw std::runtime_error("checkpoint replace failed");
    }
    if(!missing)break;
  }
  std::cout<<"final "<<nhe<<" max "<<record<<" record_index "<<nAtMax<<" missing "<<missing<<
    " violations "<<violations<<" longest_run "<<longest<<" run_start "<<runStartLongest<<
    " all_digest "<<std::hex<<digest<<std::dec<<"\n";
  uint64_t wDigest=0;
  for(unsigned q=1;q<=Q;q++){
    uint64_t lastSeen=0;
    unsigned maxBefore=0,w=0,notYet=0;
    for(unsigned m=(q-1)*(q-1)+1;m<=q*q;m++){
      if(!first[m]){++notYet;continue;}
      wDigest=wDigest*MULT+((first[m]<<18)^m)+INC;
      if(first[m]>lastSeen){lastSeen=first[m];w=m;}
      if(recordBefore[m]>maxBefore)maxBefore=recordBefore[m];
    }
    std::cout<<"q "<<q<<" last_first "<<lastSeen<<" witness "<<w<<" max_prior "<<maxBefore<<
      " unobserved "<<notYet<<"\n";
  }
  std::cout<<"first_witness_digest "<<std::hex<<wDigest<<std::dec<<"\n";
  return (missing||violations)?3:0;
} catch(const std::exception& e){
  std::cerr<<"checked_audit_failed: "<<e.what()<<"\n";
  return 1;
}
