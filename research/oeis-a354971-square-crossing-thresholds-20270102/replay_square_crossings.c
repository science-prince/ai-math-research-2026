/* Independent double-block implementation. No bit masks or C++ audit state. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum {B=500003, Q=304, K=Q*Q};
static uint32_t history[2][B], freq[B], seen_first[K+1], seen_peak[K+1], qOf[K+1];
static uint64_t time_first[K+1];
static uint32_t last=0,peak=1,longest=1,run=1,left=K-1,group_rem[Q+1];
static uint64_t runbegin=2,runwitness=1,peakAt=1;
static uint64_t digest=0;
#define MULT UINT64_C(2862933555777941757)
#define INC UINT64_C(3037000493)
static void put(uint64_t n, uint32_t x){
  digest=digest*MULT+(n^x)+INC;
}
int main(int argc,char**argv){
  if(argc!=2)return 2;
  uint64_t limit=strtoull(argv[1],NULL,10),base=0,i=0;
  if(limit<3||limit>UINT64_MAX-B)return 2;
  unsigned slot=0;
  history[0][1]=1;
  freq[1]=1;freq[0]=1;
  time_first[1]=1;seen_first[1]=1;
  put(1,1);put(2,0);
  for(unsigned q=1;q<=Q;++q){
    group_rem[q]=2*q-1;
    for (unsigned m=(q-1)*(q-1)+1;m<=q*q;++m)qOf[m]=q;
  }
  group_rem[1]=0;
  for(uint64_t n=3;n<=limit;){
    const unsigned begin=(n>base)?(unsigned)(n-base):0;
    for(unsigned s=begin;s<B&&n<=limit;++s,++n){
      const uint32_t old=last;
      if((uint64_t)old+1>=n||old+1>=B)return 4;
      int ptr=(int)s-(int)old-1;
      unsigned bank=(ptr>=0)?slot:(1-slot);
      if(ptr<0)ptr+=B;
      const uint32_t query=history[bank][ptr];
      if(query>=B)return 5;
      const uint32_t value=freq[query];
      if(value==0||value>=B||freq[value]==UINT32_MAX)return 5;
      if(value<=K&&!seen_first[value]){
        seen_first[value]=1;
        time_first[value]=n;seen_peak[value]=peak;
        --left;
        const unsigned q=qOf[value];
        if(q>=4&&peak>=4*q*q){
          printf("threshold_failed %" PRIu32 " %" PRIu64 " q %u old_peak %" PRIu32 "\n",
                         value,n,q,peak);
          return 6;
        }
        --group_rem[q];
      }
      if(value>peak){peak=value;peakAt=n;}
      if(value!=old){run=1;runbegin=n;}else ++run;
      if(run>longest){longest=run;runwitness=runbegin;}
      history[slot][s]=value;
      last=value;i=n;++freq[value];put(n,value);
      if(!left)goto done;
    }
    slot=1-slot;base+=B;
  }
done:
  printf("final %" PRIu64 " max %" PRIu32 " record_index %" PRIu64
         " missing %" PRIu32 " violations 0 longest_run %" PRIu32
         " run_start %" PRIu64 " all_digest %" PRIx64 "\n",
         i,peak,peakAt,left,longest,runwitness,digest);
  uint64_t wDigest=0;
  for(unsigned q=1;q<=Q;++q){
    uint64_t time=0;unsigned before=0,v=0;
    for(unsigned m=(q-1)*(q-1)+1;m<=q*q;++m)if(seen_first[m]){
      wDigest=wDigest*MULT+((time_first[m]<<18)^m)+INC;
      if(time_first[m]>time){time=time_first[m];v=m;}
      if(seen_peak[m]>before)before=seen_peak[m];
    }
    printf("q %u last_first %" PRIu64 " witness %u max_prior %u unobserved %u\n",
           q,time,v,before,group_rem[q]);
  }
  printf("first_witness_digest %" PRIx64 "\n",wDigest);
  return left?3:0;
}
