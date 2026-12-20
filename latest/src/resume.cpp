// CPU tail of an enumeration in the ordering of fast.cpp.
// Each prefix is reconstructed from scratch. No GPU calls.
// Usage: ./resume maxPrime B G cut shard nshard already last threads
#define SMOOTH_LIBRARY
#include "smooth.cpp"
int main(int argc,char**argv){
  if(argc!=10)return 2;
  int bound=atoi(argv[1]); B=atoi(argv[2]);G=atoi(argv[3]);cut=atoi(argv[4]);
  sid=atoi(argv[5]);endsh=sid+1;shards=atoi(argv[6]);
  size_t lo=strtoull(argv[7],nullptr,10),hi=strtoull(argv[8],nullptr,10);
  threads=atoi(argv[9]);
  init(bound,2,1);double t0=now(),tick=t0;
  assert(n>0&&C>=0&&B>=cut&&B<64&&cut>=0&&sid>=0&&sid<endsh&&endsh<=shards&&threads>=1&&threads<=2);
  int maxa=0;L budget=C;
  for(int i=B-1;i>=0&&budget>=cost[i];i--){budget-=cost[i];maxa++;}
  int tmax=(n-1+maxa)/2-B+G;
  assert(tmax<=2*HMAX&&tmax+B<n&&(n-1)/2+G>=B&&G>=0);
  for(int a=0;a<=1;a++)for(int h=0;h<=(tmax+1-a)/2;h++)prepare(a,h);
  collect(0,0,C);
  auto full=move(tasks);tasks.clear();
  sort(full.begin(),full.end(),[](Root x,Root y){return x.c!=y.c ? x.c>y.c : x.mask<y.mask;});
  size_t got=0;
  for(size_t i=0;i<full.size();i++){
    if(int(i%shards)!=sid)continue;
    if(lo<=got&&got<hi)tasks.push_back(full[i]); ++got;
  }
  assert(lo<hi&&hi<=got&&tasks.size()==hi-lo);
  printf("BEGIN order=cost max=%d budget=%ld cut=%d threads=%d tmax=%d all=%zu selected=%zu lo=%zu hi=%zu\n",
          bound,C,cut,threads,tmax,full.size(),got,lo,hi);fflush(stdout);
  Stats total;
  // A prefix in the progress report has finished all of its descendants.
  // Only the DONE line, not the order of in-flight OpenMP tasks, certifies a segment.
  #pragma omp parallel num_threads(threads)
  {
    Workspace ws;
    #pragma omp for schedule(dynamic,32)
    for(size_t k=0;k<tasks.size();k++){
      auto z=tasks[k];Stats ss;ss.roots++;
      ws.traverse(cut,z.mask,z.c,ss);
      #pragma omp critical(print307)
      {
        total.add(ss);
        if(now()-tick>120){tick=now();output("PROGRESS",total,tick-t0);}
      }
    }
  }
  assert(total.roots==tasks.size());
  output("DONE",total,now()-t0);
}
