#define SMOOTH_LIBRARY
#include "smooth.cpp"
#include <cuda.h>
#include <nvrtc.h>
#include <fstream>
#include <sstream>
#include <tuple>
#include <memory>
static constexpr L DIV=10000000LL;
struct V {I y,w,s;};
struct DeviceTask {V g[65];I t,d,limit,wL,wT;};
struct Tile {I id,begin,end;};
struct Item {U code;I weight,pad;};
struct Hit {I id,left;U right;};
struct Rep {U x;L c;int t,freeid;};
static_assert(sizeof(DeviceTask)==800&&sizeof(Tile)==12&&sizeof(Item)==16&&sizeof(Hit)==16);
static void ck(CUresult ret){if(ret!=CUDA_SUCCESS){const char *s;cuGetErrorString(ret,&s);fprintf(stderr,"driver %d %s\n",ret,s);abort();}}
static void rtc(nvrtcResult ret){if(ret!=NVRTC_SUCCESS){fprintf(stderr,"nvrtc %s\n",nvrtcGetErrorString(ret));abort();}}
static CUdeviceptr mem(size_t size){CUdeviceptr u;ck(cuMemAlloc(&u,size));return u;}
template<class T>void upload(CUdeviceptr a,const vector<T>& b){ck(cuMemcpyHtoD(a,b.data(),b.size()*sizeof(T)));}
static CUfunction fun;
static void start(int device){
  ck(cuInit(0));CUdevice dev;ck(cuDeviceGet(&dev,device));CUcontext ctx;ck(cuDevicePrimaryCtxRetain(&ctx,dev));ck(cuCtxSetCurrent(ctx));
  char gpu[160];ck(cuDeviceGetName(gpu,sizeof gpu,dev));printf("GPU %d %s\n",device,gpu);
  ifstream inp("src/filter.cu");assert(inp);stringstream ss;ss<<inp.rdbuf();
  nvrtcProgram prog;rtc(nvrtcCreateProgram(&prog,ss.str().c_str(),"filter.cu",0,nullptr,nullptr));
  const char* args[]={"--gpu-architecture=sm_120","--std=c++17","-O3"};
  nvrtcResult r=nvrtcCompileProgram(prog,2,args);
  size_t z;rtc(nvrtcGetProgramLogSize(prog,&z));vector<char> log(z);rtc(nvrtcGetProgramLog(prog,log.data()));if(z>1)fprintf(stderr,"%s\n",log.data());
  rtc(r);rtc(nvrtcGetCUBINSize(prog,&z));vector<char> data(z);rtc(nvrtcGetCUBIN(prog,data.data()));rtc(nvrtcDestroyProgram(&prog));
  CUmodule module;ck(cuModuleLoadData(&module,data.data()));ck(cuModuleGetFunction(&fun,module,"filter"));
  int regs,shared,active;
  ck(cuFuncGetAttribute(&regs,CU_FUNC_ATTRIBUTE_NUM_REGS,fun));ck(cuFuncGetAttribute(&shared,CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES,fun));
  ck(cuOccupancyMaxActiveBlocksPerMultiprocessor(&active,fun,512,0));
  printf("NVRTC regs=%d shared=%d blocksPerSM=%d\n",regs,shared,active);
}
static inline I mass(L x){assert(x>=0&&x/DIV<0xffffffffu);return x/DIV;}
static int mincost[32];
static vector<Item> pool;
static pair<I,I> limits[32];
static void emit(int i,int r,L w,L maxc,U code){
  if(i==r){
    assert(pool.size()<size_t(900000000));pool.push_back({code,mass(w),0});return;
  }
  emit(i+1,r,w,maxc,code);
  L v=cost[B+i]+w;
  if(v>maxc)return;
  U inc=U((int[]){1,3,9,27}[i%4])<<(8*(i/4));
  emit(i+1,r,v,maxc,code+inc);
  emit(i+1,r,v,maxc,code+2*inc);
}
static void setup(){
  L c=C;
  for(int a=0;a<=B&&c>=0;a++){
    int t=(n-1+a)/2-B+G;
    assert(t>=7&&t<=31&&B+t<n);
    if(!limits[t].second){
      I lo=pool.size();
      emit(0,t-7,0,c,0);
      I hi=pool.size();limits[t]={lo,hi};
      sort(pool.begin()+lo,pool.end(),[](Item a,Item b){return a.weight<b.weight;});
      printf("POOL t=%d prefix_omitted_min=%d count=%u\n",t,a,hi-lo);
    }
    if(a<B)c-=cost[B-a-1];
  }
}
static inline V devword(Word z){return {I(z.y),I(z.w),z.s};}
static constexpr I BATCH=16384, CAP=1<<22;
static int width=16384;
struct Batch {
  vector<DeviceTask> ts;vector<Tile> tiles;vector<Rep> owners;
  void add(U low,L c,Stats& s){
    s.prefix++;
    int t=(n-1+pop(low))/2-B+G;
    Basis b;b.set(low,t);
    if(b.f)s.rankloss++;
    auto [lo,high]=limits[t];I limit=mass(c);
    I hi=upper_bound(pool.begin()+lo,pool.begin()+high,limit,[](I x,Item y){return x<y.weight;})-pool.begin();
    assert(hi>lo&&t<=31);
    if(b.d>8){
      for(int k=0;k<=1;k++){
        int h=(t+1-k)/2;
        if(table[k][h].empty())prepare(k,h);
      }
      Workspace w;
      --s.prefix; if(b.f)--s.rankloss; w.solve(low,c,s);
      s.vanish++;return;
    }
    DeviceTask task={};task.t=t;task.d=b.d;task.limit=limit;task.wL=mass(cost[B+t-1]);task.wT=mass(cost[n-1]);
    assert(task.wL&&task.wT&&task.wL<0xffffffffu/64);
    for(int i=0;i<t;i++){
      task.g[2*i+1]=devword(b.col[i+1]);task.g[2*i+2]=devword(b.col[i+1]^b.col[t+i+1]);
    }
    for(int a=0;a<(1<<b.f);a++){
      Word w=b.col[0];for(I i=a;i;i&=i-1)w=w^b.extra[ctz(i)];
      task.g[0]=devword(w);
      I id=ts.size();ts.push_back(task);owners.push_back({low,c,t,a});
      for(I i=lo;i<hi;i+=width)tiles.push_back({id,i,min(i+I(width),hi)});
      s.probes+=hi-lo;
    }
  }
};
static CUdeviceptr dt,di,dp,dh,dn,dc;
static void gather(const Batch& b,Hit r,Stats& s){
  assert(r.id<b.owners.size());
  auto [low,c,t,freeid]=b.owners[r.id];Basis a;a.set(low,t);
  Word z=a.col[0];for(I i=freeid;i;i&=i-1)z=z^a.extra[ctz(i)];
  U x=0;
  for(int i=0;i<t;i++){
    I pow3[]={1,3,9,27,81,243,729};
    I trit=(i<t-7?I((r.right>>(8*(i/4)))&255)/pow3[i%4]:r.left/pow3[i-(t-7)])%3;
    if(trit){z=z^a.col[1+i];x|=bit(i);}
    if(trit==2)z=z^a.col[1+t+i];
  }
  assert(z.s==0&&!(I(z.w)&~I(z.y)));
  if(z.w&~z.y)return;
  check(low|(W(x)<<B)|(W(z.y)<<(B+t)),s);
}
static double launchsec=0,computesec=0;
static void launch(Batch& b,Stats& s){double a0=now();
  if(b.tiles.empty())return;
  assert(b.ts.size()<=BATCH*2&&b.tiles.size()<=CAP);
  upload(dt,b.ts);upload(di,b.tiles);
  ck(cuMemsetD32(dn,0,2));ck(cuMemsetD32(dc,0,2));
  I m=CAP;void* args[]={&dt,&di,&dp,&dh,&dn,&m,&dc};
  double a1=now();ck(cuLaunchKernel(fun,b.tiles.size(),1,1,512,1,1,0,nullptr,args,nullptr));
  ck(cuCtxSynchronize());computesec+=now()-a1;U len,z;
  ck(cuMemcpyDtoH(&len,dn,8));ck(cuMemcpyDtoH(&z,dc,8));assert(len<=CAP);
  vector<Hit> hits(len);if(len)ck(cuMemcpyDtoH(hits.data(),dh,len*sizeof(Hit)));
  s.pairs+=z;s.light+=len;s.make+=U(2187)*b.tiles.size();
  for(Hit h:hits)gather(b,h,s);
  launchsec+=now()-a0;b.ts.clear();b.owners.clear();b.tiles.clear();
}

// A prefix is owned by the serial number of its intersection with [0,cut).
static void visit(int j,U x,L c,Batch& b,Stats& s){
  b.add(x,c,s);
  if(b.ts.size()>=BATCH||b.tiles.size()>=120000)launch(b,s);
  for(int i=B-1;i>=j&&cost[i]<=c;i--)visit(i+1,x|bit(i),c-cost[i],b,s);
}
int main(int argc,char**argv){
  if(argc<9||argc>12){fprintf(stderr,"maxPrime B G cut gpu first end nshard [target_num target_den [tile]]\n");return 2;}
  int bound=atoi(argv[1]); B=atoi(argv[2]);G=atoi(argv[3]);cut=atoi(argv[4]);int gpu=atoi(argv[5]);sid=atoi(argv[6]);endsh=atoi(argv[7]);shards=atoi(argv[8]);
  int num=argc>=11?atoi(argv[9]):2,den=argc>=11?atoi(argv[10]):1;
  if(argc>11)width=atoi(argv[11]);
  init(bound,num,den);double t0=now(),tick=t0;
  assert(n>0&&C>=0&&B>=cut&&B<64&&sid>=0&&sid<endsh&&endsh<=shards&&width>=512);
  printf("BEGIN gpu=%d max=%d target=%d/%d budget=%ld cut=%d B=%d G=%d tile=%d\n",gpu,bound,num,den,C,cut,B,G,width);fflush(stdout);
  start(gpu);setup();
  dp=mem(pool.size()*sizeof(Item));upload(dp,pool);
  dt=mem(2*BATCH*sizeof(DeviceTask));di=mem(CAP*sizeof(Tile));dh=mem(CAP*sizeof(Hit));dn=mem(8);dc=mem(8);
  collect(0,0,C);
  auto full=move(tasks);tasks.clear();
  for(size_t i=0;i<full.size();i++){
    int id=i%shards;if(id>=sid&&id<endsh)tasks.push_back(full[i]);
  }
  printf("TASKS all=%zu selected=%zu right_table=%zu\n",full.size(),tasks.size(),pool.size());fflush(stdout);
  Stats s;
  Batch b;
  for(size_t k=0;k<tasks.size();k++){
    auto z=tasks[k];visit(cut,z.mask,z.c,b,s);++s.roots;
    if(now()-tick>=30){launch(b,s);tick=now();output("PROGRESS",s,tick-t0);}
  }
  launch(b,s);ck(cuCtxSynchronize());
  assert(s.roots==tasks.size());
  printf("STAGES gpu=%.4f launch=%.4f fallback=%lu\n",computesec,launchsec,s.vanish);output("DONE",s,now()-t0);
}
