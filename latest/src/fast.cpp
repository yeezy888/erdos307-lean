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
struct Rep {U x;int t; Word col[63];};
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
static void build_pool(int r,L c){
  vector<Block> keys;
  U count=0;
  auto visit=[&](auto&& self,int k,I mask,L w)->void{
    keys.push_back({w,mask});count+=bit(pop(mask));
    for(int i=r-1;i>=k&&w+cost[B+i]<=c;--i)self(self,i+1,mask|(1u<<i),w+cost[B+i]);
  };
  visit(visit,0,0,0);
  assert(count+pool.size()<900000000);
  sort(keys.begin(),keys.end(),[](const Block& x,const Block& y){return x.w<y.w;});
  size_t base=pool.size();pool.resize(base+count);
  for(const Block& blk:keys){
    U code=0;int m=0;U inc[24];I pow3[]={1,3,9,27};
    for(I z=blk.m;z;z&=z-1){int i=ctz(z);U u=U(pow3[i%4])<<(8*(i/4));code+=u;inc[m++]=u;}
    pool[base]={code,mass(blk.w),0};size_t n=1;
    for(int i=0;i<m;i++){
      for(size_t j=0;j<n;j++){
        auto item=pool[base+j];item.code+=inc[i];pool[base+n+j]=item;
      }
      n*=2;
    }
    base+=n;
  }
  assert(base==pool.size());
}
static void setup(){
  L c=C;
  for(int a=0;a<=B&&c>=0;a++){
    int t=(n-1+a)/2-B+G;
    assert(t>=7&&t<=31&&B+t<n);
    if(!limits[t].second){
      I lo=pool.size();
      build_pool(t-7,c);
      I hi=pool.size();limits[t]={lo,hi};
      
      printf("POOL t=%d prefix_omitted_min=%d count=%u\n",t,a,hi-lo);
    }
    if(a<B)c-=cost[B-a-1];
  }
}
static inline V devword(Word z){return {I(z.y),I(z.w),z.s};}
static constexpr I BATCH=8192, CAP=1<<22;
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
        {
          #pragma omp critical(prepare_table)
          { if(table[k][h].empty())prepare(k,h); }
        }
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
      I id=ts.size();ts.push_back(task);owners.emplace_back(); auto &u=owners.back();
      u.x=low;u.t=t;u.col[0]=w;for(int i=1;i<=2*t;i++)u.col[i]=b.col[i];
      for(I i=lo;i<hi;i+=width)tiles.push_back({id,i,min(i+I(width),hi)});
      s.probes+=hi-lo;
    }
  }
};
static CUdeviceptr dt,di,dp,dh,dn,dc;
static void gather(const Batch& b,Hit r,Stats& s){
  assert(r.id<b.owners.size());
  const auto& a=b.owners[r.id];U low=a.x;int t=a.t;
  Word z=a.col[0];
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
  size_t i=0, chunk=65536;
  while(i<b.tiles.size()){
    size_t length=min(chunk,b.tiles.size()-i);
    ck(cuMemsetD32(dn,0,2));ck(cuMemsetD32(dc,0,2));
    CUdeviceptr base=di+i*sizeof(Tile);
    I m=CAP;void* args[]={&dt,&base,&dp,&dh,&dn,&m,&dc};
    double a1=now();ck(cuLaunchKernel(fun,length,1,1,512,1,1,0,nullptr,args,nullptr));
    ck(cuCtxSynchronize());computesec+=now()-a1;U len,z;
    ck(cuMemcpyDtoH(&len,dn,8));ck(cuMemcpyDtoH(&z,dc,8));
    if(len>CAP){
      assert(length>1);
      chunk=length/2;
      printf("retry tiles=%zu hits=%lu chunk=%zu\n",length,len,chunk);
      continue;
    }
    vector<Hit> hits(len);if(len)ck(cuMemcpyDtoH(hits.data(),dh,len*sizeof(Hit)));
    s.pairs+=z;s.light+=len;s.make+=U(2187)*length;
    for(Hit h:hits)gather(b,h,s);
    i+=length;
  }
  launchsec+=now()-a0;b.ts.clear();b.owners.clear();b.tiles.clear();
}

// A prefix is owned by the serial number of its intersection with [0,cut).
static void visit(int j,U x,L c,vector<Root>& entries){
  entries.push_back({x,c});
  for(int i=B-1;i>=j&&cost[i]<=c;i--)visit(i+1,x|bit(i),c-cost[i],entries);
}
static void flush(vector<Root>& entries, Stats& s){
  constexpr int partitions=8;
  static Batch parts[partitions], merged;
  Stats tmp[partitions]={};
  for(size_t i=0;i<entries.size();i+=BATCH){
    size_t length=min<size_t>(BATCH,entries.size()-i);
    #pragma omp parallel for schedule(static) num_threads(partitions)
    for(int j=0;j<partitions;j++){
      auto &a=parts[j];
      a.owners.clear();a.ts.clear();a.tiles.clear();
      for(size_t z=j;z<length;z+=partitions){
        Root u=entries[i+z];a.add(u.mask,u.c,tmp[j]);
      }
    }
    for(int j=0;j<partitions;j++){
      auto &a=parts[j];
      if(merged.tiles.size()+a.tiles.size()>CAP||merged.ts.size()+a.ts.size()>2*BATCH)launch(merged,s);
      I first=merged.ts.size();
      for(auto v:a.tiles){v.id+=first;merged.tiles.push_back(v);}
      merged.ts.insert(merged.ts.end(),a.ts.begin(),a.ts.end());
      merged.owners.insert(merged.owners.end(),a.owners.begin(),a.owners.end());
    }
    launch(merged,s);
  }
  for(const auto &z:tmp)s.add(z);
  entries.clear();
}
int main(int argc,char**argv){
  if(argc<9||argc>12){fprintf(stderr,"maxPrime B G cut gpu first end nshard [target_num target_den [tile]]\n");return 2;}
  int bound=atoi(argv[1]); B=atoi(argv[2]);G=atoi(argv[3]);cut=atoi(argv[4]);int gpu=atoi(argv[5]);sid=atoi(argv[6]);endsh=atoi(argv[7]);shards=atoi(argv[8]);
  int num=argc>=11?atoi(argv[9]):2,den=argc>=11?atoi(argv[10]):1;
  if(argc>11)width=atoi(argv[11]);
  init(bound,num,den);double t0=now(),tick=t0;
  assert(n>0&&C>=0&&B>=cut&&B<64&&sid>=0&&sid<endsh&&endsh<=shards&&width>=512);
  printf("BEGIN order=cost gpu=%d max=%d target=%d/%d budget=%ld cut=%d B=%d G=%d tile=%d\n",gpu,bound,num,den,C,cut,B,G,width);fflush(stdout);
  start(gpu);setup();
  dp=mem(pool.size()*sizeof(Item));upload(dp,pool);
  dt=mem(2*BATCH*sizeof(DeviceTask));di=mem(CAP*sizeof(Tile));dh=mem(CAP*sizeof(Hit));dn=mem(8);dc=mem(8);
  collect(0,0,C);
  auto full=move(tasks);tasks.clear();
  sort(full.begin(),full.end(),[](Root x,Root y){return x.c!=y.c ? x.c>y.c : x.mask<y.mask;});
  for(size_t i=0;i<full.size();i++){
    int id=i%shards;if(id>=sid&&id<endsh)tasks.push_back(full[i]);
  }
  printf("TASKS all=%zu selected=%zu right_table=%zu\n",full.size(),tasks.size(),pool.size());fflush(stdout);
  Stats s;
  vector<Root> b;
  for(size_t k=0;k<tasks.size();k++){
    auto z=tasks[k];visit(cut,z.mask,z.c,b);++s.roots;if(b.size()>=BATCH)flush(b,s);
    if(now()-tick>=30){flush(b,s);tick=now();output("PROGRESS",s,tick-t0);}
  }
  flush(b,s);ck(cuCtxSynchronize());
  assert(s.roots==tasks.size());
  printf("STAGES gpu=%.4f launch=%.4f fallback=%lu\n",computesec,launchsec,s.vanish);output("DONE",s,now()-t0);
}
