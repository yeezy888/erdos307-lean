// NVRTC kernel: exact syndrome joins, filtering only. Every output is retested on host.
typedef unsigned int I;
typedef unsigned long long U;
struct V {I y,w,s;};
struct DeviceTask {
  V g[65];  // g[0]=constant, g[1+2*i],g[2+2*i] for the two nonzero trits
  I t,d,limit,wL,wT;
};
struct Tile {I id,begin,end;};
struct Item {U code; I weight,pad;};
struct Hit {I id,left;U right;};
__device__ __forceinline__ V combine(V a,V b){return {a.y^b.y,a.w^b.w,a.s^b.s};}
extern "C" __global__ void filter(const DeviceTask* tasks, const Tile* tiles,
 const Item* pool, Hit* out,U* len,I maximum,U* total) {
  __shared__ V table[8*81];
  __shared__ I cnt[8*256],offset[256];
  __shared__ I le[2187],ly[2187],lw[2187];
  __shared__ DeviceTask h;
  const Tile job=tiles[blockIdx.x];
  int tx=threadIdx.x,sz=blockDim.x;
  if(tx<int(sizeof(DeviceTask)/4))((I*)&h)[tx]=((const I*)(tasks+job.id))[tx];
  __syncthreads();
  int H=1<<h.d,r=h.t-7;
  for(int j=tx;j<H*8;j+=sz)cnt[j]=0;
  for(int j=tx;j<8*81;j+=sz){
    int grp=j/81, a=j%81;
    V z={0,0,0};
    for(int k=0;k<4;k++){
      int pos=(grp<6?4*grp:4*(grp-6)+r)+k;
      int trit=a%3; a/=3;
      if(pos<(grp<6?r:int(h.t))&&trit)z=combine(z,h.g[2*pos+trit]);
    }
    table[j]=z;
  }
  __syncthreads();
  I tags[5],ord[5];V zlist[5];
  #pragma unroll
  for(int i=0;i<5;i++){
    int j=tx+512*i;
    if(j<2187){
      V f=combine(table[6*81+j%81],table[7*81+j/81]);
      int m=j,c=0;
      #pragma unroll
      for(int k=0;k<7;k++){c+=m%3!=0;m/=3;}
      zlist[i]=f;tags[i]=8*f.s+c;ord[i]=atomicAdd(cnt+tags[i],1u);
    }
  }
  __syncthreads();
  if(tx<H){
    I x=0;
    #pragma unroll
    for(int i=0;i<8;i++){x+=cnt[8*tx+i];cnt[8*tx+i]=x;}
    offset[tx]=x;
  }
  __syncthreads();
  for(int inc=1;inc<H;inc*=2){
    I dx=(tx<H&&tx>=inc)?offset[tx-inc]:0;
    __syncthreads();
    if(tx<H)offset[tx]+=dx;
    __syncthreads();
  }
  if(tx<H){
    offset[tx]-=cnt[8*tx+7];
  }
  __syncthreads();
  #pragma unroll
  for(int i=0;i<5;i++){
    int j=tx+512*i;
    if(j<2187){
      I tag=tags[i],k=offset[tag/8]+ord[i]+(tag%8?cnt[tag-1]:0);
      V z=zlist[i];ly[k]=z.y;lw[k]=z.w;
      le[k]=j|(tag%8<<16);
    }
  }
  __syncthreads();
  U count=0;
  for(I j=job.begin+tx;j<job.end;j+=sz){
    const Item a=pool[j];
    V q=h.g[0];
    #pragma unroll
    for(int i=0;i<6;i++)q=combine(q,table[81*i+((a.code>>(8*i))&255)]);
    I rem=h.limit-a.weight;
    I cap=rem/h.wL;cap=cap>7?7:cap;
    I lo=offset[q.s],hi=lo+cnt[8*q.s+cap];
    count+=hi-lo;
    for(I i=lo;i<hi;i++){
      I y=ly[i]^q.y;
      if(!((lw[i]^q.w)&~y)){
        I z=le[i];
        if((z>>16)*h.wL+__popc(y)*h.wT<=rem){
          U k=atomicAdd(len,1ULL);
          if(k<maximum)out[k]={job.id,z&65535,a.code};
        }
      }
    }
  }
  for(int k=16;k;k>>=1)count+=__shfl_down_sync(0xffffffff,count,k);
  if((tx&31)==0)atomicAdd(total,count);
}
