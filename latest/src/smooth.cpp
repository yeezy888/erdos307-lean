// Problem 307: exact enumeration using linear completion with erasures.
// Independent implementation, 2026-12-20. See notes for proof and comparisons.
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>
#include <omp.h>
using namespace std;
using U=uint64_t;
using W=__uint128_t;
using I=uint32_t;
using L=int64_t;
constexpr L SCALE=10000000000000000LL;
constexpr int MAX=126;
constexpr int DMAX=20, HMAX=22;
static inline U bit(int i){return U(1)<<i;}
static inline W bbit(int i){return W(1)<<i;}
static inline int pop(U z){return __builtin_popcountll(z);}
static inline int parity(W z){return __builtin_parityll(U(z)^U(z>>64));}
static inline int ctz(U z){return __builtin_ctzll(z);}
static inline int first(W z){return U(z)?ctz(U(z)):64+ctz(U(z>>64));}
struct Stats {
  U roots=0,prefix=0,make=0,probes=0,pairs=0,light=0,leaves=0,rankloss=0,vanish=0;
  void add(const Stats& s){
    roots+=s.roots;prefix+=s.prefix;make+=s.make;probes+=s.probes;
    pairs+=s.pairs;light+=s.light;leaves+=s.leaves;rankloss+=s.rankloss;vanish+=s.vanish;
  }
};
static int n,B,G,cut,shards,sid,endsh,threads;
static L cost[MAX],C;
static int p[MAX],rhs0[MAX];
static W mat[MAX],mod1,all;
static int nonsq(int a,int q){
  int z=1;
  for(int e=(q-1)/2;e;e>>=1,a=a*a%q) if(e&1)z=z*a%q;
  return z==q-1;
}
static void init(int bound,int num,int den){
  n=0;C=SCALE/2-L(W(SCALE)*num/den);
  for(int i=3;i<=bound;i+=2){
    bool ok=true;for(int k=3;k*k<=i;k+=2)if(i%k==0){ok=false;break;}
    if(!ok)continue;
    assert(n<MAX-1);
    p[n]=i;cost[n]=(SCALE+i-1)/i;C+=cost[n];
    if(i%4==1)mod1|=bbit(n);++n;
  }
  all=bbit(n)-1;
  for(int i=0;i<n;i++){
    for(int j=0;j<n;j++)if(i!=j&&nonsq(p[j]%p[i],p[i]))mat[i]|=bbit(j);
    rhs0[i]=parity(mat[i])^nonsq(2,p[i]);
  }
  mat[n]=mod1;rhs0[n]=parity(mod1);
}
static void check(W x,Stats &stat){
  assert(!(x&~all));
  W inc=x^all;
  if(((pop(U(inc&mod1))+pop(U((inc&mod1)>>64)))&3)!=2)return;
  L rem=C;
  for(W r=x;r;r&=r-1)if((rem-=cost[first(r)])<0)return;
  for(W r=inc;r;r&=r-1){
    int j=first(r);
    if(parity(mat[j]&x)!=rhs0[j])return;
  }
  ++stat.leaves;
  #pragma omp critical(print307)
  {
    printf("LEAF 2");for(int i=0;i<n;i++)if((inc>>i)&1)printf(" %d",p[i]);
    puts("");fflush(stdout);
  }
}
struct Word {
  U y,w;
  I s,x;
  inline Word operator^(const Word& b)const{return {y^b.y,w^b.w,s^b.s,x^b.x};}
};
struct Eq{U y; W v;};
struct Basis{
  Word col[2*HMAX*2+1],extra[64];
  int t,R,d,f;
  // In low rows: enforced, or erased by a 1 in the low omission mask.
  // Middle rows: a slack bit e_i can only be nonzero if x_i=1.
  bool set(U low,int T){
    t=T;int k=B+t;R=n-k;
    assert(t>=0&&t<=HMAX*2&&R>0&&R<=63);
    Eq a[128];int m=0;
    for(int i=0;i<=k;i++){
      if(i<B&&(low&bit(i)))continue;
      int j=i==k?n:i;
      W v=(rhs0[j]^parity(mat[j]&low))|(((mat[j]>>B)&(bbit(t)-1))<<1);
      if(j>=B&&j<k)v|=bbit(j-B+t+1);
      a[m++]={U(mat[j]>>k),v};
    }
    int pivot[64],rank=0,freeCol[64];f=0;
    for(int j=0;j<R;j++){
      int h=rank;while(h<m&&!(a[h].y&bit(j)))++h;
      if(h==m){freeCol[f++]=j;continue;}
      swap(a[h],a[rank]);
      Eq z=a[rank];
      for(int i=0;i<m;i++)if(i!=rank&&(a[i].y&bit(j))){
        a[i].y^=z.y;a[i].v^=z.v;
      }
      pivot[rank++]=j;
    }
    d=m-rank;
    assert(d>=0&&d<=DMAX&&f<=16);
    for(int h=0;h<=2*t;h++){
      U y=0,w=0;I s=0,x=0;
      for(int i=0;i<rank;i++)if((a[i].v>>h)&1)y|=bit(pivot[i]);
      for(int i=0;i<d;i++)if((a[rank+i].v>>h)&1)s|=I(1)<<i;
      W mask=W(y)<<k;
      if(!h)mask|=low;
      if(h>=1&&h<=t)mask|=bbit(B+h-1);
      for(int i=0;i<R;i++)if(parity(mat[k+i]&mask)^(!h&&rhs0[k+i]))w|=bit(i);
      col[h]={y,w,s,x};
    }
    for(int h=0;h<f;h++){
      U y=bit(freeCol[h]),w=0;
      for(int i=0;i<rank;i++)if(a[i].y&bit(freeCol[h]))y|=bit(pivot[i]);
      for(int i=0;i<R;i++)if(parity(mat[k+i]&(W(y)<<k)))w|=bit(i);
      extra[h]={y,w,0,0};
    }
    return true;
  }
};

struct Block{L w;I m;};
static vector<Block> table[2][HMAX+1];
static void prepare(int s,int h){
  auto &v=table[s][h];
  v.reserve(bit(h));
  v.push_back({0,0});
  for(int i=0;i<h;i++){
    L c=cost[B+2*i+s];assert(B+2*i+s<n);
    size_t len=v.size();
    for(size_t j=0;j<len;j++)if(v[j].w+c<=C)v.push_back({v[j].w+c,I(v[j].m|(1u<<i))});
  }
  sort(v.begin(),v.end(),[](Block a,Block b){return a.w<b.w;});
}
static inline U unpack(I x,int s){
  U a=0;
  while(x){int b=ctz(x);a|=bit(2*b+s);x&=x-1;}
  return a;
}
template<class Fn> inline void each(const Basis& b,int s,I x,Word a,Fn fn) {
  Word z[HMAX];int m=0;
  for(I h=x;h;h&=h-1){
    int j=2*ctz(h)+1+s;
    a=a^b.col[j];z[m++]=b.col[b.t+j];
  }
  if(!m){fn(a);return;}
  Word b0=z[0];fn(a);fn(a^b0);
  I lim=1u<<(m-1);
  for(I j=1;j<lim;j++){a=a^z[1+ctz(j)];fn(a);fn(a^b0);}
}
struct Car {U y,w;};
struct Group {vector<Car> data;vector<I> masks;};
struct Workspace{
  vector<Group> blocks;
  void merge(const Basis& b,U low,L budget,Word target,Stats &s){
    size_t H=size_t(1)<<b.d;
    if(blocks.size()<H)blocks.resize(H);
    for(size_t h=0;h<H;h++){blocks[h].data.clear();blocks[h].masks.clear();}
    auto &A=table[0][(b.t+1)/2];auto &T=table[1][b.t/2];
    size_t j=0;
    int last=upper_bound(T.begin(),T.end(),budget,[](L c,Block z){return c<z.w;})-T.begin();
    for(int z=last-1;z>=0;--z){
      I xr=T[z].m; L c=budget-T[z].w;
      while(j<A.size()&&A[j].w<=c){
        I xl=A[j++].m;
        each(b,0,xl,Word{},[&](Word q){
          auto& g=blocks[q.s];
          g.data.push_back({q.y,q.w});g.masks.push_back(xl);
        });
        s.make+=bit(pop(xl));
      }
      s.probes+=bit(pop(xr));
      each(b,1,xr,target,[&](Word q){
        auto& g=blocks[q.s];auto *data=g.data.data();size_t len=g.data.size();s.pairs+=len;
        for(size_t j=0;j<len;j++){
          U y=data[j].y^q.y,w=data[j].w^q.w;
          if(__builtin_expect((w&~y)==0,0)){
            s.light++;
            U x=unpack(g.masks[j],0)|unpack(xr,1);
            check(low|(W(x)<<B)|(W(y)<<(B+b.t)),s);
          }
        }
      });
    }
  }
  void solve(U low,L budget, Stats& s){
    s.prefix++;
    int t=(n-1+pop(low))/2-B+G;
    assert(t>=0&&t<=HMAX*2);
    Basis b;b.set(low,t);
    if(b.f)s.rankloss++;
    Word a=b.col[0];
    for(I i=0;i<(1u<<b.f);i++){
      if(i)a=a^b.extra[ctz(i)];
      merge(b,low,budget,a,s);
    }
  }
  void traverse(int k,U mask,L c,Stats& s){
    solve(mask,c,s);
    for(int j=B-1;j>=k&&cost[j]<=c;j--)traverse(j+1,mask|bit(j),c-cost[j],s);
  }
};
static double now(){return omp_get_wtime();}
struct Root {U mask;L c;};
static vector<Root> tasks;
static void collect(int k,U mask,L c){
  tasks.push_back({mask,c});
  for(int j=cut-1;j>=k&&cost[j]<=c;j--)collect(j+1,mask|bit(j),c-cost[j]);
}
static void output(const char* name,const Stats& s,double elapsed){
  printf("%s max=%d n=%d shards=[%d,%d)/%d B=%d G=%d roots=%lu/%zu prefix=%lu built=%lu probes=%lu pairs=%lu light=%lu leaves=%lu rankloss=%lu seconds=%.4f\n",name,p[n-1],n+1,sid,endsh,shards,B,G,s.roots,tasks.size(),s.prefix,s.make,s.probes,s.pairs,s.light,s.leaves,s.rankloss,elapsed);fflush(stdout);
}
#ifndef SMOOTH_LIBRARY
int main(int argc,char**argv){
  if(argc<9||argc>12){fprintf(stderr,"maxPrime B G split threads first end nshard [target_num target_den [reportSec]]\n");return 2;}
  int bound=atoi(argv[1]); B=atoi(argv[2]);G=atoi(argv[3]);cut=atoi(argv[4]);threads=atoi(argv[5]);sid=atoi(argv[6]);endsh=atoi(argv[7]);shards=atoi(argv[8]);
  int num=argc>=11?atoi(argv[9]):2,den=argc>=11?atoi(argv[10]):1;
  double report=argc>11?atof(argv[11]):60.0;
  init(bound,num,den);double t0=now(),tick=t0;
  assert(n>0&&C>=0&&B>=cut&&B<64&&sid>=0&&sid<endsh&&endsh<=shards);
  int maxa=0;L budget=C;
  for(int i=B-1;i>=0&&budget>=cost[i];i--){budget-=cost[i];maxa++;}
  int tmax=(n-1+maxa)/2-B+G;
  assert(tmax<=2*HMAX&&tmax+B<n&&(n-1)/2+G>=B&&G>=0);
  for(int a=0;a<=1;a++)for(int h=0;h<=(tmax+1-a)/2;h++)prepare(a,h);
  collect(0,0,C);
  printf("BEGIN max=%d target=%d/%d budget=%ld cut=%d threads=%d tmax=%d tasks=%zu\n",bound,num,den,C,cut,threads,tmax,tasks.size());fflush(stdout);
  auto full=move(tasks);tasks.clear();
  for(size_t i=0;i<full.size();i++){
    int id=i%shards;if(id>=sid&&id<endsh)tasks.push_back(full[i]);
  }
  Stats total;
  #pragma omp parallel num_threads(threads)
  {
    Workspace ws;
    #pragma omp for schedule(dynamic,1)
    for(size_t k=0;k<tasks.size();k++){
      auto z=tasks[k];Stats ss;ss.roots++;
      ws.traverse(cut,z.mask,z.c,ss);
      #pragma omp critical(print307)
      {
        total.add(ss);
        if(now()-tick>report){tick=now();output("PROGRESS",total,tick-t0);}
      }
    }
  }
  assert(total.roots==tasks.size());
  output("DONE",total,now()-t0);
}
#endif
