// Fixed cardinality, bounded product, arbitrary largest prime in a specified interval.
// All pruning is integer. c(p) is a lower bound on 2^20 log_2(p), and
// w(p) is an upper bound on 10^16/p. These weaken necessary inequalities.
#ifdef NDEBUG
#error Do not disable checks
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <cstring>
#include <cmath>
#include <limits>
#include <chrono>
#include <vector>
#include <string>
#include <atomic>
#include <utility>
#include <numeric>
#include <bit>
using namespace std;
using U=unsigned long long;
using W=__uint128_t;
using L=int64_t;
using I=uint32_t;
constexpr L scale=10000000000000000LL;
constexpr int lg10=3483295;   // ceil(2^20 log2 10)
static inline double wall(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int logcost(unsigned p){
  assert(p>1);
  int l=31-__builtin_clz(p);
  U z=U(p)<<(60-l);
  for(int i=0;i<20;i++){
    z=U(W(z)*z>>60);
    bool up=z>=U(1)<<61;
    if(up)z>>=1;
    l=l*2+up;
  }
  return l;
}
struct Need {
  L w,c;
  Need operator+(Need z)const{return {w+z.w,c+z.c};}
  Need operator-(Need z)const{return {w-z.w,c-z.c};}
  bool fits(Need z)const{return w>=z.w&&c<=z.c;}
};
struct Prime{L w;int c,p;};
static vector<Prime> dataP;
static Need prefix[256];
static inline Need item(int i){return {dataP[i].w,dataP[i].c};}
int lowerP(int p){
  return lower_bound(dataP.begin(),dataP.end(),p,[](Prime a,int p){return a.p<p;})-dataP.begin();
}
void prepare(int y){
  assert(2<=y&&y<=500000000);
  vector<bool> composite(y+1);
  for(int i=2;i<=y;i++)if(!composite[i]){
    dataP.push_back({(scale+i-1)/i,logcost(i),i});
    if((L)i*i<=y)for(int j=i*i;j<=y;j+=i)composite[j]=true;
  }
  for(int i=0;i<min<int>(255,dataP.size());i++)prefix[i+1]=prefix[i]+item(i);
}
constexpr int bucket=255;
U choose[bucket+1][80];
void binom(){
  choose[0][0]=1;
  for(int i=1;i<=bucket;i++){
    choose[i][0]=1;
    for(int j=1;j<80;j++){
      W v=W(choose[i-1][j-1])+choose[i-1][j];
      choose[i][j]=min<W>(v,1ULL<<62);
    }
  }
}
struct Box{
  int k,h,b,r,lo,hi; // b = number of primes in low range, last index belongs to [lo,hi)
  int a;
  Need need,left,right;
  bool possible=false;
  Box(int k,int h,int b,int r,int lo,int hi,int num=2,int den=1):k(k),h(h),b(b),r(r),lo(lo),hi(hi),a(k-r){
    assert(1<=a&&a<=b&&b<128&&b<=(int)dataP.size()&&k<80&&r>=1&&lo>=b&&hi<=(int)dataP.size());
    if(lo>=hi||hi-b<r)return;
    need={L(W(scale)*num/den),h*lg10};
    Need lp=prefix[a],rp=prefix[b+r-1]-prefix[b]+item(max(lo,b+r-1));
    left=need-rp; right=need-lp;
    possible=lp.fits(left);
  }
  U countL(int end,int size,Need z,U cap)const{
    if(end<size||!prefix[size].fits(z))return 0;
    if(size==1||size==end)return 1; // 2 is always used
    if((item(0)+prefix[end]-prefix[end-size+1]).fits(z))return min(cap,choose[end-1][size-1]);
    U ans=0;
    for(int j=size-1;j<end&&(prefix[size-1]+item(j)).fits(z);j++){
      ans+=countL(j,size-1,z-item(j),cap-ans);
      if(ans>=cap)return cap;
    }
    return ans;
  }
  // The last prime of a high subset must be >=lo, all entries are indices.
  inline int stop(int i,int j,Need z)const{
    int l=i;
    while(l<j){
      int t=(l+j)>>1;
      if(item(t).fits(z))l=t+1;else j=t;
    }
    return l;
  }
  inline Need best(int i,int size)const{
    // We never sum a large prefix containing millions of primes.
    if(i+size-1<256)return prefix[i+size-1]-prefix[i]+item(max(lo,i+size-1));
    Need v=item(max(lo,i+size-1));
    for(int j=0;j<size-1;j++)v=v+item(i+j);
    return v;
  }
  U countR(int start,int size,Need z,U cap)const{
    if(start+size>hi)return 0;
    if(size==1){
      int u=max(start,lo);
      return min<U>(cap,stop(u,hi,z)-u);
    }
    U ans=0;
    for(int j=start;j+size<=hi&&best(j,size).fits(z);j++){
      ans+=countR(j+1,size-1,z-item(j),cap-ans);
      if(ans>=cap)return cap;
    }
    return ans;
  }
  pair<U,U> counts(U cap)const{
    if(!possible)return {0,0};
    return {countL(b,a,left,cap),countR(b,r,right,cap)};
  }
};
#ifndef VOLUME_LIBRARY
int main(int argc,char** argv){
  if(argc<7)return 1;
  int k=atoi(argv[1]),h=atoi(argv[2]),start=atoi(argv[3]),end=atoi(argv[4]);
  int low=atoi(argv[5]),top=atoi(argv[6]),step=argc>7?atoi(argv[7]):1;
  U cap=argc>8?atoll(argv[8]):500000000;
  prepare(top);binom();
  int lo=lowerP(low),hi=lowerP(top+1);
  for(int b=start;b<=end&&b<=lo;b+=step){
    double t=wall();U l=0,u=0;
    printf("k=%d h=%d y=%d..%d b=%d",k,h,low,top,b);
    for(int r=1;r<k;r++){
      Box z(k,h,b,r,lo,hi);
      if(!z.possible)break;
      auto [a,q]=z.counts(cap);l+=a;u+=q;
      printf(" %d:%llu/%llu",r,a,q);
    }
    printf(" sum=%llu/%llu sec=%.3f\n",l,u,wall()-t);fflush(stdout);
  }
}
#endif
