// E307: verify bounded largest prime if the support size is fixed.
// xorpair mode[1,2] k cutoff top bits prefix [target_num target_den [start end]]
// Exactly mode prime(s) greater than cutoff. Always require 2 and #1 mod4 = 2 (mod4).
// -O3 -std=c++20 -fopenmp. No assertions may be disabled.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstring>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <numeric>
#include <vector>
#include <cmath>
#include <bit>
#ifdef _OPENMP
#include <omp.h>
#else
int omp_get_max_threads(){return 1;}
#endif
using namespace std;
using U=unsigned long long;
using L=int64_t;
using I=uint32_t;
constexpr L scale=10000000000000000LL;
constexpr U par=1ULL<<63;
constexpr int K=76;
double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int mode,k,cut,top,keyBits,pre,n;
L target,goal;
U mask;
struct Small {int p; L w; U sym;};
struct Big {U sym; int p; I next;};
struct Core {U sym=0,live=par; L wt=0; int pos[K]={};};
struct Counts {
 U bases=0,probes=0,candidates=0,full=0,hits=0;
 void merge(const Counts& b){
   bases+=b.bases;probes+=b.probes;candidates+=b.candidates;full+=b.full;hits+=b.hits;
 }
};
vector<Small> small;
vector<L> sums;
vector<vector<Big>> sets;
vector<I> heads;
vector<Core> tasks;
L w(int p){return (scale+p-1)/p;}
bool minusone(int a,int p){
 L v=a%p,s=1;
 for(int i=p/2;i;i>>=1,v=v*v%p)if(i&1)s=s*v%p;
 return s==p-1;
}
void init(){
  vector<int> odd;
  vector<vector<U>> S;
  vector<bool> sieve(cut+1);
  for(int i=2;i<=cut;i++)if(!sieve[i]){
    small.push_back({i,w(i),0});
    if((L)i*i<=cut)for(int j=i*i;j<=cut;j+=i)sieve[j]=true;
    if(i!=2&&odd.size()<63){
      vector<U> f(i,0);
      for(int j=1;j<i;j++)if(minusone(j,i))f[j]=U(1)<<odd.size();
      S.push_back(f);odd.push_back(i);
    }
  }
  assert((int)small.size()>n);
  auto sym=[&](int p){
    U v=p%4==1?par:0;
    for(int i=0;i<(int)odd.size();i++)v|=S[i][p%odd[i]];
    return v;
  };
  sums.push_back(0);
  for(auto& a:small){a.sym=sym(a.p);sums.push_back(sums.back()+a.w);}
  // Every key position must be a prime that is forced in the small core.
  assert(keyBits<n && sums[n+1]-small[keyBits].w<goal);
  mask=(U(1)<<keyBits)-1;
  sets.resize(mode==1?1:1<<pre);
  int b=int(sqrt(top))+2;
  assert(cut>b);
  constexpr int block=1048576;
  vector<unsigned char> s(block);
  for(L lo=cut+1;lo<=top;lo+=block){
    L hi=min(lo+block-1,L(top));
    fill(s.begin(),s.end(),1);
    for(auto& a:small){
      L p=a.p;
      if(p*p>hi)break;
      for(L t=max(p*p,(lo+p-1)/p*p);t<=hi;t+=p)s[t-lo]=0;
    }
    for(L j=lo;j<=hi;j++)if(s[j-lo]){
      U v=sym(j);
      I c=mode==1?0:I(v)&((I(1)<<pre)-1);
      sets[c].push_back({v,int(j),0});
    }
  }
  U count=0;size_t mx=0;
  for(auto& group:sets){count+=group.size();mx=max(mx,group.size());}
  printf("SIEVE small=%zu large=%llu buckets=%zu maxbucket=%zu\n",small.size(),count,sets.size(),mx);
  fflush(stdout);
}
void audit(const Core& c,int x,int y,Counts& cnt){
  cnt.full++;
  if(c.wt+w(x)+(mode==2?w(y):0)<target)return;
  int p[K],a=0;
  for(int i=0;i<n;i++)p[i]=small[c.pos[i]].p;
  p[n]=x;
  if(mode==2){assert(y!=x);p[n+1]=y;if(p[n]>p[n+1])swap(p[n],p[n+1]);}
  L cost=0;
  for(int j=0;j<k;j++){
    assert((j==0?p[0]==2:p[j-1]<p[j]) && p[j]<=top);
    a+=p[j]%4==1;cost+=w(p[j]);
  }
  assert(cost>=target);
  if(a%4!=2)return;
  for(int j=1;j<k;j++){
    L v=1;
    for(int l=0;l<k;l++)if(j!=l)v=v*p[l]%p[j];
    if(minusone(v,p[j]))return;
  }
  cnt.hits++;
  #pragma omp critical(print307)
  {
    printf("LEAF");for(int i=0;i<k;i++)printf(" %d",p[i]);puts("");fflush(stdout);
  }
}
template<bool build> void gen(Core& c,Counts& cnt,int i,int limit,int start){
  if(i==limit){
    if constexpr(build){
      assert(tasks.size()<6000000);
      tasks.push_back(c);
    }else{
      cnt.bases++;
      assert((c.live&mask)==mask);
      for(I j=heads[c.sym&mask];j;j=sets[0][j-1].next){
        const Big& z=sets[0][j-1];cnt.candidates++;
        if(!((z.sym^c.sym)&c.live))audit(c,z.p,0,cnt);
      }
    }
    return;
  }
  int r=n-i;
  for(int t=start;t+r<=int(small.size())&&c.wt+sums[t+r]-sums[t]>=goal;t++){
    if((i<=keyBits)&&t!=i)break;
    auto& u=small[t];
    c.pos[i]=t;c.wt+=u.w;c.sym^=u.sym;
    U bit=t>=1&&t<=63?U(1)<<(t-1):0;
    c.live^=bit;
    gen<build>(c,cnt,i+1,limit,t+1);
    c.live^=bit;c.sym^=u.sym;c.wt-=u.w;
  }
}
Counts single(int a,int b){
  heads.assign(size_t(mask)+1,0);
  for(I j=0;j<sets[0].size();j++){
    auto& p=sets[0][j];I i=p.sym&mask;
    p.next=heads[i];heads[i]=j+1;
  }
  Counts all;
  #pragma omp parallel
  {
    Counts cnt;
    #pragma omp for schedule(dynamic,8)
    for(int j=a;j<b;j++){
      Core c=tasks[j];
      gen<false>(c,cnt,pre,n,c.pos[pre-1]+1);
    }
    #pragma omp critical(count307)
    all.merge(cnt);
  }
  all.probes=all.bases;return all;
}
struct Entry {U v,live;I id;};
Counts pairs(int a,int b){
  Counts all;
  int fb=min(6,keyBits-pre),bits=min(16,keyBits-pre-fb);
  U fmask=(U(1)<<fb)-1;
  assert(bits>=0);
  I mask2=(I(1)<<bits)-1;
  I highMask=(I(1)<<pre)-1;
  vector<Entry> tab;
  for(I i=0;i<tasks.size();i++){
    auto& c=tasks[i];
    assert((c.live&mask)==mask);
    tab.push_back({c.sym,c.live,i});
  }
  sort(tab.begin(),tab.end(),[&](auto x,auto y){return (x.v&highMask)<(y.v&highMask);});
  U done=0;
  #pragma omp parallel
  {
    vector<U> filter(mask2+1);
    vector<I> first(mask2+1),next;
    Counts cnt;
    #pragma omp for schedule(dynamic,1)
    for(int group=a;group<b;group++){
      const auto& right=sets[group];
      fill(filter.begin(),filter.end(),0);
      fill(first.begin(),first.end(),0);
      next.resize(right.size());
      for(I j=0;j<right.size();j++){
        U v=right[j].sym>>pre;
        I t=I(v)&mask2;
        filter[t]|=U(1)<<((v>>bits)&fmask);
        next[j]=first[t];first[t]=j+1;
      }
      for(auto e:tab){
        int other=group^(int(e.v&highMask));
        if(other>group)continue;
        const auto& left=sets[other];
        cnt.probes+=left.size();
        for(auto& x:left){
          U v=x.sym^e.v,t=v>>pre;
          I u=I(t)&mask2;
          if(!((filter[u]>>((t>>bits)&fmask))&1))continue;
          for(I h=first[u];h;h=next[h-1]){
            auto& y=right[h-1];cnt.candidates++;
            if(((y.sym^v)&e.live)||(other==group&&x.p>=y.p))continue;
            audit(tasks[e.id],x.p,y.p,cnt);
          }
        }
      }
      U d=0;
      #pragma omp atomic capture
      d=++done;
      if(d%256==0){
        #pragma omp critical(print307)
        {printf("PROGRESS finished=%llu total=%d\n",d,b-a);fflush(stdout);}
      }
    }
    #pragma omp critical(count307)
    all.merge(cnt);
  }
  assert(done==U(b-a));all.bases=tasks.size();return all;
}
int main(int argc,char**argv){
  if(argc!=7&&argc!=9&&argc!=11)return 1;
  mode=atoi(argv[1]);k=atoi(argv[2]);cut=atoi(argv[3]);top=atoi(argv[4]);keyBits=atoi(argv[5]);pre=atoi(argv[6]);
  int num=argc>7?atoi(argv[7]):2,den=argc>7?atoi(argv[8]):1;
  n=k-mode;double t=now();
  assert((mode==1||mode==2)&&n>1&&k<K&&cut>0&&cut<=500000&&cut<top&&top<=2000000000&&num>0&&num<=8&&den>0);
  assert(0<=keyBits&&keyBits<=40&&pre>=0);
  if(mode==1)assert(pre>=1&&pre<=n&&keyBits<=28);
  else assert(pre<=17&&pre<=keyBits);
  target=scale*num/den;goal=target-mode*w(cut+1);
  printf("BEGIN mode=%d k=%d cut=%d top=%d bits=%d pre=%d target=%d/%d threads=%d goal=%ld\n",
      mode,k,cut,top,keyBits,pre,num,den,omp_get_max_threads(),long(goal));fflush(stdout);
  init();
  Core c;Counts tmp;
  gen<true>(c,tmp,0,mode==1?pre:n,0);
  int total=mode==1?int(tasks.size()):int(sets.size()),a=0,b=total;
  if(argc==11){a=atoi(argv[9]);b=atoi(argv[10]);}
  assert(0<=a&&a<=b&&b<=total);
  printf("PLAN tasks=%zu begin=%d end=%d total=%d sec=%.4f\n",tasks.size(),a,b,total,now()-t);fflush(stdout);
  Counts sum=mode==1?single(a,b):pairs(a,b);
  printf("DONE bases=%llu probes=%llu candidates=%llu full=%llu hits=%llu sec=%.5f\n",
    sum.bases,sum.probes,sum.candidates,sum.full,sum.hits,now()-t);
  return 0;
}
