// Independent projected enumeration for 10^18. The 28 indexed bits
// are stored by counting sort, without hashing or linear probing.
// All fixed-point floor values are reconstructed for every returned hit.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;
using u=uint32_t;
using v=uint64_t;
using w=__uint128_t;
constexpr u A=223092870, K=1u<<28, R=1u<<22, H=1u<<14;
constexpr w scale=w(A)<<64;
struct Core{w T; v width; array<u,22> end;};
struct Hit{u pre,post,j;};
array<u,37> primes{};
vector<u> offset;
vector<v> payload;
array<w,H> first,second;
inline w base(u m){return first[m&(H-1)]+second[m>>14];}
inline u indexOf(w x){return v(x)>>36;}
bool isprime(u p){
 if(p<=1)return false;
 for(u i=2;i*i<=p;i++)if(p%i==0)return false;
 return true;
}
array<bool,65536> maybe{};
vector<u> possible;
void build(){
 int num=0;
 for(u p=2;num<37;p++)if(isprime(p))primes[num++]=p;
 v c=1;for(int i=0;i<9;i++)c*=primes[i];
 assert(c==A&&primes[36]==157);
 for(u m=0;m<512;m++){
   v r=0;
   for(u i=0;i<9;i++)if((m>>i)&1)r+=A/primes[i];
   assert(r<1ULL<<32);
   possible.push_back(u(r));maybe[r&65535]=true;
 }
 sort(possible.begin(),possible.end());
 assert(unique(possible.begin(),possible.end())==possible.end());
 for(u m=1;m<H;m++){
   int k=__builtin_ctz(m);
   first[m]=first[m^(1u<<k)]+scale/primes[9+k];
   second[m]=second[m^(1u<<k)]+scale/primes[23+k];
 }
 offset.assign(K+1,0);
 for(u m=0;m<K;m++)++offset[indexOf(base(m))];
 for(u i=1;i<=K;i++)offset[i]+=offset[i-1];
 assert(offset[K]==K);
 payload.resize(K);
 for(u m=0;m<K;m++){
   w f=base(m);u cell=--offset[indexOf(f)];
   assert(cell<K&&f>>96==0);
   payload[cell]=(v(m)<<32)|u(f>>64);
 }
 // Verify every record of the compressed table. Mark all prefix masks.
 vector<v> seen(K/64,0);
 for(u k=0;k<K;k++){
   assert(offset[k]<=offset[k+1]);
   for(u i=offset[k];i<offset[k+1];i++){
     u m=payload[i]>>32;
     assert(m<K&&indexOf(base(m))==k&&u(base(m)>>64)==u(payload[i]));
     seen[m/64]|=v(1)<<(m%64);
   }
 }
 for(v bits:seen)assert(bits==~v(0));
 cerr<<"verified all "<<K<<" indexed masks\n";
}
struct Query{w c;u a,b,m;};
inline Query query(w c,v width,u m){
 const u a=(v(c)-width)>>36,b=v(c)>>36;
 __builtin_prefetch(&offset[a],0,0);
 __builtin_prefetch(&offset[b+1],0,0);
 return {c,a,b,m};
}
// On a nonwrapping interval the integer quotient is hi(c)-hi(prefix).
// On the upper fragment of a wrapped interval this quotient loses one.
inline void scan(const Query& q,v width,u left,u end,u hi,vector<Hit>&hits){
 for(u i=left;i<end;i++){
   v rec=payload[i];u j=hi-u(rec);
   if(!maybe[j&65535])continue;
   u mask=rec>>32;w x=base(mask);
   if(x>q.c)continue;
   const w diff=q.c-x;
   if(v(diff)>width||diff>>64!=j)continue;
   if(binary_search(possible.begin(),possible.end(),j))hits.push_back({mask,q.m,j});
 }
}
inline void handle(const Query& q,v width,vector<Hit>&hits){
 u hi=u(q.c>>64);
 if(q.a<=q.b){
   scan(q,width,offset[q.a],offset[q.b+1],hi,hits);
 }else{
   scan(q,width,offset[q.a],K,hi-1,hits);
   scan(q,width,0,offset[q.b+1],hi,hits);
 }
}
void tests(){
 v seed=673912345123ULL;
 auto random=[&](){seed=seed*6364136223846793005ULL+1442695040888963407ULL;return seed;};
 auto test=[&](u m,u j,v width,v error){
   w t=base(m)+(w(j)<<64)+error;
   vector<Hit> h;
   handle(query(t,width,0),width,h);
   assert(any_of(h.begin(),h.end(),[&](auto r){return r.pre==m&&r.j==j;}));
 };
 for(u i=0;i<20000;i++){
   u m=(random()>>16)%K,j=possible[(random()>>25)%512];
   v wd=1+((random()>>4)%(1ULL<<44));
   test(m,j,wd,i%3==0?0:i%3==1?wd:random()%wd);
 }
 test(0,0,100,0);
 u z=0;while(z<K&&v(base(z))<(~v(0)-(1ULL<<48)))z++;
 assert(z<K);
 test(z,possible[200],1ULL<<49,1ULL<<49);
 cerr<<"planted=20002 OK\n";
}
void run(const Core& r,vector<Hit>&hits){
 // Two arrays of 2048 sums fit in L2. Split 22=11+11.
 array<w,2048> f{},g{};
 for(int i=1;i<2048;i++){
   int j=__builtin_ctz(i);
   f[i]=f[i^(1<<j)]+scale/r.end[j];
   g[i]=g[i^(1<<j)]+scale/r.end[11+j];
 }
 constexpr int batch=96;
 Query q[batch];
 for(u baseMask=0;baseMask<R;baseMask+=batch){
   int n=0;
   for(u m=baseMask;m<min(R,baseMask+batch);m++){
     w tail=f[m&2047]+g[m>>11];
     if(tail<=r.T)q[n++]=query(r.T-tail,r.width,m);
   }
   for(int i=0;i<n;i++){
     const u start=offset[q[i].a];
     if(start<K)__builtin_prefetch(&payload[start],0,0);
   }
   for(int i=0;i<n;i++)handle(q[i],r.width,hits);
 }
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);
 assert(argc>=2&&argc<=4);
 int jobs=argc>=3?stoi(argv[2]):4;
 assert(jobs>0&&jobs<=8);
 build();tests();
 ifstream in(argv[1]);assert(in);
 vector<Core> rows;
 v hi,lo,width;
 while(in>>hi>>lo>>width){
   assert(hi<A&&width<(1ULL<<52));
   Core r{(w(hi)<<64)+lo,width,{}};
   for(u p:primes){u q;in>>q;assert(in&&q==p);}
   u last=primes.back();
   for(u &p:r.end){in>>p;assert(in&&p>last&&p<=800&&isprime(p));last=p;}
   rows.push_back(r);
 }
 assert(in.eof()&&rows.size()==49961);
 if(argc==4){u n=stoi(argv[3]);assert(n&&n<=rows.size());rows.resize(n);}
 atomic<u> next{0},done{0};
 v nh=0;
 mutex io;
 auto t0=chrono::steady_clock::now();
 vector<thread> team;
 for(int j=0;j<jobs;j++)team.emplace_back([&](){
   vector<Hit> hits;
   while(true){
     u id=next.fetch_add(1);
     if(id>=rows.size())break;
     hits.clear();
     run(rows[id],hits);
     lock_guard<mutex> guard(io);
     for(auto h:hits)cout<<"hit "<<id<<" "<<h.pre<<" "<<h.post<<" "<<h.j<<"\n";
     nh+=hits.size();
     u count=++done;
     if(count%2500==0||count==100){
       cout.flush();assert(cout);
       cerr<<count<<" rows, "<<nh<<" hits, "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<" seconds\n";
     }
   }
 });
 for(auto&t:team)t.join();
 assert(done==rows.size());
 cout<<"L=9 K=28 rows="<<done<<" probes="<<v(done)*R<<" hits="<<nh<<"\n";
 cout.flush();assert(cout);
 return rows.size()==49961?0:3;
}
