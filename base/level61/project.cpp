// Exact modular subset sieve for a possible pair of large tails at level 61.
// Compile without NDEBUG. Implements a necessary condition, not a heuristic.
#include <algorithm>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <mutex>
#include <thread>
#include <vector>
#include <array>
#ifdef NDEBUG
#error "Assertions are part of the verifier"
#endif
using u64 = std::uint64_t;
using u32 = std::uint32_t;
using wide = __uint128_t;
#ifndef PREFIX
#define PREFIX 27
#endif
#ifndef DISCARD
#define DISCARD 15
#endif
constexpr unsigned L=DISCARD, K=PREFIX, H=K/2, shift=64-K-1;
constexpr u64 kMask=(1ULL<<K)-1, ringMask=(1ULL<<(K+1))-1;
constexpr u64 vacant=~0ULL;
constexpr int primes[42]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,
 53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,
 149,151,157,163,167,173,179,181};
constexpr u64 primorial() {u64 a=1; for(unsigned i=0;i<L;i++) a*=primes[i]; return a;}
constexpr u64 A=primorial();
static_assert(K<=27 && K>=12 && L>=10 && L<=15 && L+K<=42);
constexpr wide B=wide(1)<<64;
constexpr wide weight(unsigned p){return (B*A)/p;}

struct Row {wide target; u64 width; std::array<int,59> W;};
struct Stats {
 u64 rows=0, probes=0, near=0, hits=0;
 void add(const Stats& s){rows+=s.rows;probes+=s.probes;near+=s.near;hits+=s.hits;}
};
std::vector<wide> low,high;
std::vector<u64> table;
std::mutex io;
wide prefix_sum(u64 m){return low[m&((1ULL<<H)-1)]+high[m>>H];}
std::vector<wide> sums(const std::vector<wide>& v){
 assert(v.size()<=25);
 std::vector<wide> r(size_t(1)<<v.size());
 for(size_t i=1;i<r.size();i++) r[i]=r[i&(i-1)]+v[__builtin_ctzll(i)];
 return r;
}
void prepare(){
 std::vector<wide> a,b;
 for(unsigned i=0;i<K;i++) (i<H?a:b).push_back(weight(primes[L+i]));
 low=sums(a);high=sums(b);
 table.assign(ringMask+1,vacant);
 for(u64 m=0;m<=kMask;m++){
   const u64 x=u64(prefix_sum(m));
   const u64 entry=(x&~kMask)|m;
   assert(entry!=vacant);
   u64 j=x>>shift;
   while(table[j]!=vacant) j=(j+1)&ringMask;
   table[j]=entry;
 }
}
// If J is a subset sum of A/p, p|A, each residue selects its bit.
// Never use a modular test as a sufficient condition.
template<unsigned I> inline bool lift(u64 J,u64& sum){
 constexpr u64 p=primes[I], v=A/p;
 const u64 r=J%p;
 if(r!=0 && r!=v%p) return false;
 if(r) sum+=v;
 if constexpr (I>0) return lift<I-1>(J,sum);
 else return sum==J;
}
bool integer_part(u64 j){u64 s=0; return lift<L-1>(j,s);}
struct Found {u64 pre,rest,j;};
thread_local std::vector<Found> found;
inline bool visit(wide T,u64 width,wide tail,Stats& st,u64 tailmask=vacant){
 bool any=false;
 const u64 b=u64(T-tail), start=(b-width)>>shift, last=b>>shift;
 // Modular arc [b-width,b]. Every key is in its home bucket or to its
 // right up to the first vacant cell. Visit the whole arc, then finish
 // the cluster of the last bucket, including the 2^64 wrap-around case.
 u64 j=start, extra=(last-start)&ringMask;
 for(;;j=(j+1)&ringMask){
   const u64 entry=table[j];
   if(entry==vacant){if(!extra) break;}
   else if(b-(entry&~kMask)<=width+kMask){
     const wide y=tail+prefix_sum(entry&kMask);
     if(T>=y && u64(T-y)<=width){
       ++st.near;
       if(integer_part(u64((T-y)>>64))){
           any=true;
           if(tailmask!=vacant)found.push_back({entry&kMask,tailmask,u64((T-y)>>64)});
       }
     }
   }
   if(extra) --extra;
 }
 return any;
}
void selftest(){
 // Known lifts, including intervals straddling bucket and circle boundaries.
 u64 seed=71353672230937ULL;
 auto rnd=[&](){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;};
 Stats dummy;
 for(unsigned z=0;z<25000;z++){
   u64 m=rnd()&kMask, u=rnd(), j=0;
   for(unsigned i=0;i<L;i++) if((u>>i)&1) j+=A/primes[i];
   wide t=(wide(1)<<90)+rnd();
   u64 w=(rnd()&((1ULL<<39)-1))+1;
   u64 dx=z%3==0?w:(z%3==1?0:rnd()%w);
   assert(visit(t+prefix_sum(m)+B*j+dx,w,t,dummy));
 }
 // Directly test crossings at 0 by starting with the zero prefix.
 assert(visit(B*2+12,100,B*2,dummy));
 std::cerr<<"planted=25001 OK\n";
}
Stats check(const Row& r){
 std::vector<wide> v;
 for(int p:r.W) if(p>primes[L+K-1]) v.push_back(weight(p));
 // Missing prefix primes are deliberately permitted: a superset of splits.
 auto s=sums(v);
 Stats st; st.rows=1;st.probes=s.size();
 constexpr size_t batch=48;
 for(size_t i=0;i<s.size();i++){
   if(i+batch<s.size()){
     u64 home=(u64(r.target-s[i+batch])-r.width)>>shift;
     __builtin_prefetch(&table[home],0,0);
   }
   visit(r.target,r.width,s[i],st,i);
 }
 st.hits=found.size();
 return st;
}
int main(int argc,char** argv){
 if(argc<2||argc>5){std::cerr<<"usage: project targets [jobs] [limit or 0] [row file]\n";return 2;}
 auto time0=std::chrono::steady_clock::now();
 std::ifstream in(argv[1]);assert(in);
 std::vector<Row> rows;
 u64 hi,lo,width;
 while(in>>hi>>lo>>width){
   Row r{(wide(hi)<<64)|lo,width,{}};
   for(auto& p:r.W) assert(in>>p);
   assert(hi<A && width<(1ULL<<51));
   for(unsigned i=0;i<59;i++){
     if(i<L)assert(r.W[i]==primes[i]);
     if(i)assert(r.W[i-1]<r.W[i]);
     assert(r.W[i]<=800);
   }
   rows.push_back(r);
 }
 assert(in.eof() && rows.size()==49961);
 const int jobs=argc>=3?std::atoi(argv[2]):3;
 assert(jobs>0&&jobs<=8);
 if(argc==4){size_t n=std::stoul(argv[3]);assert(n>0&&n<=rows.size());rows.resize(n);}
 std::vector<bool> selected(rows.size(),argc<5);
 size_t requested=rows.size();
 if(argc==5){
   std::ifstream ids(argv[4]); assert(ids);
   requested=0;
   size_t i;
   while(ids>>i){assert(i<rows.size() && !selected[i]);selected[i]=true;++requested;}
   assert(requested>0 && ids.eof());
 }
 prepare();
 selftest();
 std::atomic<size_t> next=0,done=0;
 Stats total;
 std::vector<std::thread> threads;
 auto elapsed = [&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-time0).count();};
 for(int j=0;j<jobs;j++)threads.emplace_back([&](){
   Stats local;
   while(true){
     const size_t i=next.fetch_add(1);
     if(i>=rows.size())break;
     if(!selected[i]) continue;
     found.clear();
     Stats t=check(rows[i]);local.add(t);
     if(t.hits){std::lock_guard<std::mutex> l(io);for(auto a:found)std::cout<<"hit "<<i<<" "<<a.pre<<" "<<a.rest<<" "<<a.j<<std::endl;}
     auto n=done.fetch_add(1)+1;
     if(n%5000==0){std::lock_guard<std::mutex> l(io);std::cerr<<n<<" cores, "<<elapsed()<<" s\n";}
   }
   std::lock_guard<std::mutex> l(io);total.add(local);
 });
 for(auto& t:threads)t.join();
 assert(total.rows==requested);
 std::cout<<"L="<<L<<" K="<<K<<" rows="<<total.rows<<" probes="<<total.probes
   <<" near="<<total.near<<" hits="<<total.hits<<" seconds="<<elapsed()<<"\n";
 return requested==49961 ? 0 : 3;
}
