// Exact one-tail sieve. W comprises 60 distinct primes. For a last prime z
// on side P, put G=P\{z}, H=Q. Every p in G forces S(H)=p mod p^2.
// Group by the largest two primes in G and meet in the middle modulo (pq)^2.
#include <algorithm>
#include <atomic>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
#ifdef NDEBUG
#error Checks must remain enabled
#endif
using U=std::uint64_t;
using I=__int128_t;
using W=__uint128_t;
using Vec=std::vector<U>;
const U empty=~U(0);
constexpr U bit(int k){return U(1)<<k;}
constexpr U mix=0x9e3779b97f4a7c15ULL;
constexpr int N=60;
#ifndef TABLEBITS
#define TABLEBITS 25
#endif
static_assert(TABLEBITS<=26 && TABLEBITS>=23);
U p[N];
std::uint32_t vals[N][8][256];
std::mutex out;
U inv(U x,U m){
 I a=x,b=m,s=1,t=0;
 while(b){
   const I q=a/b;
   a-=q*b;std::swap(a,b);
   s-=q*t;std::swap(s,t);
 }
 assert(a==1);
 s%=m;if(s<0)s+=m;
 assert(W(s)*x%m==1);
 return U(s);
}
bool smallprime(int x){
 if(x<2)return false;
 for(int i=2;i*i<=x;i++)if(x%i==0)return false;
 return true;
}
void setup(int fresh){
 int n=0;
 for(int i=2;i<=271;i++)if(smallprime(i))p[n++]=i;
 assert(n==58&&fresh>283&&fresh<=1471&&smallprime(fresh));
 p[n++]=283;p[n++]=fresh;
 for(int i=0;i<N;i++){
   U m=p[i]*p[i]; assert(m*8<bit(32));
   for(int j=0;j<8;j++)for(int b=1;b<256;b++){
     int r=8*j+__builtin_ctz(b);
     U x=(r==i||r>=N)?0:inv(p[r],m);
     vals[i][j][b]=(vals[i][j][b&(b-1)]+x)%m;
   }
 }
}
inline U add(U a,U b,U m){U c=a+b;return c>=m?c-m:c;}
inline U sub(U a,U b,U m){return a>=b?a-b:a+m-b;}
Vec sums(int start,int k,U m){
 assert(k>=0&&k<=19);
 Vec v(bit(k));U w[20]={};
 for(int i=0;i<k;i++)w[i]=inv(p[i+start],m);
 for(U i=1;i<bit(k);i++)v[i]=add(v[i&(i-1)],w[__builtin_ctzll(i)],m);
 return v;
}
inline U residue(int i,U h){
 const auto& t=vals[i];std::uint32_t s=0;
 for(int j=0;j<8;j++){s+=t[j][h&255];h>>=8;}
 return s%(p[i]*p[i]);
}
inline bool passes(U h,U g){
 while(g){
   int i=63-__builtin_clzll(g);
   if(residue(i,h)!=p[i])return false;
   g^=bit(i);
 }
 return true;
}
struct Counts{
 U insertions=0,queries=0,matches=0,hits=0;
 Counts& operator+=(const Counts& o){
   insertions+=o.insertions;queries+=o.queries;matches+=o.matches;hits+=o.hits;return *this;
 }
};
Counts pair_case(int a,int b,int jobs){
 assert(a>b && b>=0);
 U s=p[a]*p[b],m=s*s;
 const U rhs=U((W(s)*inv(p[a]+p[b],m))%m);
 assert(rhs%(p[a]*p[a])==p[a]&&rhs%(p[b]*p[b])==p[b]);
 U fixedMask=0,fixedSum=0;
 for(int i=b+1;i<N;i++)if(i!=a){
   fixedMask|=bit(i);fixedSum=add(fixedSum,inv(p[i],m),m);
 }
 const U want=sub(rhs,fixedSum,m);
 const int k=std::min(TABLEBITS,(b+1)/2);
 const int r=b-k, k1=k/2,k2=k-k1,r1=r/2,r2=r-r1;
 assert(k<=26 && (W(m)<<k)<W(empty));
 const U maxh=bit(k+1)-1;
 const int shift=64-k-1;
 auto idx=[=](U x){return (x*mix)>>shift;};
 Vec table(bit(k+1),empty);
 auto l1=sums(0,k1,m),l2=sums(k1,k2,m);
 for(U j=0;j<bit(k2);j++)for(U i=0;i<bit(k1);i++){
   U x=add(l1[i],l2[j],m);
   U loc=idx(x);
   while(table[loc]!=empty)loc=(loc+1)&maxh;
   table[loc]=(x<<k)|(j<<k1)|i;
 }
 auto rh1=sums(k,r1,m),rh2=sums(k+r1,r2,m);
 Counts total;total.insertions=bit(k);
 auto worker=[&](U start,U stop){
   Counts ct;
   for(U j=start;j<stop;j++){
     U target=sub(want,rh2[j],m);
     for(U i=0;i<bit(r1);i++){
       if(i+64<bit(r1)) __builtin_prefetch(&table[idx(sub(target,rh1[i+64],m))],0,0);
       U x=sub(target,rh1[i],m);
       for(U loc=idx(x);table[loc]!=empty;loc=(loc+1)&maxh){
         U entry=table[loc];
         if((entry>>k)!=x)continue;
         ++ct.matches;
         U h=fixedMask|(j<<(r1+k))|(i<<k)|(entry&(bit(k)-1));
         assert(residue(a,h)==p[a]&&residue(b,h)==p[b]);
         if(passes(h,(bit(b)-1)&~h)){
           ++ct.hits;
           std::lock_guard<std::mutex> lock(out);
           std::cout<<"hit "<<a<<" "<<b<<" "<<h<<"\n";
         }
       }
     }
   }
   ct.queries=(stop-start)*bit(r1);
   std::lock_guard<std::mutex> lock(out);
   total+=ct;
 };
 if(r2<10||jobs==1)worker(0,bit(r2));
 else{
   std::vector<std::thread> workers;
   for(int j=0;j<jobs;j++)workers.emplace_back(worker,(bit(r2)*j)/jobs,(bit(r2)*(j+1))/jobs);
   for(auto& t:workers)t.join();
 }
 assert(total.queries==bit(r)&&total.insertions==bit(k));
 assert(total.queries*total.insertions==bit(b));
 if(b<=16){
    U exact=0,all=0;
    for(U u=0;u<bit(b);u++){
      U h=fixedMask|u;
      if(residue(a,h)==p[a]&&residue(b,h)==p[b]){
        all++;
        exact+=passes(h,(bit(b)-1)&~u);
      }
    }
    assert(all==total.matches && exact==total.hits);
 }
 return total;
}
int main(int argc,char**argv){
 assert(argc>=2&&argc<=4);
 int fresh=std::atoi(argv[1]),jobs=argc>2?std::atoi(argv[2]):3;
 int end=argc>3?std::atoi(argv[3]):58;
 assert(jobs>=1&&jobs<=8&&end>=0&&end<=58);
 setup(fresh);
 auto start=std::chrono::steady_clock::now();
 Counts total;
 U splits=0,pairs=0;
 for(int b=0;b<=end;b++){
   for(int a=b+1;a<N;a++){
     auto ct=pair_case(a,b,jobs);
     total+=ct;pairs++;splits+=ct.queries*ct.insertions;
     std::cout<<"pair "<<a<<" "<<b<<" "<<ct.insertions<<" "<<ct.queries<<" "<<ct.matches<<" "<<ct.hits<<"\n";
   }
   std::cout.flush();
   if(b%5==0||b>=47)std::cerr<<"b="<<b<<" cumulative "<<total.queries<<" queries, "
    <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" s\n";
 }
 if(end==58){assert(splits==bit(60)-61);assert(pairs==1770);}
 std::cout<<"summary "<<fresh<<" "<<pairs<<" "<<splits<<" "<<total.insertions<<" "
   <<total.queries<<" "<<total.matches<<" "<<total.hits<<std::endl;
 return end==58?0:3;
}
