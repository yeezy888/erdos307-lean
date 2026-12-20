// Prove by an integer search that no 206 distinct primes >= 7 have
// reciprocal sum in the open interval (6/5-10^(-23),6/5).
// All weights are floors at 73 binary places. See arithmetic.py.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <chrono>
#include <thread>
#include <atomic>
using namespace std;
using U = uint64_t;
using V = __uint128_t;
constexpr V L=V(1)<<73;
constexpr U KA=944858956242890488ULL, K=8272037362557312852ULL;
constexpr U CAP=K+1, TOL=412;
constexpr int cut=10000;
using W=vector<U>;
W H,X,Y;
bool prime(int n){
 for (int j=2;j*j<=n;j++) if(n%j==0)return false;
 return n>1;
}
void init(){
 int m=0;
 for(int p=7;p<1289;p++)if(prime(p)){
   m++;
   V c=(L*(1289-p))/(1289*p);
   if(c<=CAP)H.push_back(U(c));
 }
 reverse(H.begin(),H.end());
 for(int q=1289;q<=cut;q++)if(prime(q)){
   U c=U((L*(q-1289))/(1289*q));
   X.push_back(c);
   if(q<=2000)Y.push_back(c);
 }
 assert(m==205&&H.size()>14&&Y.size()>15&&X[0]==0);
 for(auto t:{H,X,Y})assert(is_sorted(t.begin(),t.end()));
}
V least(const W& w,int k,int pos=0){
 if(pos+k>(int)w.size())return V(1)<<100;
 V x=0;
 for(int i=0;i<k;i++)x+=w[pos+i];
 return x;
}
// Enumerate all size k subsets of w[start..] with sum <= budget.
// Use k times the smallest weight as an underestimate. No addition can wrap.
template<typename F>
inline void subsets(const W& w,int k,U budget,F& consume,int start=0,U cost=0){
 if(k==0){consume(cost);return;}
 if(k==1){
   for(int i=start;i<(int)w.size() && w[i]<=budget;i++)consume(cost+w[i]);
   return;
 }
 U hi=budget/k;
 for(int i=start;i+k<=(int)w.size()&&w[i]<=hi;i++)
   subsets(w,k-1,budget-w[i],consume,i+1,cost+w[i]);
}
void huge(){
 // Remove the unique t > 10000. All other extra primes are <= 2000.
 // F-KA-2 <= L/t <= F-KA+2h. Test even composite t.
 const U limit=KA+U(L/cut)+2;
 U pairs=0,possible=0;
 for(int h=0;;h++){
   V lowH=least(H,h),lowX=least(Y,h);
   if(lowH+lowX>limit){cout<<"large t stops at h="<<h<<endl;break;}
   auto a=[&](U c){
     auto b=[&](U d){
       ++pairs;
       U f=c+d;
       if(f+2*h<=KA)return;
       U upper=f+2*h-KA;
       if(f<=KA+2 || max(V(cut+1),(L+upper-1)/upper)<=L/(f-KA-2)){
         if(possible++<5)cout<<"inspect h="<<h<<" F="<<f<<endl;
       }
     };
     subsets(Y,h,limit-c,b);
   };
   subsets(H,h,limit-U(lowX),a);
 }
 cout<<"large t pairs="<<pairs<<" possible="<<possible<<endl;
 assert(possible==0);
}
struct Index{
 static constexpr U EMPTY=~0ULL;
 unsigned bits;
 U mask;
 W a;
 explicit Index(U n){
   for(bits=4;(1ULL<<bits)*3<n*5;bits++){}
   assert(bits<=28);
   mask=(1ULL<<bits)-1;a.assign(mask+1,EMPTY);
 }
 U key(U x)const{return ((x>>12)*11400714819323198485ULL)>>(64-bits);}
 void put(U x){
   U i=key(x);
   while(a[i]!=EMPTY)i=(i+1)&mask;
   a[i]=x;
 }
 inline bool bucket(U j,U high)const{
   for(;a[j]!=EMPTY;j=(j+1)&mask)if(high>=a[j] && high-a[j]<=TOL)return true;
   return false;
 }
 inline bool has(U high)const{
   if(bucket(key(high),high))return true;
   return (high&4095)<TOL && high>=4096 && bucket(key(high-4096),high);
 }
};
void small(int nthreads){
 U sumH=0,sumX=0,all=0;
 for(int h=0;;h++){
   V lh=least(H,h),lx=least(X,h+1);
   if(lh+lx>CAP){cout<<"bounded t stops at h="<<h<<endl;break;}
   U hcap=CAP-U(lx),xcap=CAP-U(lh);
   U count=0;
   auto cnt=[&](U v){++count;};
   subsets(H,h,hcap,cnt);
   Index index(count);
   auto insert=[&](U v){index.put(v);};
   subsets(H,h,hcap,insert);
   assert(index.has(U(lh)) && index.has(U(lh)+TOL));
   atomic<int> next{0};
   atomic<U> probes{0},hits{0};
   vector<thread> jobs;
   for(int j=0;j<nthreads;j++)jobs.emplace_back([&](){
     U queue[64]={},n=0,z=0;
     auto lookup=[&](U s){
       if(index.has(s)){
         if(hits.fetch_add(1)==0)cerr<<"inspect h="<<h<<" complement="<<s<<endl;
       }
     };
     auto test=[&](U v){
       const U top=CAP-v;
       const int x=n&63;
       __builtin_prefetch(&index.a[index.key(top)],0,0);
       if(n>=64)lookup(queue[x]);
       queue[x]=top;++n;
     };
     while(true){
       int i=next.fetch_add(1);
       if(i+h>=(int)X.size()||X[i]>xcap/(h+1))break;
       subsets(X,h,xcap-X[i],test,i+1,X[i]);
     }
     for(U k=0;k<min(U(64),n);k++)lookup(queue[k]);
     probes+=n;
   });
   for(auto& job:jobs)job.join();
   cout<<"h="<<h<<" H="<<count<<" X="<<probes<<" possible="<<hits<<endl;
   sumH+=count;sumX+=probes;all+=hits;
 }
 cout<<"bounded t H="<<sumH<<" X="<<sumX<<" possible="<<all<<endl;
 assert(all==0);
}
int main(int argc,char**argv){
 int n=argc>1?atoi(argv[1]):2;
 assert(1<=n&&n<=8);
 init();
 huge();
 small(n);
}
