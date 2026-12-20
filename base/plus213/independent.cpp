// Second implementation of the open-interval search. Distinct cutoffs,
// decimal scale, individually rounded reciprocals, descending recursion,
// two low-cost extras moved across the partition, chained residue index.
#include <vector>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <algorithm>
#include <limits>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using I=uint64_t;
using B=__uint128_t;
using List=vector<I>;
constexpr B base=B(1000000000000000000ULL)*10000;
constexpr I b=base/1289, a=1000408333057546913ULL;
constexpr I goal=a+b;
constexpr int cap=8000;
B minimum(const List &s,int k) {
 if(k>(int)s.size())return B(1)<<100;
 B m=0;
 for(int i=0;i<k;i++)m+=s[i];
 return m;
}
struct Items {
 List v;
 vector<B> pre;
 Items()=default;
 explicit Items(List w):v(w),pre(1,0){
   assert(is_sorted(v.begin(),v.end()));
   for(I x:v)pre.push_back(pre.back()+x);
 }
 template<class T> void each(int count,int end,I sum,I bound,T& f)const{
   if(count==0){f(sum);return;}
   if(count==1){for(int j=0;j<end && v[j]<=bound-sum;j++)f(sum+v[j]);return;}
   if(count>end || pre[count]>bound-sum)return;
   I rem=I(bound-sum-pre[count-1]);
   // j is the last (largest) index included.
   for(int j=count-1;j<end && v[j]<=rem;++j)each(count-1,j,sum+v[j],bound,f);
 }
 template<class T>void walk(int k,I bound,T f)const{
   each(k,v.size(),0,bound,f);
 }
};
struct Chains{
 vector<uint32_t> head,nxt;
 List key;
 explicit Chains(I n):head(1U<<25){
   assert(n<(1ULL<<30)); nxt.reserve(n);key.reserve(n);
 }
 static I hash(I x){return (x>>6)&((1U<<25)-1);}
 void insert(I x){
   auto &j=head[hash(x)];key.push_back(x);nxt.push_back(j);j=(uint32_t)key.size();
 }
 bool probe(I i, I low, I high) const{
   for(auto j=head[i];j;j=nxt[j-1])if(low<=key[j-1]&&key[j-1]<=high)return true;
   return false;
 }
 bool present(I low,I high)const{
   assert(high>=low&&high-low<64);
   return probe(hash(low),low,high)||(hash(low)!=hash(high)&&probe(hash(high),low,high));
 }
};
int main(){
 vector<int> sieve(cap+1,1); List del,add,other;
 for(int i=2;i<=cap;i++){
   if(!sieve[i])continue;
   for(int j=i+i;j<=cap;j+=i)sieve[j]=0;
   if(i<7)continue;
   if(i<1289){if(base/i-b<=goal+210)del.push_back(I(base/i-b));}
   else{
     add.push_back(b-I(base/i));
     if(i<=1900)other.push_back(add.back());
   }
 }
 reverse(del.begin(),del.end());
 assert(add[0]==0&&add.size()>20&&del.size()>20);
 Items d(del),e(other);
 // Case of a prime t>8000: the other 205 primes are <=1900.
 I many=0;
 for(int h=0;h<=205;h++){
   I bound=a+I(base/cap)+h+2;
   if(minimum(del,h)+minimum(other,h)>bound)continue;
   d.walk(h,bound-I(minimum(other,h)),[&](I x){
     e.walk(h,bound-x,[&](I y){
       many++;
       I f=x+y;
       if(f+h<=a)return;
       assert(f>a+h+2);
       I hi=f+h-a,lo=f-a-h-2;
       assert(max(B(cap+1),(base+hi-1)/hi)>base/lo);
     });
   });
 }
 cout<<"unbounded last term: pairs="<<many<<" survivors=0"<<endl;
 // All extras <=8000. Put the first two possible extras on the same side as deletions.
 List suffix(add.begin()+2,add.end());
 Items s(suffix);
 I tot1=0,tot2=0;
 for(int h=0;h<=205;h++){
   I upper=goal+h+3,lower=goal-h;
   if(minimum(del,h)+minimum(add,h+1)>upper)continue;
   for(int j=0;j<=2 && j<=h+1;j++){
     int k=h+1-j; List off;
     for(int m=0;m<4;m++)if(__builtin_popcount(m)==j)
       off.push_back(((m&1)?add[0]:0)+((m&2)?add[1]:0));
     if(minimum(del,h)+minimum(suffix,k)+off[0]>upper)continue;
     I capLeft=upper-I(minimum(suffix,k));
     I capRight=upper-I(minimum(del,h))-off[0];
     auto left=[&](auto f){
       for(I w:off)if(w<=capLeft)
         d.walk(h,capLeft-w,[&](I x){f(w+x);});
     };
     I n=0;
     left([&](I x){n++;});
     Chains chains(n);
     left([&](I x){chains.insert(x);});
     assert(chains.key.size()==n&&n);
     I v=chains.key.back(); assert(chains.present(v,v));
     I tests=0;
     s.walk(k,capRight,[&](I z){
       tests++;
       assert(!chains.present(z>lower?0:lower-z,upper-z));
     });
     tot1+=n;tot2+=tests;
     cout<<h<<" "<<j<<" "<<n<<" "<<tests<<endl;
   }
 }
 cout<<"bounded last term: left="<<tot1<<" right="<<tot2<<" survivors=0"<<endl;
}
