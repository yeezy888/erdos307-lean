// Exact windows for q=5,7 with r>200000, z>r and either zero or one
// primes >20000 in Q. Compile with assertions, GMP and 64-bit unsigned long.
#ifdef NDEBUG
#error assertions required
#endif
#include <cassert>
#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <chrono>
#include <gmpxx.h>
using Z=mpz_class;
using U=unsigned long;
using I=__int128;
using namespace std;
constexpr int E=20000;
constexpr U K=U(1)<<59;
int n,q,d,a,M,crt;
U upper,target,visits=0,hits=0,cfs=0,fallback=0;
vector<int> P,inv;
vector<U>S,w;
vector<vector<int>> allowed;
int pick[60];
Z ten113("1"+string(113,'0'));
Z gap,den,W,G,b0,b1,qq,rr;
Z power(const Z& x,unsigned long k){
 Z y;mpz_pow_ui(y.get_mpz_t(),x.get_mpz_t(),k);return y;
}
void one(){
 ++hits;
 W=1;G=0;
 for(int i=0;i<n;i++){G*=pick[i];G+=W;W*=pick[i];}
 if(n==58){
  assert(G%d==0);
  Z X=G/d;assert((W-a*X)%d==0);
  Z Y=(W-a*X)/d,det=Y*Y-4*X;
  assert(det<0 || !mpz_perfect_square_p(det.get_mpz_t()));
  return;
 }
 gap=d*W-a*G;den=a*W;
 if(gap<=0)return;
 assert(gap*1000000000000UL>den && gap<den && W>ten113);
 ++cfs;
 b0=den;b1=gap;
 Z C=1;
 // All approximations below are positive proper fractions.
 bool first=true;
 while(b1>0){
  mpz_tdiv_qr(qq.get_mpz_t(),rr.get_mpz_t(),b0.get_mpz_t(),b1.get_mpz_t());
  if(!first && qq>C) C=qq;
  first=false;b0.swap(b1);b1.swap(rr);
 }
 C+=2;
 Z L=4*den/gap;
 assert(800000000000000UL*C*C*power(L,5)<W);
 if(4000000000UL*power(C,4)*power(L,7)>=W){
   ++fallback;
   Z x0=den/gap+1;
   Z rmax=3*den*x0/(gap*x0-den);
   assert(130000000UL*C*power(rmax,3)*L<W);
 }
}
void gen(int i,int r,U s,int mod){
 if(r==1){
  ++visits;
  if(s>=upper)return;
  if(n==58){
   const auto& V=allowed[mod];
   for(int j:V){
    if(j<i)continue;
    if(s+w[j]<target)break;
    if(s+w[j]<=upper){pick[n-1]=P[j];one();}
   }
  }else{
   for(int j=i;j<(int)P.size() && s+w[j]>=target;j++){
    if(s+w[j]<=upper){pick[n-1]=P[j];one();}
   }
  }
  return;
 }
 for(;i+r<=(int)P.size() && s+S[i+r]-S[i]>=target;i++){
  pick[n-r]=P[i];int next=mod+inv[i];if(next>=M)next-=M;
  gen(i+1,r-1,s+w[i],next);
 }
}
int main(int argc,char**argv){
 assert(argc==3 && sizeof(U)==8);
 auto start=chrono::steady_clock::now();
 q=atoi(argv[1]);n=atoi(argv[2]);assert((q==5||q==7)&&(n==57||n==58));
 d=6*q;a=5*q+6;M=d*d;
 for(crt=0;crt<M;crt++)if((crt-2)%4==0&&(crt-3)%9==0&&(crt-q)%(q*q)==0)break;
 assert(crt<M);
 allowed.resize(M);S={0};
 for(int j=5;j<=E;j++){
   bool prime=j!=q;for(int h=2;h*h<=j;h++)if(j%h==0)prime=false;
   if(!prime)continue;
   int t=0;while(t<M && j*t%M!=1)t++;assert(t<M);
   allowed[(crt-t+M)%M].push_back(P.size());
   inv.push_back(t);P.push_back(j);
   w.push_back(K/j);S.push_back(S.back()+K/j);
 }
 upper=U(I(d)*K/a);
 target=upper-K/180000-(58-n)*(K/E+1)-62;
 assert(S[55]+3*(K/E+1)+60<upper-K/180000-1);
 gen(0,n,0,0);
 cout<<"q="<<q<<" n="<<n<<" prefixes="<<visits<<" window="<<hits<<" cfs="<<cfs<<" fallback="<<fallback<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
