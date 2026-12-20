// Full integer check for the 61-prime height estimate.
// Requires a GMP build with 64-bit unsigned long. No floating point tests.
#include <gmpxx.h>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <chrono>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using Z=mpz_class;
using U=unsigned long;
using I=__int128;
using namespace std;
constexpr int L=59;
const I unit=I(1)<<100;
vector<int> primes;
vector<I> prefix{0};
array<int,L> p;
Z H;
U sub=0,super=0,live=0,jobs=0,leaves=0,cfs=0,divs=0,matches=0,steps=0;
int workers=1,id=0;
U limit=100000;
const I low=2*unit-unit/3000-1;
struct Check {
 Z W,F,D,den,R[L+1],cut[L+1],threshold[L+1],allowed[L+1],x[2];
 Z a,b,c,r,e,prev;
 void exact(const Z& m, const Z& mdot, const Z& shift) {
   ++divs;
   Z edot=0;
   for(int l:p) if(mpz_divisible_ui_p(e.get_mpz_t(),l)) edot+=e/l;
   Z err=shift*e-den*edot;
   if(abs(err)!=b)return;
   ++matches;
   Z g=m*e,h=W/g,G=mdot*e+m*edot;
   assert((F-h*G)%g==0);
   Z J=(F-h*G)/g,delta=W-G*J;
   if(delta>0 && (h*h+g*J)%delta==0 && (g*g+h*G)%delta==0){
      cerr<<"Integral split! g="<<g<<" h="<<h<<endl; abort();
   }
 }
 void fractions(int i, const Z& m, const Z& mdot, const Z& shift){
   ++cfs;
   a=den; mpz_mod(b.get_mpz_t(),shift.get_mpz_t(),den.get_mpz_t());
   prev=0; e=1;
   while(e<=cut[i]){
     ++steps;
     if(b<=threshold[i] && mpz_divisible_p(R[i].get_mpz_t(),e.get_mpz_t())) exact(m,mdot,shift);
     if(b==0)break;
     mpz_fdiv_qr(c.get_mpz_t(),r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
     mpz_addmul(prev.get_mpz_t(),e.get_mpz_t(),c.get_mpz_t());
     a.swap(b);b.swap(r);prev.swap(e);
   }
 }
 void both(int i,const Z& m,const Z& mdot){
   Z shift=2*(W/m)*mdot;
   for(int j=0;j<2;j++)fractions(i,m,mdot,x[j]-shift);
 }
 void split(int i,const Z& m,const Z& mdot,const Z& n,const Z& ndot){
   if(m+n<=allowed[i]){
     ++leaves;
     both(i,m,mdot);both(i,n,ndot);
     return;
   }
   assert(i<L);
   int l=p[L-1-i];
   split(i+1,l*m,l*mdot+m,n,ndot);
   split(i+1,m,mdot,l*n,l*ndot+n);
 }
 void run(){
   ++jobs;
   den=2*W; D=sqrt(Z(F*F-den*den)); assert(D>0);
   x[0]=F-D;x[1]=F+D;
   R[0]=W;
   for(int i=1;i<=L;i++){
      R[i]=R[i-1]/p[L-i];
      cut[i]=sqrt(R[i]); threshold[i]=(W-1)/cut[i];
      // 2.12 W^2 R (m+n)/(D H) + sqrt(R) < W / sqrt(R).
      allowed[i]=100*(W-R[i]-1)*D*H/(212*W*W*R[i]*(cut[i]+1));
      if(allowed[i]>=W/R[i]+1)break;
   }
   split(1,p[L-1],1,1,0);
 }
} C;
void dfs(int n,int i,I s,int odd){
 if(n==L){
   if(s+L<low)return;
   C.W=1;for(int l:p)C.W*=l;
   C.F=0;for(int l:p)C.F+=C.W/l;
   if((2*C.W-C.F)*3000>C.W)return;
   assert(C.W<Z("1"+string(115,'0')));
   if(C.F<=2*C.W){
     ++sub;assert((2*C.W-C.F)*1000000000>C.W);return;
   }
   ++super;
   if((odd&3)==3)return;
   if(live++%workers==id && jobs<limit)C.run();
   return;
 }
 for(;i+L-n<=(int)primes.size() && s+prefix[i+L-n]-prefix[i]+L>=low;i++){
   int l=p[n]=primes[i]; dfs(n+1,i+1,s+unit/l,odd+(l%4==3));
 }
}
int main(int argc,char**argv){
 auto start=chrono::steady_clock::now();
 mpz_ui_pow_ui(H.get_mpz_t(),10,150);
 if(argc>1)workers=atoi(argv[1]);
 if(argc>2)id=atoi(argv[2]);
 if(argc>3)limit=stoul(argv[3]);
 assert(0<=id && id<workers);
 for(int l=2;l<=1200;l++){
    bool prime=true;for(int d=2;d*d<=l;d++)if(l%d==0)prime=false;
    if(prime){primes.push_back(l);prefix.push_back(prefix.back()+unit/l);}
 }
 assert(prefix[58]+58+unit/1200+1<low);
 dfs(0,0,0,0);
 cout<<"id="<<id<<"/"<<workers<<" sub="<<sub<<" super="<<super<<" live="<<live<<" jobs="<<jobs<<" leaves="<<leaves<<" cfs="<<cfs<<" steps="<<steps<<" divisors="<<divs<<" matches="<<matches<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
