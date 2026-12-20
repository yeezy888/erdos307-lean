// Deterministic trial-division certificate via a primorial wheel and
// consecutive-point shifts (Bostan--Gaudry--Schost, Costa--Harvey).
// Only integer arithmetic; use gmp/gmpxx. Optional FLINT multiplication.
// Run "wheel R.txt W M blocksCutoff". M is a power of 2. See proof notes.
#ifdef NDEBUG
#error Keep all assertions enabled
#endif
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <dlfcn.h>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Z=mpz_class;
using L=mp_limb_t;
using Wide=__uint128_t;
using Block=vector<L>;
using Mul=L(*)(L*,const L*,long,const L*,long);
Mul fast=nullptr;
static_assert(sizeof(L)==8 && sizeof(long)==8 && GMP_NAIL_BITS==0);
Z R;
long W,M,H,phi,stride,maxb;
vector<long> wheel;
auto origin=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-origin).count();}
Z mod(const Z& a){Z b;mpz_mod(b.get_mpz_t(),a.get_mpz_t(),R.get_mpz_t());return b;}
Z gcdR(const Z& a){Z b;mpz_gcd(b.get_mpz_t(),a.get_mpz_t(),R.get_mpz_t());return b;}
Z inverse(const Z& a){
 Z v;
 if(!mpz_invert(v.get_mpz_t(),a.get_mpz_t(),R.get_mpz_t())){
   cout<<"nonunit "<<a<<" has gcd "<<gcdR(a)<<endl;
   exit(21);
 }
 return v;
}
Z power(const Z& a,long n){
 Z z;mpz_powm_ui(z.get_mpz_t(),a.get_mpz_t(),n,R.get_mpz_t());return z;
}
void storeZ(L *dst,const Z& x){
 assert(x>=0&&x<R);
 size_t used=0;
 mpz_export(dst,&used,-1,sizeof(L),0,0,x.get_mpz_t());
 assert(used<=size_t(stride));
}
Z recover(const L* p){
 Z z;mpz_import(z.get_mpz_t(),stride,-1,sizeof(L),0,0,p);return z;
}
void mulcheck(L* c,const L* a,const L* b,long n){
 if(fast)fast(c,a,n,b,n);
 else mpn_mul_n(c,a,b,n);
 // Independent checks on the packed product. Not used for excluding primes.
 for(L p:{2305843009213693951UL,18446744073709551557UL}){
   L x=mpn_mod_1(a,n,p),y=mpn_mod_1(b,n,p),z=mpn_mod_1(c,2*n,p);
   assert(Wide(x)*y%p==z);
 }
}
Z direct(long m,long index){
 // F_m(index H) = product_{|t|<mW/2, (t,W)=1} (index H + t).
 // W/2 is a multiple of every prime dividing W.
 Z z=1;long steps=0;
 const long begin=H*index-W*m/2;
 for(long i=0;i<m;i++)for(long t:wheel){
   mpz_mul_si(z.get_mpz_t(),z.get_mpz_t(),begin+i*W+t);
   if((++steps&31)==0)mpz_mod(z.get_mpz_t(),z.get_mpz_t(),R.get_mpz_t());
 }
 return mod(z);
}
vector<Z> initial(){
 vector<Z> t(phi+1);
 for(long i=0;i<=phi/2;i++){
   t[phi/2+i]=direct(1,i);
   t[phi/2-i]=t[phi/2+i];
 }
 return t;
}
void verify(const vector<Z>& x,long m){
 const long d=phi*m;
 assert(long(x.size())==d+1);
 for(long i=0;i<=d;i++)assert(x[i]==x[d-i]&&x[i]>=0&&x[i]<R);
 const long step=d<1100?1:d;
 for(long i=0;i<=d/2;i+=step)assert(x[i+d/2]==direct(m,i));
 for(long i:{d/2,1L,d/3,d/7+1,(379103L*m+479)% (d/2+1)})
   assert(x[i+d/2]==direct(m,i));
}
// If p(i) = F_m((i-d/2) H), construct p(j-d/2 + mW/(2H))
// at j=0,...,2d. The denominator in Lagrange's formula is a unit
// checked with mpz_invert, even if the modulus is composite.
vector<Z> advanceLevel(vector<Z> sample,long m){
 const long d=m*phi;
 const long n=d+1;
 const long limit=3*d+1;
 long parts=1;
 while((n+parts-1)/parts>maxb)parts*=2;
 const long b=(n+parts-1)/parts;
 const long limbs=b*stride;
 cout<<"shift m="<<m<<" d="<<d<<" parts="<<parts<<" block="<<b<<" seconds="<<sec()<<endl;
 // Polynomial X has coefficients (-1)^(d-i) binom(d,i) p(i).
 Block X(parts*limbs,0);
 Z coef=1,fact=1;
 for(long i=0;i<=d;i++){
   Z r=mod(coef*sample[i]);storeZ(&X[i*stride],r);
   if(i<d){
     fact=mod(fact*(i+1));
     coef=mod(coef*(i-d)*inverse(i+1));
   }
 }
 assert(coef==1);
 vector<Z>().swap(sample);
 const long start=m*W/2-3*(d/2)*H;
 // Y has coefficients (start+kH)^(-1), k=0,...,3d.
 // Only packed coefficients d,...,3d of X*Y are required.
 // Each is at most (d+1)*(R-1)^2 < 2^(64*stride), so no carries.
 assert((d+1)*(R-1)*(R-1)<(Z(1)<<(64*stride)));
 Block C((2*d+1)*stride,0);
 long products=0;
 {
   Block Y(limbs),prod(2*limbs);
   for(long j=0;j*b<limit;j++){
     fill(Y.begin(),Y.end(),0);
     for(long t=0;t<b&&j*b+t<limit;t++)storeZ(&Y[t*stride],inverse(start+(j*b+t)*H));
     for(long i=0;i<parts;i++){
       const long offset=(i+j)*b,lo=max(d,offset),hi=min(limit,offset+2*b);
       if(lo>=hi)continue;
       mulcheck(prod.data(),&X[i*limbs],Y.data(),limbs);
       L* dst=&C[(lo-d)*stride];
       auto carry=mpn_add_n(dst,dst,&prod[(lo-offset)*stride],(hi-lo)*stride);
       assert(!carry);
       products++;
     }
     if(parts>=2)cout<<"  chunk "<<j+1<<"/"<<(limit+b-1)/b<<" multiplications="<<products<<" time="<<sec()<<endl;
   }
 }
 Block().swap(X);
 Z weight=inverse(mod(fact*power(H,d)));
 for(long i=0;i<=d;i++)weight=mod(weight*(start+i*H));
 vector<Z> y(2*d+1);
 for(long j=0;j<=2*d;j++){
   Z z=recover(&C[j*stride]);
   y[j]=mod(weight*mod(z));
   if(j!=2*d)weight=mod(weight*(start+(d+j+1)*H)*inverse(start+j*H));
 }
 Block().swap(C);
 // F_m is even. F_2m(x)=F_m(x-mW/2)*F_m(x+mW/2).
 for(long j=0;j<=d;j++){
   Z t=mod(y[j]*y[2*d-j]);
   y[j]=t;
   y[2*d-j]=t;
 }
 return y;
}
int main(int argc,char**argv){
 if(argc!=5){cerr<<"wheel modulus.txt W M maximum_block_length\n";return 2;}
 ifstream f(argv[1]);f>>R;assert(f&&R>1);
 W=stol(argv[2]);M=stol(argv[3]);maxb=stol(argv[4]);
 assert(W>=12&&W<=100000&&W%4==0&&M>=1&&M<=65536&&!(M&(M-1))&&maxb>=8);
 H=W*M;
 for(long i=1;i<W;i++)if(gcd(W,i)==1)wheel.push_back(i);
 phi=wheel.size();
 assert(phi%2==0&&gcdR(W)==1);
 assert(Wide(H)*phi*M*3<(Wide(1)<<62));
 long bits=mpz_sizeinbase(R.get_mpz_t(),2);
 stride=(2*bits+32+63)/64;
 if(const char* lib=getenv("FLINT_LIBRARY")){
   void* h=dlopen(lib,RTLD_NOW|RTLD_LOCAL);
   if(!h){cerr<<dlerror()<<endl;return 5;}
   fast=reinterpret_cast<Mul>(dlsym(h,"flint_mpn_mul"));
   auto threads=reinterpret_cast<void(*)(int)>(dlsym(h,"flint_set_num_threads"));
   assert(fast&&threads);threads(3);
 }
 cout<<"bits="<<bits<<" W="<<W<<" phi="<<phi<<" M="<<M<<" H="<<H<<" stride="<<stride
     <<" maxb="<<maxb<<" backend="<<(fast?"FLINT":"GMP")<<endl;
 vector<Z> x=initial();verify(x,1);
 cout<<"initial OK seconds="<<sec()<<endl;
 for(long m=1;m<M;m*=2){
   x=advanceLevel(std::move(x),m);
   verify(x,2*m);
   cout<<"level "<<2*m<<" OK sample="<<(x.back()%1000000007L)<<" seconds="<<sec()<<endl;
 }
 Z result=1;
 for(long j=phi*M/2;j<=phi*M;j++)result=mod(result*x[j]);
 const long upper=(phi*M/2)*H+H/2;
 if(upper<=10000000){
   Z directprod=1;
   for(long i=1;i<=upper;i++)if(gcd(i,W)==1)directprod=mod(directprod*i);
   for(long i=1;i<H/2;i++)if(gcd(i,W)==1)directprod=mod(directprod*(-i));
   assert(result==directprod);
   cout<<"direct multiplication agrees\n";
 }
 cout<<"inclusive upper bound="<<upper<<"\nresidue="<<result<<"\ngcd="<<gcdR(result)
     <<"\nseconds="<<sec()<<endl;
 return gcdR(result)==1?0:11;
}
