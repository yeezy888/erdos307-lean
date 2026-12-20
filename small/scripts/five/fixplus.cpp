// Exact fixed-prefix certificate for a five-prime side at level 63.
// Compile with asserts enabled, link GMP and GMPXX.
#ifdef NDEBUG
#error Assertions are required.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using namespace std;
using Z=mpz_class;
using Q=mpq_class;
using u64=unsigned long;
const int E=1000000;
const int LIM=1200;
using I=__int128;
const I K=I(1)<<90;
const I ceiling=(K+E-1)/E;
Z large(I x){
 assert(x>0);
 return (Z(u64(x>>64))<<64)+u64(x);
}
Q reduced_ratio(unsigned a,unsigned b){Q x(a,b);x.canonicalize();return x;}
vector<unsigned> primes;
struct Stats {
 u64 prefixes=0, feasible=0, nodes=0, cfs=0, closed=0, leaves=0, failed=0,max_depth=0;
} total;

Z power(const Z& x,unsigned n){
 Z ans;mpz_pow_ui(ans.get_mpz_t(),x.get_mpz_t(),n);return ans;
}
// Upper bound for partial quotients, excluding the integer part.
// For skip=1 also skip the first quotient after the integer part.
// A fraction formed from at least one prime has denominator >1.
Z coefficient(const Z& abs_num,const Z& den,bool skip=false){
 assert(abs_num>0 && abs_num<den);
 ++total.cfs;
 Z a=den,b=abs_num,r,q,c=1;
 while(b!=0){
   mpz_tdiv_qr(q.get_mpz_t(),r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
   if(!skip && q>c)c=q;
   skip=false;
   a.swap(b);b.swap(r);
 }
 return c+2;
}

struct Search{
 int q,r;
 u64 d,a;
 array<unsigned,LIM> p;
 int size;
 array<Q,60> sum;
 array<I,LIM+1> sm;
 I minimum;
 array<Z,60> prod;
 int m,n,j,h,k,b;
 Q target;
 u64 start,first_leaf,first_cf;

 // Each node has reference set product U, and f/(a*U)=target-S(reference).
 // Remaining omissions are w primes from p[0..u), and l extra primes from p[v..].
 bool visit(int w,int u,int l,int v,const Z& U,const Z& f,I mass){
  assert(w>=0 && w<=u && l>=0 && l+v<LIM);
  ++total.nodes;
  total.max_depth=max<u64>(total.max_depth,v+l);

  // sm is the sum of floors of K/p. A valid set has mass >= minimum.
  I rem=minimum-mass+(sm[u]-sm[u-w]);
  if(rem>sm[v+l]-sm[v])return false;
  Z den=a*U;
  if(w==0 && f<=0)return true;
  if(w==0 && l==0){
   ++total.leaves;assert(size==58);
   if(j==0){assert(f!=d*d);return true;}
   Z C=coefficient(f,den,true);
   int e=b/3;
   Z first=(j+1)*den/f;
   if(den<=d*d*C*power(4*C,(e-1)/2)*power(first,e)){
    assert(j>=2);
    // x1*f/den > 1. Thus x2 <= j*den*x1/(f*x1-den).
    // The bound on x1*x2 has its maximum at an endpoint.
    Z L=den/f+1;
    assert(L<=first);
    Z v0=j*den*L*L/(f*L-den);
    Z v1=j*den*first*first/(f*first-den);
    Z pair=max(v0,v1);
    e/=3;
    if(den<=d*d*C*power(4*C,(e-1)/2)*power(pair,e)){
     ++total.failed;
     cerr<<"UNRESOLVED "<<q<<" "<<r<<" "<<j<<" "<<U<<" "<<f<<" "<<C<<endl;
    }
   }
   return true;
  }
  Z H=prod[u]/prod[u-w],Y=1;
  // Majorization. The remaining l reciprocals have total >= rem/K.
  // Upper caps are 1/p[v+i], the common lower bound is 1/E.
  // All rounding here weakens the required total.
  for(int i=0;i<l;i++){
    I pivot=rem-(l-i-1)*ceiling;
    if(pivot<=ceiling){
     Y*=power(E,l-i);break;
    }
    if(pivot*p[v+i]<=K){
     Y=Y*power(E,l-i-1)*large(K)/large(pivot)+1;break;
    }
    Y*=p[v+i];rem-=(K+p[v+i]-1)/p[v+i];
    assert(i+1<l);
  }
  assert(Y>=1);
  Z R=d*d*H*H*power(H*Y,b);
  // If even a coefficient bound of 2 cannot certify, simply recurse.
  if(f!=0 && den>R*2*power(8,(b-1)/2) && abs(f)<den){
   Z C=coefficient(abs(f),den);
   if(den>R*C*power(4*C,(b-1)/2)){
    ++total.closed;return true;
   }
  }
  if(w>0 && (l==0 || h-w<=k-l)){
   for(int i=u-1;i>=w-1;i--){
    unsigned x=p[i];
    Z newU=U/x;
    Z newF=(f+a*newU)/x;
    if(!visit(w-1,i,l,v,newU,newF,mass-K/x))break;
   }
  }else{
   assert(l>0);
   for(int i=v;;i++){
    assert(i+l<LIM);
    unsigned x=p[i];
    if(!visit(w,u,l-1,i+1,U*x,f*x-den,mass+K/x))break;
   }
  }
  return true;
 }
 void run(int q_,int r_){
  q=q_;r=r_;d=6*q*r;a=(5*q+6)*r+6*q;
  ++total.prefixes;
  target=Q(d,a);target.canonicalize();
  int z=0;sum[0]=0;sm[0]=0;prod[0]=1;
  for(auto x:primes){
   if(d%x==0 || a%x==0)continue;
   p[z]=x;
   if(z<58)prod[z+1]=prod[z]*x;
   if(z<58)sum[z+1]=sum[z]+Q(1,x);
   sm[z+1]=sm[z]+K/x;
   z++;if(z==LIM)break;
  }
  assert(z==LIM && p[LIM-1]<E);
  Q eps(1,1000000000000UL);
  if(sum[size]<target-eps)return;
  ++total.feasible;
  m=1;while(sum[m]<target-eps)m++;
  assert(m>=55 && m<=size && sum[m]>target && sum[m-1]+reduced_ratio(59-m,E)+eps<target);
  start=total.nodes;first_cf=total.cfs;first_leaf=total.leaves;
  Z U=prod[m], f=d*U-a*(U/sum[m].get_den())*sum[m].get_num();
  assert(U==sum[m].get_den());
  for(n=m;n<=size;n++){
   j=size-n;b=1;for(int ii=0;ii<j;ii++)b*=3;
   minimum=d*K/a-(j+1)*ceiling-58;
   for(h=0;h<=m;h++){
    k=n-m+h;
    if(sm[m-h]+sm[m+k]-sm[m]<minimum)break;
    if(!k)continue;
    visit(h,m,k,m,U,f,sm[m]);
   }
  }
  cout<<"q="<<q<<" r="<<r<<" m="<<m<<" nodes="<<total.nodes-start
      <<" cfs="<<total.cfs-first_cf<<" leaves="<<total.leaves-first_leaf
      <<" maxdepth="<<total.max_depth<<" failed="<<total.failed<<endl;
 }
};
int main(int argc,char**argv){
 assert(argc==5 && sizeof(unsigned long)==8);
 int q=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]);
 assert((q==5 || q==7 || q==11 || q==13) && lo>q && hi<=200000);
 for(int n=2;n<=200000;n++){
  bool ok=true;for(int t=2;t*t<=n;t++)if(n%t==0)ok=false;
  if(ok)primes.push_back(n);
 }
 auto begin=chrono::steady_clock::now();
 Search s; s.size=atoi(argv[4]);assert(s.size==56 || s.size==58);
 for(auto r:primes)if(r>=lo && r<=hi)s.run(q,r);
 cout<<"size="<<s.size<<" range "<<q<<" "<<lo<<" "<<hi<<" checked="<<total.prefixes
     <<" feasible="<<total.feasible<<" nodes="<<total.nodes<<" cfs="<<total.cfs
     <<" closed="<<total.closed<<" leaves="<<total.leaves<<" maxdepth="<<total.max_depth
     <<" failed="<<total.failed<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<endl;
 return total.failed?1:0;
}
