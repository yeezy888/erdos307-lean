#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
using I=__uint128_t;
using U=unsigned long long;
int main(){
 const U m=200000000;
 vector<bool> composite(m+1);
 vector<unsigned> primes;
 for(U i=2;i<=m;i++){
   if(composite[i])continue;
   primes.push_back(i);
   for(U v=i*i;v<=m;v+=i)composite[v]=true;
 }
 U idx,high,low,start,end,steps=0;
 I K=I(1)<<94;
 while(cin>>idx>>high>>low>>start>>end){
   I b=(I(high)<<64)+low;
   auto it=lower_bound(primes.begin(),primes.end(),start);
   for(;it!=primes.end() && *it<=end;++it){
     ++steps;
     U x=*it;
     I D=b*x-K;
     I A=K*x;
     assert(D>8192*x);
     I y_max=A/(D-8192*x);
     if(y_max>x && y_max*(D+x)>A)cout<<idx<<' '<<x<<'\n';
   }
 }
 cerr<<"Alternate prime scan count "<<steps<<'\n';
}
