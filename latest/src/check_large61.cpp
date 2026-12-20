// Independent checks for large61.cpp.  Read lines "left right" from stdin.
// Counts primes with the combinatorial sieve on distinct integer quotients.
// Counts admissible cores with a single multi-threshold traversal, no signatures.
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <cmath>
#ifdef NDEBUG
#error Enable checks
#endif
using namespace std;
using Z=int64_t;
Z pi_count(Z n){
    if(n<2)return 0;
    int v=int(sqrt((long double)n));
    assert(Z(v)*v<=n&&n<Z(v+1)*(v+1));
    vector<Z> low(v+1),high(v+1);
    for(int i=1;i<=v;i++){low[i]=i-1;high[i]=n/i-1;}
    for(int p=2;p<=v;p++)if(low[p]!=low[p-1]){
        Z pre=low[p-1],pp=Z(p)*p;
        int until=int(min<Z>(v,n/pp));
        for(int j=1;j<=until;j++){
            Z div=Z(j)*p;
            high[j]-=(div<=v?high[div]:low[n/div])-pre;
        }
        for(int j=v;j>=pp;--j)low[j]-=low[j/p]-pre;
    }
    return high[1];
}
constexpr Z K=10000000000000000LL;
Z w(Z x){return K/x+(K%x!=0);}
Z c(Z x){
    int b=0;
    while((Z(1)<<(b+1))<=x)b++;
    __uint128_t z=__uint128_t(x)<<(60-b);
    for(int j=0;j<20;j++){
        z*=z;
        b*=2;
        if(z>=(__uint128_t(1)<<121)){++b;z>>=61;}
        else z>>=60;
    }
    return b;
}
Z wp[1024],cp[1024],comb[1024][34];
int tot=0;
vector<Z> lower,upper,partial;
inline int boundary(int a,int b,Z W,Z C){
    while(a<b){
        int mid=(a+b)/2;
        if(W>=lower[mid]&&C<=upper[mid])a=mid+1;
        else b=mid;
    }
    return a;
}
Z nodes=0;
void count(int size,int n,Z W,Z C,int lo,int hi){
    assert(size<=n);
    nodes++;
    hi=boundary(lo,hi,W+wp[size],C+cp[size]);
    if(hi<=lo)return;
    // If even the largest size members fit, every choice is good.
    int full=boundary(lo,hi,W+wp[n]-wp[n-size],C+cp[n]-cp[n-size]);
    if(full>lo){
        assert(comb[n][size]<1000000000000LL);
        partial[lo]+=comb[n][size];partial[full]-=comb[n][size];
        lo=full;
        if(hi<=lo)return;
    }
    assert(size>0&&n>size);
    int m=size-1;
    for(int i=size;i<=n;i++){
        Z w1=W+wp[i]-wp[i-1],c1=C+cp[i]-cp[i-1];
        if(w1+wp[m]<lower[lo]||c1+cp[m]>upper[lo])break;
        count(m,i-1,w1,c1,lo,hi);
    }
}
int main(){
    vector<Z> left,right;
    Z x,y;
    while(cin>>x>>y){
        assert(x>=2000000001&&x<=y&&y<=40571397028LL);
        if(!right.empty())assert(x==right.back()+1);
        left.push_back(x);right.push_back(y);
        lower.push_back(2*K-w(x));upper.push_back(126*3483295-c(x));
    }
    assert(!left.empty());
    Z W=0,C=0;
    int i=0;
    for(int p=2;p<=5700;p++){
        int q=2;while(q*q<=p&&p%q)++q;
        if(q*q<=p)continue;
        if(++i<=27){W+=w(p);C+=c(p);continue;}
        wp[tot+1]=wp[tot]+w(p);cp[tot+1]=cp[tot]+c(p);++tot;
    }
    for(i=0;i<=tot;i++){
        comb[i][0]=1;
        for(int j=1;j<=min(i,33);j++)
            comb[i][j]=min<Z>(1000000000000LL,comb[i-1][j-1]+comb[i-1][j]);
    }
    partial.resize(left.size()+1);
    count(33,tot,W,C,0,(int)left.size());
    Z cc=0,previous=pi_count(left[0]-1);
    for(size_t j=0;j<left.size();j++){
        cc+=partial[j];
        Z np=pi_count(right[j]);
        cout<<left[j]<<' '<<right[j]<<' '<<lower[j]<<' '<<upper[j]<<' '<<np-previous<<' '<<cc<<'\n';
        previous=np;
    }
}
