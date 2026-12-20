// Feed python3 -B src/wide61.py to stdin. Unsigned 64-bit products below 2^64.
#ifdef NDEBUG
#error checks required
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
using P=uint32_t;
constexpr U lo=2000000001, hi=4057139702, step=1<<19;
constexpr int n=60, bits=16;
struct Core{U sig=0,active=U(1)<<63; P cap=0; array<P,n> v={};};
vector<int> primes;
U luts[63][512];
bool neg(U a,U p){
    U x=1;
    for(U j=p/2;j;j/=2,a=a*a%p)if(j&1)x=x*a%p;
    return x==p-1;
}
U signature(P p){
    U x=U(p%4==1)<<63;
    for(int j=0;j<63;j++)x|=luts[j][p%primes[j+1]];
    return x;
}
bool audit(const Core& c,P p) {
    array<P,n+1> v;
    copy(c.v.begin(),c.v.end(),v.begin());v[n]=p;
    int mod=0;
    for(P a:v)mod+=a%4==1;
    if(mod%4!=2)return false;
    for(int i=1;i<=n;i++){
        U g=1;
        for(int j=0;j<=n;j++)if(i!=j)g=g*v[j]%v[i];
        assert(g!=0);
        if(neg(g,v[i]))return false;
    }
    #pragma omp critical(printwide)
    {
        printf("LEAF");for(P a:v)printf(" %u",a);puts("");fflush(stdout);
    }
    return true;
}
int main(){
    vector<unsigned char> composite(65001,0);
    for(int j=2;j<=65000;j++)if(!composite[j]){
        primes.push_back(j);
        if(j<256)for(int t=j*j;t<=65000;t+=j)composite[t]=1;
    }
    static_assert(U(65000)*65000>hi);
    assert(primes[63]<512);
    for(int j=0;j<63;j++)
        for(int r=1;r<primes[j+1];r++)
            if(neg(r,primes[j+1]))luts[j][r]=U(1)<<j;
    constexpr U m=(U(1)<<bits)-1;
    vector<vector<Core>> table(1<<bits);
    int nc=0; Core c;
    while(scanf("%u",&c.cap)==1){
        assert(lo<=c.cap&&c.cap<=hi);
        c.sig=0;c.active=U(1)<<63;
        for(P& v:c.v){
            int ok=scanf("%u",&v);assert(ok==1&&v<=570);
            int k=lower_bound(primes.begin(),primes.end(),v)-primes.begin();
            assert(primes[k]==(int)v);
            c.sig^=signature(v);
            if(1<=k&&k<=63)c.active|=U(1)<<(k-1);
        }
        assert((c.active&m)==m&&c.v[0]==2&&is_sorted(c.v.begin(),c.v.end())
            &&adjacent_find(c.v.begin(),c.v.end())==c.v.end());
        table[c.sig&m].push_back(c);
        nc++;
    }
    assert(feof(stdin)&&nc==65665);
    printf("BEGIN start=%llu stop=%llu cores=%d\n",(unsigned long long)lo,(unsigned long long)hi,nc);fflush(stdout);
    unsigned long long nprime=0,checked=0,leaves=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:nprime,checked,leaves)
    for(U left=lo;left<=hi;left+=step){
        vector<unsigned char> flags(step,1);
        U high=min(hi,left+step-1);
        for(U p:primes){
            if(p*p>high)break;
            for(U j=max(p*p,(left+p-1)/p*p);j<=high;j+=p)flags[j-left]=0;
        }
        for(U p=left;p<=high;p++)if(flags[p-left]){
            nprime++;
            U t=signature(p);
            for(auto const& entry:table[t&m]){
                if(p>entry.cap||((t^entry.sig)&entry.active))continue;
                checked++;
                leaves+=audit(entry,p);
            }
        }
    }
    printf("DONE start=%llu stop=%llu cores=%d primes=%llu filtered=%llu leaves=%llu\n",
        (unsigned long long)lo,(unsigned long long)hi,nc,nprime,checked,leaves);
}

