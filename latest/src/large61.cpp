// Search k=61, H=126, in a specified inclusive interval of largest primes.
// Keeps a single segmented prime table; the admissible cores are generated afresh.
// C++20, -O3, do not disable assertions.  Requires volume.cpp.
#define VOLUME_LIBRARY
#include "volume.cpp"
namespace bigtail{
constexpr U minp=2000000001ULL,maxp=40571397028ULL;
constexpr int qmax=5700,n=60,bits=26;
constexpr U mask=(U(1)<<bits)-1,parity=U(1)<<63;
U symbol[63][512];
struct Sign { U s,l; };
struct Record {U sig,x; I next;};
Sign pref[62];
vector<Sign> one;
U beginP,endP;
Need target;
U bases,primes,visits,passing,leaves;
vector<I> head;
vector<Record> data;
int pos[n];
int bigcost(U p){
    assert(p>=2 && p<=maxp);
    int l=63-__builtin_clzll(p);
    U z=p<<(60-l);
    for(int i=0;i<20;i++){
        z=U(W(z)*z>>60);
        bool up=z>=U(1)<<61;
        if(up)z>>=1;
        l=2*l+up;
    }
    return l;
}
Need big(U p){return {L((scale+p-1)/p),bigcost(p)};}
bool negative(U x,U p){
    U y=1;x%=p;
    for(U j=p/2;j;j>>=1,x=U(W(x)*x%p))if(j&1)y=U(W(y)*x%p);
    assert(y==0||y==1||y==p-1);
    return y==p-1;
}
inline U signature(U p){
    U y=p%4==1?parity:0;
    for(int j=0;j<63;j++)y|=symbol[j][p%dataP[j+1].p];
    return y;
}
void init(){
    prepare(202000);
    assert(U(202000)*202000>maxp && dataP[63].p<512);
    for(int i=0;i<63;i++){
        int q=dataP[i+1].p;
        for(int j=1;j<q;j++)if(negative(j,q))symbol[i][j]=U(1)<<i;
    }
    for(int j=0;j<lowerP(qmax+1);j++){
        U p=dataP[j].p;
        assert(bigcost(p)==dataP[j].c);
        one.push_back({signature(p),(1<=j&&j<=63)?U(1)<<(j-1):0});
    }
    pref[0]={0,parity};
    for(int j=0;j<n;j++)pref[j+1]={pref[j].s^one[j].s,pref[j].l|one[j].l};
    assert(prefix[61].w-item(bits).w+big(minp).w<2*scale);
}
void sieve(){
    constexpr U step=1<<19;
    vector<unsigned char> b(step);
    head.assign(mask+1,0);
    data.clear();
    data.reserve(31500000);
    for(U lo=beginP;lo<=endP;lo+=step){
        U hi=min(endP,lo+step-1);
        fill(b.begin(),b.end(),1);
        for(auto a:dataP){
            U p=a.p;
            if(p*p>hi)break;
            for(U k=max(p*p,(lo+p-1)/p*p);k<=hi;k+=p)b[k-lo]=0;
        }
        for(U p=lo;p<=hi;p++)if(b[p-lo]){
            U v=signature(p);
            assert(data.size()<31500000);
            data.push_back({v,p,head[v&mask]});
            head[v&mask]=I(data.size());primes++;
        }
    }
}
void audit(int r,U x){
    passing++;
    U p[n+1];int parityCount=0;Need sum=big(x);
    for(int i=0;i<n;i++){
        int j=i<r?i:pos[i];
        p[i]=dataP[j].p;
        sum=sum+item(j);
    }
    p[n]=x;
    if(sum.w<2*scale||sum.c>126*lg10)return;
    for(int i=0;i<=n;i++){
        assert(i==0?p[i]==2:p[i]>p[i-1]);
        parityCount+=p[i]%4==1;
    }
    if(parityCount%4!=2)return;
    for(int i=1;i<=n;i++){
        U v=1;
        for(int j=0;j<=n;j++)if(i!=j)v=U(W(v)*p[j]%p[i]);
        assert(v!=0);
        if(negative(v,p[i]))return;
    }
    printf("LEAF");for(U y:p)printf(" %llu",y);puts("");fflush(stdout);leaves++;
}
template<bool count> void cores(int r,int stop,Need z,U sig,U live){
    if(!prefix[r].fits(z))return;
    if(r==stop||r<=1){
        bases++;
        if constexpr(!count){
            sig^=pref[r].s;live|=pref[r].l;
            assert((live&mask)==mask);
            for(I j=head[sig&mask];j;j=data[j-1].next){
                ++visits;
                if(!((data[j-1].sig^sig)&live))audit(r,data[j-1].x);
            }
        }
        return;
    }
    for(int j=r-1;j<stop&&(prefix[r-1]+item(j)).fits(z);j++){
        pos[r-1]=j;
        cores<count>(r-1,j,z-item(j),sig^one[j].s,live|one[j].l);
    }
}
int run(int argc,char** argv){
    assert(argc==5);
    U l=strtoull(argv[1],nullptr,10),u=strtoull(argv[2],nullptr,10);
    U step=strtoull(argv[3],nullptr,10);bool count=string(argv[4])=="count";
    assert(minp<=l&&l<=u&&u<=maxp&&step>0&&step<=600000000);
    assert(count||string(argv[4])=="run");
    printf("BEGIN k=61 H=126 low=%llu top=%llu step=%llu q=%d bits=%d mode=%s\n",l,u,step,qmax,bits,argv[4]);fflush(stdout);
    init();
    double st=wall(); U totalp=0,totalc=0,totalv=0,totalf=0,totall=0,nb=0;
    for(beginP=l;beginP<=u;beginP+=step){
        endP=min(beginP+step-1,u);
        bases=primes=visits=passing=leaves=0;
        target=Need{2*scale,126*lg10}-big(beginP);
        if(count)cores<true>(n,(int)one.size(),target,0,0);
        else{sieve();cores<false>(n,(int)one.size(),target,0,0);}
        totalp+=primes;totalc+=bases;totalv+=visits;totalf+=passing;totall+=leaves;nb++;
        printf("SEG low=%llu top=%llu w=%lld c=%lld primes=%llu cores=%llu comparisons=%llu hits=%llu leaves=%llu sec=%.4f\n",
          beginP,endP,(long long)target.w,(long long)target.c,primes,bases,visits,passing,leaves,wall()-st);
        fflush(stdout);
    }
    printf("DONE k=61 H=126 low=%llu top=%llu segments=%llu primes=%llu cores=%llu comparisons=%llu hits=%llu leaves=%llu sec=%.4f\n",
        l,u,nb,totalp,totalc,totalv,totalf,totall,wall()-st);
    return 0;
}
}
int main(int argc,char** argv){return bigtail::run(argc,argv);}
