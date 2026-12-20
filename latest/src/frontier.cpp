// Meet across adjacent positions of an ordered tuple.
// Pivot thresholds may be arbitrary. Their choice by exponential sums is a timing heuristic.
// Requires C++20 and volume.cpp. No assertions may be disabled.
#define VOLUME_LIBRARY
#include "volume.cpp"
#include <map>
#include <set>
#include <sstream>

namespace front {
int k,h,lo,hi;
L A,B,T;
double beta;
Need required;
bool tests=false;
vector<L> cost;
vector<Need> prefixX;
struct Piece { int pivot; Need z; L t; };
struct Level {vector<Piece> left,right; double nl=0,nr=0;};
Level levels[80];

inline L score(Need x){return B*x.c-A*x.w;}
inline Need first(int i){return prefixX[i];}
inline Need range(int i,int n){return prefixX[i+n]-prefixX[i];}
inline Need best(int j,int r){
    assert(r>=1 && j+r<=hi);
    return range(j,r-1)+item(max(lo,j+r-1));
}

void plan(double mass,double volume){
    // Conservative scalar inequality. Sign and non-overflow checked, no use of floating
    // numbers to decide whether to retain a pair.
    A=mass>0?1:0;
    B=mass>0?llround(volume/mass*log(2.)*scale/(300*(1<<20))):1;
    beta=mass>0?mass*300/scale:volume*log(2.)/(1<<20);
    assert(mass>=0&&volume>=0&&beta>0&&B>=0&&B<=1000000000LL&&hi>k&&lo>k-1);
    required={tests?scale/2:scale*2,h*lg10};
    T=score(required);
    cost.resize(hi);prefixX.resize(hi+1);
    for(int j=0;j<hi;j++){
        cost[j]=score(item(j));
        if(j)assert(cost[j]>=cost[j-1]);
        prefixX[j+1]=prefixX[j]+item(j);

    }
    auto rightCost=[](int j,int r)->L{return r?score(best(j,r)):0;};
    printf("SCORE A=%lld B=%lld T=%lld\n",(long long)A,(long long)B,(long long)T);
    // Right coefficients, with the minimum possible exponent subtracted.
    int last[80]={};
    vector<double> right[80];
    for(int i=1;i<k-1;i++){
        int r=k-1-i;
        int j=i;
        while(j+r<hi && (first(i)+item(j)+best(j+1,r)).fits(required))j++;
        last[r]=j;
        right[r].resize(j);
    }
    double g[80]={};g[0]=1;
    for(int j=hi-1;j>=1;j--){
        for(int r=min(k-2,hi-1-j);r>=1;r--)if(j<last[r])right[r][j]=g[r];
        for(int r=min(k-2,hi-j);r>=1;r--){
            if(r==1&&j<lo)continue;
            L c=rightCost(j,r);
            double prev=0;
            if(j+r<hi)prev=g[r]*exp(-beta*(rightCost(j+1,r)-c));
            g[r]=prev+g[r-1]; // every shortest tuple includes j, when inclusion is allowed
        }
    }
    double left[80]={};left[1]=1; // index 0 is forced
    levels[1].left.push_back({0,{0,0},0});levels[1].nl=1;
    for(int j=1;j<hi;j++){
        for(int i=min(j,k-2);i>=1;i--){
            int r=k-1-i;
            if(j>=last[r])continue;
            Need lc=first(i),rc=best(j+1,r),rem=required-item(j);
            if(!(lc+rc).fits(rem))continue;
            L l0=score(lc),r0=score(rc),budget=T-cost[j];
            assert(l0+r0<=budget);
            double wl=left[i],wr=right[r][j];
            assert(isfinite(wl)&&isfinite(wr)&&wl>=1&&wr>=1);
            double x=.5*(beta*(budget-l0-r0)+log(wr)-log(wl));
            L threshold;
            if(x<=0)threshold=l0-1;
            else if(x>=beta*(budget-l0-r0))threshold=budget-r0;
            else threshold=l0+llround(x/beta);
            threshold=max(l0-1,min(budget-r0,threshold));
            // These choices affect only the size of the tables.
            if(i<=k-21 || j==i)threshold=budget-r0;
            if(i==k-2)threshold=l0-1;
            if(i>k-21 && i<k-2)
                printf("CUT i=%d j=%d t=%lld\n",i,j,(long long)threshold);
            if(threshold>=l0){
                levels[i+1].left.push_back({j,rem-rc,threshold});
                levels[i+1].nl+=wl*exp(beta*(threshold-l0));
            }
            if(budget-threshold-1>=r0){
                levels[i].right.push_back({j,rem-lc,budget-threshold-1});
                levels[i].nr+=wr*exp(beta*(budget-threshold-1-r0));
            }
        }
        for(int i=min(j+1,k-2);i>=2;i--)
            left[i]+=left[i-1]*exp(-beta*(cost[j]-cost[i-1]));
    }
    for(int j=lo;j<hi;j++)if((first(k-1)+item(j)).fits(required)){
        levels[k-1].right.push_back({j,{0,0},0});levels[k-1].nr++;
    }
}
// Enumeration routines. Count mode is used only to allocate a table or choose its side.
inline bool fits(Need x,Need z,L s){return x.fits(z)&&score(x)<=s;}
constexpr U many=4000000000000ULL;
U countL(int end,int size,Need z,L s,U cap) {
    if(!size)return 1;
    if(size==1||size==end)return 1;
    if(end<=255 && fits(item(0)+range(end-size+1,size-1),z,s))
        return min(cap,choose[end-1][size-1]);
    U n=0;
    for(int j=size-1;j<end&&fits(first(size-1)+item(j),z,s);j++){
        n+=countL(j,size-1,z-item(j),s-cost[j],cap-n);
        if(n>=cap)return cap;
    }
    return n;
}
inline int stop(int i,Need z,L s){
    int l=i,u=hi;
    while(l<u){
        int j=(l+u)/2;
        if(fits(item(j),z,s))l=j+1;else u=j;
    }
    return l;
}
U countR(int start,int size,Need z,L s,U cap){
    if(!size)return 1;
    if(size==1){int l=max(start,lo);return min<U>(cap,stop(l,z,s)-l);}
    U n=0;
    for(int j=start;j+size<=hi&&fits(best(j,size),z,s);j++){
        n+=countR(j+1,size-1,z-item(j),s-cost[j],cap-n);
        if(n>=cap)return cap;
    }
    return n;
}
U countSide(int a,bool isLeft,U cap){
    U out=0;
    for(Piece u:(isLeft?levels[a].left:levels[a].right)){
        out+=isLeft?countL(u.pivot,a-1,u.z,u.t,cap-out):
                    countR(u.pivot+1,k-a-1,u.z,u.t,cap-out);
        if(out>=cap)return cap;
    }
    return out;
}


void enumerate(int a, U cap);
}
int main(int argc,char**argv){
 using namespace front;
 if(argc<8||argc>10)return 1;
 k=atoi(argv[1]);h=atoi(argv[2]);int low=atoi(argv[3]),top=atoi(argv[4]);
 double alpha=atof(argv[5]),gamma=atof(argv[6]);
 string mode=argv[7];U cap=argc>=9?atoll(argv[8]):25000000;int pick=argc>9?atoi(argv[9]):0;
 tests=mode=="test";
 assert((tests?k>=4:k>=24)&&k<80&&h>0&&h<=180&&low>=3&&top>=low&&top<=150000000&&cap>0);
 prepare(top);binom();
 lo=lowerP(low);hi=lowerP(top+1);assert(hi>lo);
 double t0=wall();
 printf("BEGIN k=%d H=%d low=%d top=%d lo=%d hi=%d mass=%.12g volume=%.12g mode=%s cap=%llu pick=%d\n",k,h,low,top,lo,hi,alpha,gamma,mode.c_str(),cap,pick);
 plan(alpha,gamma);
 printf("PLANNED sec=%.3f\n",wall()-t0);fflush(stdout);
 for(int l=1;l<k;l++){
   if(pick&&k-l!=pick)continue;
   Level &e=levels[l];
   if(!e.right.size()||!e.left.size())continue;
   printf("RANK r=%d L=%zu R=%zu maxL=%d minR=%d approx=%.3g/%.3g",k-l,e.left.size(),e.right.size(),e.left.back().pivot,e.right.front().pivot,e.nl,e.nr);fflush(stdout);
   if(mode=="count"){
      double t=wall();
      U z=countSide(l,true,cap),w=countSide(l,false,cap);
      printf(" exact=%llu/%llu sec=%.3f",z,w,wall()-t);
   }
   puts("");fflush(stdout);
   if(mode=="run"||tests)enumerate(l,cap);
 }
 printf("DONE k=%d H=%d low=%d top=%d sec=%.3f\n",k,h,low,top,wall()-t0);
 return 0;
}
namespace front{



constexpr U parity=U(1)<<63;
struct Step {U sig=0,live=0;};
vector<Step> syms;
Step rowPrefix[80];
static bool neg(int a,int p){
    L x=a%p,v=1;
    for(int i=p/2;i;i>>=1,x=x*x%p)if(i&1)v=v*x%p;
    return v==p-1;
}
void init(){
    syms.resize(hi);
    for(int i=0;i<hi;i++){
        syms[i].sig=dataP[i].p%4==1?parity:0;
        if(i>=1&&i<=63)syms[i].live=U(1)<<(i-1);
    }
    for(int i=1;i<min(64,hi);i++){
        int p=dataP[i].p;vector<U> b(p);
        for(int t=1;t<p;t++)if(neg(t,p))b[t]=U(1)<<(i-1);
        for(int j=0;j<hi;j++)syms[j].sig|=b[dataP[j].p%p];
    }
    for(int i=0;i<k;i++)rowPrefix[i+1]={rowPrefix[i].sig^syms[i].sig,rowPrefix[i].live|syms[i].live};
}
struct Tuple{
    int a,idx[80]; // idx contains either positions [0,a) or positions [a,k)
    template<class F>
    void walkL(int end,int size,Need z,L s,U v,U active,F& f){
        if(size<=1||size==end){
            f(v^rowPrefix[size].sig,active|rowPrefix[size].live,size);
            return;
        }
        for(int j=size-1;j<end&&fits(first(size-1)+item(j),z,s);j++){
            idx[size-1]=j;
            walkL(j,size-1,z-item(j),s-cost[j],v^syms[j].sig,active|syms[j].live,f);
        }
    }
    template<class F>
    void walkR(int start,int size,Need z,L s,U v,U active,F& f){
        if(size==0){f(v,active,0);return;}
        if(size==1){
            int l=max(start,lo),u=stop(l,z,s);
            for(int j=l;j<u;j++){
                idx[k-1]=j;
                f(v^syms[j].sig,active|syms[j].live,0);
            }
            return;
        }
        for(int j=start;j+size<=hi&&fits(best(j,size),z,s);j++){
            idx[k-size]=j;
            walkR(j+1,size-1,z-item(j),s-cost[j],v^syms[j].sig,active|syms[j].live,f);
        }
    }
    template<class F> void scan(bool left,F f){
        for(Piece p:(left?levels[a].left:levels[a].right)){
            int i=p.pivot;
            if(left){
                idx[a-1]=i;
                walkL(i,a-1,p.z,p.t,syms[i].sig,syms[i].live|parity,f);
            }else{
                idx[a]=i;
                walkR(i+1,k-a-1,p.z,p.t,syms[i].sig,syms[i].live|parity,f);
            }
        }
    }
    void recover(bool left,int fill,int* out) const{
        int u=left?0:a,t=left?a:k;
        for(int i=u;i<t;i++)out[i]=i<fill?i:idx[i];
    }
};
static set<vector<int>> passed;
struct Candidate{
    U offset;array<int,80> t;
};
struct Match {
    int a; U cap; bool storeL;
    vector<I> head,next;
    vector<U> signs,act;
    vector<Candidate> cand;
    U inserted=0,base=0,probes=0,cross=0,nblocks=0,tested=0,read=0;
    I mask;
    Tuple stored,probe;
    Match(int a_,U cap_,bool left,int key):a(a_),cap(cap_),storeL(left),mask((I(1)<<key)-1){
        stored.a=a;probe.a=a;
        assert(key<31&&key<a&&cap>0&&cap<UINT32_MAX);
        head.resize(mask+1);
        signs.reserve(cap);act.reserve(cap);next.reserve(cap);
    }
    template<class F> inline void keys(U v,U live,bool isleft,F fn){
        // The right side cannot contain a key index: its first index is at least a.
        U gaps=isleft?(mask&~live):0;
        U root=(v&mask)&~gaps;
        for(U sub=gaps;;sub=(sub-1)&gaps){
            fn(I(root|sub));
            if(!sub)break;
        }
    }
    void flush(){
        if(signs.empty())return;
        assert(base+signs.size()==inserted);
        probe.scan(!storeL,[&](U v,U live,int fill){
            ++probes;
            keys(v,live,!storeL,[&](I bucket){
                for(I j=head[bucket];j;j=next[j-1]){
                    cross++;
                    if(((v^signs[j-1])&(live|act[j-1]))!=0)continue;
                    Candidate h{};
                    h.offset=base+j-1;
                    probe.recover(!storeL,fill,h.t.data());
                    cand.push_back(h);
                }
            });
        });
        base=inserted;nblocks++;
        signs.clear();act.clear();next.clear();
        fill(head.begin(),head.end(),0);
    }
    void audit(const array<int,80>& t){
        if(t[a-1]>=t[a])return;
        assert(t[0]==0&&t[k-1]>=lo&&t[k-1]<hi);
        tested++;
        int p[80];Need sum={};int b=0;
        for(int j=0;j<k;j++){
            assert(t[j]>=0&&t[j]<hi&&(!j||t[j-1]<t[j]));
            p[j]=dataP[t[j]].p;sum=sum+item(t[j]);b+=p[j]%4==1;
        }
        if(!sum.fits(required)||b%4!=2)return;
        for(int i=1;i<k;i++){
            int P=p[i];L x=1;
            for(int j=0;j<k;j++)if(j!=i)x=x*p[j]%P;
            if(neg(x,P))return;
        }
        vector<int> y(p,p+k);
        if(passed.insert(y).second){
            printf("LEAF");for(auto x:y)printf(" %d",x);
            puts("");fflush(stdout);
        }
    }
    void run(){
        stored.scan(storeL,[&](U v,U live,int){
            read++;
            keys(v,live,storeL,[&](I bucket){
                signs.push_back(v);act.push_back(live);next.push_back(head[bucket]);
                head[bucket]=I(signs.size());++inserted;
                if(signs.size()==cap)flush();
            });
        });
        flush();
        if(cand.empty())return;
        sort(cand.begin(),cand.end(),[](const Candidate& x,const Candidate& y){return x.offset<y.offset;});
        U cursor=0;size_t i=0;
        stored.scan(storeL,[&](U v,U live,int fill){
            keys(v,live,storeL,[&](I){
                while(i<cand.size()&&cand[i].offset==cursor){
                    auto& x=cand[i++].t;
                    stored.recover(storeL,fill,x.data());
                    audit(x);
                }
                ++cursor;
            });
        });
        assert(cursor==inserted&&i==cand.size());
    }
};
void enumerate(int a,U cap){
    if(syms.empty())init();
    const double t=wall();
    U cl=countSide(a,true,cap+1),cr=countSide(a,false,cap+1);
    bool left=cl<cr;
    if(cl==cap+1&&cr==cap+1){
        cl=countSide(a,true,many);cr=countSide(a,false,many);
        left=cl<cr;
    }
    U m=min(left?cl:cr,cap);
    int key=min({26,a-1,int(bit_width(m))+1});
    printf("TABLE r=%d cl=%llu cr=%llu store=%s key=%d max=%llu\n",k-a,cl,cr,left?"L":"R",key,m);fflush(stdout);
    size_t before=passed.size();
    Match join(a,m,left,key);
    join.run();
    if((left?cl:cr)<many)assert(join.read==(left?cl:cr));
    assert(join.nblocks*join.cap>=join.inserted&&join.probes%join.nblocks==0);
    printf("LEVEL r=%d stored=%llu expanded=%llu blocks=%llu probes=%llu comparisons=%llu candidates=%zu tested=%llu leaves=%zu sec=%.4f\n",
        k-a,join.read,join.inserted,join.nblocks,join.probes,join.cross,join.cand.size(),join.tested,passed.size()-before,wall()-t);fflush(stdout);
}
}

