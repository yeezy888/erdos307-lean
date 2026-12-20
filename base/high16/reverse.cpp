// A reverse join for the case 16+45, fifteenth prime >= 797.
// All square residues are constructed separately. No floating point, no primality oracle.
#ifdef NDEBUG
#error "run with asserts"
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using T=int64_t;
using U=uint64_t;
using W=__int128_t;
constexpr T L=T(1)<<50;
constexpr int base=62,cap=250000;
constexpr U FULL=(U(1)<<base)-1;
inline U bit(int x){assert(0<=x&&x<64);return U(1)<<x;}
inline int first(U mask){assert(mask);return __builtin_ctzll(mask);}
vector<int> prime;
vector<T> wt,tot;
T goal,lo=940*L/1000-14,hi=1062*L/1000+1;
struct Fset{U miss;array<uint16_t,5> big;uint16_t h;};
vector<Fset> sets;
Fset tmp{};
int maximum=base-1;
void add(int i,int h,T v){
    if(!h){
        assert(v>=goal && __builtin_popcountll(tmp.miss)==3+tmp.h);
        sets.emplace_back(tmp);
        maximum=max(maximum,i-1);
        return;
    }
    for(int j=i;j+h<=(int)prime.size();++j){
        if(v+tot[j+h]-tot[j]<goal)break;
        tmp.big[tmp.h-h]=j;
        add(j+1,h-1,v+wt[j]);
    }
}
void omit(int i,int k,T v){
    if(k==0){add(base,tmp.h,v);return;}
    for(int j=i;j>=k-1;--j){
        if(v+tot[j+1-k]-tot[j+1]+tot[base+tmp.h]-tot[base]<goal)break;
        tmp.miss|=bit(j);
        omit(j-1,k-1,v-wt[j]);
        tmp.miss^=bit(j);
    }
}
T reciprocal(T a,T p){
    // Euler's theorem, followed by one lifting step.
    assert(a!=p);
    T x=1,b=a%p;
    for(T e=p-2;e;e>>=1,b=b*b%p)if(e&1)x=x*b%p;
    T m=p*p, y=T(W(x)*((m+2-a*x%m)%m)%m);
    assert(a*y%m==1);
    return y;
}
vector<T> lookup[base];
T all[base];
void prepare(int cut){
    assert(cut==797 || cut==1001);
    vector<bool> ok(cap,true);
    for(int n=2;n<cap;++n)if(ok[n]){
        prime.push_back(n);
        wt.push_back(L/n);
        for(int j=n+n;j<cap;j+=n)ok[j]=false;
    }
    assert(prime.size()<65536);
    tot.push_back(0);for(T v:wt)tot.push_back(tot.back()+v);
    T loss=L/cut+1+L/10000000+1;
    goal=2*L-loss-59;
    assert(tot[58]+L/cap+1<goal);
    assert(tot[53]+tot[68]-tot[62]<goal); // <=5 large members; G[6] is small
    assert(tot[base]-wt[0]+base<2*L);
    for(int h=0;h<=5;++h){
        auto before=sets.size();tmp.h=h;omit(base-1,3+h,tot[base]);
        cout<<"big "<<h<<" count "<<sets.size()-before<<endl;
    }
    for(int j=0;j<base;++j){
        lookup[j].resize(maximum+1);
        for(int i=0;i<=maximum;++i)if(j!=i){
            lookup[j][i]=reciprocal(prime[i],prime[j]);
            if(i<base)all[j]+=lookup[j][i];
        }
    }
    cout<<"cut "<<cut<<" rows "<<sets.size()<<" max "<<prime[maximum]<<endl;
}
struct Rem{U key,mask;int link;};
struct Map {
    vector<int> head;
    vector<Rem> pool;
    U hash(U k)const{return (k^(k>>19)^(k>>37))&(head.size()-1);}
    void clear(int bits){
        head.assign(1U<<bits,-1);pool.clear();
    }
    void push(U key,U mask){
        U b=hash(key);
        pool.push_back({key,mask,head[b]});head[b]=(int)pool.size()-1;
    }
};
struct Anchor{U mask;int end;T v;};
vector<Anchor> seeds;
void gen(int i,int k,U mask,T v){
    if(k==0){seeds.push_back({mask,i,v});return;}
    for(int j=i;j+k<=base;++j){
        if(v+tot[j+k+7]-tot[j]<lo)break;
        if(v+wt[j]<=hi)gen(j+1,k-1,mask|bit(j),v+wt[j]);
    }
}
struct Count{
    U stored=0,hit=0,subset=0,probe=0,pass=0;
    void merge(Count u){
        stored+=u.stored;hit+=u.hit;subset+=u.subset;probe+=u.probe;pass+=u.pass;
    }
};
struct Search{
    Map low[8];
    vector<T> iv;
    T modulus,base_sum;
    Anchor a;
    Count c;
    // Index the (omissions, extra primes assigned to Q) choices.
    // A hit checks the exact modulus before testing the remaining constraints.
    void visit(int n,T h,U mask){
        ++c.probe;
        Map &index = low[n];
        U key=h%modulus;
        for(int l=index.head[index.hash(key)];l>=0;l=index.pool[l].link){
            const Rem &item=index.pool[l];
            if(key!=item.key)continue;
            ++c.hit;
            const auto &f=sets[item.mask>>5];
            int keep=item.mask&31;
            if(mask&f.miss)continue;
            ++c.subset;
            if(check(f,mask|a.mask,keep)){
                ++c.pass;
                cerr<<"survivor low-mask "<<(mask|a.mask)<<" omitted "<<f.miss<<" keep "<<keep<<endl;
            }
        }
    }
    void save(int i,int k,int n,U mask,T s,T h){
        if(k==0){
            if(s<=hi && s+tot[base+7-n]-tot[base]>=lo){
                visit(n,h,mask);
            }
            return;
        }
        for(int j=i;j+k<=base;++j){
            if(s+tot[j+k]-tot[j]+tot[base+7-n]-tot[base]<lo)break;
            if(s+wt[j]<=hi)save(j+1,k-1,n,mask|bit(j),s+wt[j],h+iv[j]);
        }
    }
    bool test(const Fset &f,U mask,int keep,int j){
        const T p=prime[j];
        T r=0;
        if(j<base){
            r=all[j];
            for(U x=mask|f.miss;x;x&=x-1)r-=lookup[j][first(x)];
            for(int i=0;i<f.h;++i)if(keep>>i&1)r+=lookup[j][f.big[i]];
        }else{
            for(U x=FULL^(mask|f.miss);x;x&=x-1)r+=reciprocal(prime[first(x)],p);
            for(int i=0;i<f.h;++i)if(keep>>i&1)r+=reciprocal(prime[f.big[i]],p);
        }
        return r%(p*p)==p;
    }
    bool check(const Fset &f,U mask,int keep){
        for(U x=mask^a.mask;x;x&=x-1)if(!test(f,mask,keep,first(x)))return false;
        for(int i=0;i<f.h;++i)if(!(keep>>i&1)&&!test(f,mask,keep,f.big[i]))return false;
        for(U x=a.mask;x;x&=x-1)assert(test(f,mask,keep,first(x)));
        return true;
    }
    void run(Anchor A){
        a=A;
        T d=1;
        for(U x=a.mask;x;x&=x-1)d*=prime[first(x)];
        assert(d<100000000);
        modulus=d*d;
        iv.assign(maximum+1,0);
        T center=0;
        for(U x=a.mask;x;x&=x-1){
            T p=prime[first(x)],m=p*p,b=modulus/m;
            T y=1;
            // b might be composite. Find its inverse with Euclid-free lifting.
            T v=reciprocal(b%p,p);
            y=T(W(v)*((m+2-(b%m)*v%m)%m)%m);
            assert((b%m)*y%m==1);
            center+=b*((y*p)%m);
            for(int i=0;i<=maximum;++i)iv[i]+=b*((y*lookup[first(x)][i])%m);
        }
        base_sum=modulus-center%modulus;
        for(int i=0;i<=maximum;++i){
            iv[i]%=modulus;
            if(i<base && (a.mask&bit(i)))iv[i]=0;
            else assert(W(iv[i])*prime[i]%modulus==1);
            if(i<base)base_sum+=iv[i];
        }
        for(U x=a.mask;x;x&=x-1){
            T p=prime[first(x)];assert(center%(p*p)==p);
        }
        bool use[8]={};
        bool active=false;
        for(int n=2;n<=7;n++){
            use[n]=(a.end+n<=base && a.v+tot[a.end+n]-tot[a.end]+tot[base+7-n]-tot[base]>=lo &&
                   a.v+tot[base]-tot[base-n]<=hi);
            if(!use[n])continue;
            active=true;
            int bits[8]={0,0,11,18,20,22,22,21};
            low[n].clear(bits[n]);
        }
        if(!active)return;
        for(U idx=0;idx<sets.size();idx++){
            auto &f=sets[idx];
            if(a.mask&f.miss)continue;
            T h=base_sum;
            for(U x=f.miss;x;x&=x-1)h-=iv[first(x)];
            // keep is precisely the set of large indices assigned to Q.
            T tag[32];tag[0]=h;
            for(int keep=0;keep<(1<<f.h);++keep){
                if(keep)tag[keep]=tag[keep&(keep-1)]+iv[f.big[first(keep)]];
                int n=7-f.h+__builtin_popcount(keep);
                assert(n>=2&&n<=7);
                if(!use[n])continue;
                assert(tag[keep]>=0);
                low[n].push(tag[keep]%modulus,(idx<<5)|keep);
                ++c.stored;
            }
        }
        for(int n=2;n<=7;n++)if(use[n])save(a.end,n,n,0,a.v,0);
    }
};
int main(int argc,char **argv){
    const int jobs=argc>2?atoi(argv[2]):2;
    assert(1<=jobs && jobs<=4);
    prepare(argc>1?atoi(argv[1]):797);
    gen(1,7,0,0);
    cout<<"anchors "<<seeds.size()<<endl;
    atomic<size_t> cur(0),done(0);
    vector<Count> totals(jobs);
    vector<thread> threads;
    for(int j=0;j<jobs;++j)threads.emplace_back([&,j](){
        Search s;
        for(;;){
            size_t i=cur++;if(i>=seeds.size())break;
            s.run(seeds[i]);
            size_t q=++done;
            if(q%40==0)cerr<<"done "<<q<<endl;
        }
        totals[j]=s.c;
    });
    for(auto &t:threads)t.join();
    Count u;for(auto v:totals)u.merge(v);
    cout<<"stored "<<u.stored<<" probes "<<u.probe<<" hit "<<u.hit<<" subset "<<u.subset<<" survivors "<<u.pass<<endl;
    return u.pass?2:0;
}
