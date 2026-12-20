// Exact exclusion certificate in the case |P|=16, |Q|=45, P[15]<797.
// Check every admissible 60-set F = (P except max) union Q up to a cap.
// Dependencies: GMP with 64-bit limbs. No floating point or probable primes.
#ifdef NDEBUG
#error "must compile with assertions"
#endif
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <mutex>
#include <vector>
#include <thread>
using namespace std;
using U=mp_limb_t;
using I=uint64_t;
using X=__uint128_t;
using Big=array<U,4>;
static_assert(GMP_NUMB_BITS==64);
constexpr I L=I(1)<<56;
constexpr U one=U(1)<<54; // limb 3 of 2^246
const Big unit{0,0,0,one}, twice{0,0,0,2*one};
const Big minimumS{0,0,U(1)<<50,2*one}; // 2L+2^178 on the large scale.
const Big hi{0,0,U(1)<<26,0}; // 2^154
inline Big plus4(const Big &a,const Big &b){
    Big c;
    U carry=mpn_add_n(c.data(),a.data(),b.data(),4);assert(!carry);return c;
}
inline bool below(const Big&a,const Big&b){
    return mpn_cmp(a.data(),b.data(),4)<0;
}
inline int bits(const Big &a){
    for(int i=3;i>=0;--i)if(a[i])return (i+1)*64-__builtin_clzll(a[i]);
    return 0;
}
inline U top(const Big &a,int n){
    assert(n>=0&&n<=192);
    int i=n/64,j=n%64;
    return j?(a[i]>>j)|(a[i+1]<<(64-j)):a[i];
}
inline bool slow(Big a,Big b,int cutoff){
    // The two primitive rows have opposite coefficient signs. Their
    // remainders times the opposite absolute coefficients add to 2^247.
    for(;;){
        if(below(a,b))swap(a,b);
        if(below(b,hi))return bits(b)>cutoff;
        int shift=bits(a)-62;
        U v=top(b,shift);
        U q=top(a,shift)/(v+1);
        if(!q)q=1;
        U borrow=mpn_submul_1(a.data(),b.data(),4,q);
        assert(!borrow);
    }
}
inline bool applyrow(Big &out,const Big &a,U u,const Big &b,U v){
    U c=mpn_mul_1(out.data(),a.data(),4,u);
    U e=mpn_submul_1(out.data(),b.data(),4,v);
    return c==e;
}
inline bool fast(const Big &x,int cutoff){
    Big r=twice,t=x;
    for(int step=0;step<12;++step){
        if(below(r,t))swap(r,t);
        if(below(t,hi))return bits(t)>cutoff || slow(twice,x,cutoff);
        // Use only leading bits to propose several elementary row operations.
        // Accept only after checking signs and the determinant on the full rows.
        int shift=bits(r)-62;
        U a=top(r,shift),b=top(t,shift);
        U A=1,B=0,C=0,D=1;
        while(min(a,b)>=(U(1)<<38)){
            if(a>=b){
                U q=a/b;
                a-=q*b;A+=q*C;B+=q*D;
            }else{
                U q=b/a;
                b-=q*a;C+=q*A;D+=q*B;
            }
            assert(max(A,D)<(U(1)<<28));
        }
        if(A==1 && D==1 && B==0 && C==0)return slow(twice,x,cutoff);
        assert(X(A)*D==X(B)*C+1);
        Big r1,t1;
        if(!applyrow(r1,r,A,t,B)||!applyrow(t1,t,D,r,C))return slow(twice,x,cutoff);
        r=r1;t=t1;
    }
    return slow(twice,x,cutoff);
}
inline bool exclude(const Big &v,bool easy=false){
    if(below(v,twice))return false;
    if(below(v,minimumS))return false;
    Big x=v,y=v;x[3]-=2*one;y[3]+=2*one;
    U product[8];mpn_mul_n(product,x.data(),y.data(),4);
    int n=8;while(n&&!product[n-1])--n;assert(n==7||n==8);
    Big root{};
    mpn_sqrtrem(root.data(),nullptr,product,n);
    Big z=plus4(x,root);
    assert(below(z,twice));
    int cutoff=94+max(48,296-bits(root));
    if(cutoff>=154)return false;
    return easy?slow(twice,z,cutoff):fast(z,cutoff);
}
struct Seed{
    int start;
    int k;
    I coarse;
    Big partial;
    array<int,60> ids;
};
vector<int> p;
vector<Big> wt;
vector<I> sum;
vector<Seed> tasks;
int bottom=0;
mutex ioLock;

// If e=(n-m)R-mX and r=cR+dX, then jR=mr+de,
// j=mc+(n-m)d=nc+(n-m)(d-c). If m or n divides C,
// that divisor lies in one of two short progressions.
struct Rescue {
    const mpz_class R=mpz_class(1)<<247,U0=mpz_class(1)<<154,G=mpz_class(1)<<92;
    mpz_class X,V,r,t,c,d,e,f,w,u,z,H,W,C;
    I largeJ=0,tests=0,rows=0;
    bool progress(mpz_class mod){
        mod=abs(mod);
        if(mod<=1)return false;
        if(mpz_divisible_p(C.get_mpz_t(),mod.get_mpz_t()))return false; // j=0
        if(H==0)return true;
        assert(mpz_invert(w.get_mpz_t(),e.get_mpz_t(),mod.get_mpz_t()));
        assert((e*w-1)%mod==0);
        assert(H.fits_ulong_p()&&H<100000000);
        for(U j=1;j<=H.get_ui();++j){
            u=(j*w)%mod;
            for(int side=0;side<2;++side){
                if(side)u=mod-u;
                for(z=(u==0?mod:u);z<G;z+=mod){
                    ++tests;
                    if(mpz_divisible_p(C.get_mpz_t(),z.get_mpz_t()))return false;
                }
            }
        }
        return true;
    }
    bool verify(const Big&v, const array<int,60> &ids,int last){
        ++rows;
        mpz_import(V.get_mpz_t(),4,-1,sizeof(U),0,0,v.data());
        if(V<R+(mpz_class(1)<<178))return false;
        u=V*V-R*R;
        mpz_sqrt(z.get_mpz_t(),u.get_mpz_t());
        assert(z*z<=u && u<(z+1)*(z+1));
        X=V+z-R;
        int k=max(48,296-int(mpz_sizeinbase(z.get_mpz_t(),2)));
        W=mpz_class(1)<<k;
        assert(W*z>=(mpz_class(1)<<295));
        r=R;t=X;c=1;d=0;e=0;f=1;
        while(t>=U0){
            w=r/t;
            r-=w*t;c-=w*e;d-=w*f;
            r.swap(t);c.swap(e);d.swap(f);
        }
        assert(t>=0&&t==e*R+f*X && abs(c*f-d*e)==1);
        H=(G*t+abs(f)*2*G*W)/R;
        if(H>0)++largeJ;
        C=p[last];
        for(int j=0;j<59;++j)C*=p[ids[j]];
        return progress(f)&&progress(f-e);
    }
};

struct Count{
    I rows=0,bad=0,checks=0,sets=0,rows2=0,nonzero=0,tests=0;
};
struct Worker {
    Rescue rescue;
    Count c{};
    array<int,60> ids{};
    void record(int i){
        lock_guard<mutex> lock(ioLock);
        cout<<"CHECK";for(int j=0;j<59;++j)cout<<" "<<p[ids[j]];
        cout<<" "<<p[i]<<endl;
    }
    void finish(int start,I partial,const Big &value){
        ++c.sets;
        int n=(int)p.size();
        for(int i=max(start,bottom);i<n;++i){
            if(partial+sum[i+1]-sum[i]<2*L)break;
            Big v=plus4(value,wt[i]);
            bool pass=exclude(v);
            if((c.rows&0x3fff)==0 || !pass){
                ++c.checks;
                bool check=exclude(v,true);
                if(check)pass=true;
            }
            ++c.rows;
            if(!pass&&!rescue.verify(v,ids,i)){++c.bad;record(i);}
        }
    }
    void gen(int start,int k,I partial,const Big &v,bool split){
        int n=(int)p.size();
        if(split && k==4){
            tasks.push_back({start,k,partial,v,ids});return;
        }
        if(k==1){finish(start,partial,v);return;}
        for(int i=start;i+k<=n;++i){
            if(partial+sum[i+k]-sum[i]<2*L)break;
            // The last member has index >= bottom.
            if(partial+sum[i+k-1]-sum[i]+sum[max(bottom,i+k-1)+1]-sum[max(bottom,i+k-1)]<2*L)break;
            ids[60-k]=i;
            gen(i+1,k-1,partial+sum[i+1]-sum[i],plus4(v,wt[i]),split);
        }
    }
};
void init(int a,int b){
    assert(281<=b && a<b && b<=5000000);
    vector<bool> prime(b+1,true);
    sum.push_back(0);
    for(int i=2;i<=b;++i)if(prime[i]){
        p.push_back(i);
        for(int j=2*i;j<=b;j+=i)prime[j]=false;
        Big w{};U rem=mpn_divrem_1(w.data(),0,unit.data(),4,i);assert(rem<U(i));
        wt.push_back(w);sum.push_back(sum.back()+(L+i-1)/i);
    }
    bottom=int(upper_bound(p.begin(),p.end(),a)-p.begin());
    assert(bottom<(int)p.size());
    Worker g;
    g.gen(0,60,0,Big{},true);
    cout<<"interval ("<<a<<", "<<b<<"] tasks "<<tasks.size()<<" primes "<<p.size()<<endl;
}
int main(int argc,char**argv){
    assert(argc==4);
    int jobs=atoi(argv[3]);assert(1<=jobs&&jobs<=4);
    init(atoi(argv[1]),atoi(argv[2]));
    atomic<size_t> next(0),done(0);
    vector<thread> pool;vector<Count> cnt(jobs);
    for(int j=0;j<jobs;++j)pool.emplace_back([&,j](){
        Worker f;
        for(;;){
            auto k=next++;if(k>=tasks.size())break;
            auto &s=tasks[k];f.ids=s.ids;
            f.gen(s.start,s.k,s.coarse,s.partial,false);
            auto z=++done;
            if(z%50000==0)cerr<<"done "<<z<<endl;
        }
        f.c.rows2=f.rescue.rows; f.c.nonzero=f.rescue.largeJ; f.c.tests=f.rescue.tests;cnt[j]=f.c;
    });
    for(auto &t:pool)t.join();
    Count c{};
    for(auto u:cnt){c.rows+=u.rows;c.bad+=u.bad;c.checks+=u.checks;c.sets+=u.sets;c.rows2+=u.rows2;c.nonzero+=u.nonzero;c.tests+=u.tests;}
    cout<<"fallback "<<c.rows2<<" with nonzero J "<<c.nonzero<<" trials "<<c.tests<<endl;
    cout<<"prefixes "<<c.sets<<" supports "<<c.rows<<" checked again "<<c.checks<<" exceptions "<<c.bad<<endl;
    return c.bad?2:0;
}
