// 13+48 when max Q > 1000000 and next to last of P <797.
// H = (P minus z) union (Q minus t), |H|=59. All values <=787.
// Integer bounds on v+1/v then exact divisibility. Quotient estimates checked by exact arithmetic.
#ifdef NDEBUG
#error "keep assertions"
#endif
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <thread>
#include <vector>
using namespace std;
using I=int64_t;using U=uint64_t;using X=__int128_t;
constexpr I L=I(1)<<61, K=1000000, M=(L+K)/(K+1);
constexpr int base=59,step=2, shift=42;
constexpr U limit=(U(1)<<base)-1;
inline U bit(int j){assert(0<=j && j<64);return U(1)<<j;}
inline int first(U u){assert(u);return __builtin_ctzll(u);}
int p[200],n;
I wt[200],sp[201],w2[200];
constexpr I fine=I(1)<<29;
struct Core{
    U miss=limit;
    I total=0;
    int h=0;
    int big[5]={};
};
vector<Core> cores;
Core cur;
void populate(int i,int k,I v){
    if(!k){
        cur.total=v;
        assert(!(cur.miss&1)&&cur.h==__builtin_popcountll(cur.miss));
        cores.push_back(cur);return;
    }
    for(int j=i;j+k<=n;++j){
        if(v+(sp[j+k]-sp[j])<2*L-M-64)break;
        if(j>=base){
            assert(cur.h<5);
            cur.big[cur.h++]=j;
        }else cur.miss^=bit(j);
        populate(j+1,k-1,v+wt[j]);
        if(j>=base)--cur.h;else cur.miss^=bit(j);
    }
}
// For low choices keep the last five in a shared ordered list.
struct Tail{I v;U mask;};
struct Group{
    vector<Tail> data;
    vector<int> pos;
    void add(int i,int k,I v,U m){
        if(k==0){data.push_back({v,m});return;}
        for(int j=i;j+k<=base;++j)add(j+1,k-1,v+wt[j],m|bit(j));
    }
    void build(int start){
        add(start,5,0,0);
        sort(data.begin(),data.end(),[](Tail a,Tail b){return a.v<b.v;});
        int z=0;
        for(int j=0;j<=(int)(data.back().v>>shift)+1;++j){
            while(z<(int)data.size()&&(data[z].v>>shift)<j)++z;
            pos.push_back(z);
        }
    }
};
Group tables[base/step+1];
void init(){
    for(int j=2;j<797;++j){
        bool good=true;for(int d=2;d*d<=j;++d)if(j%d==0)good=false;
        if(good){p[n]=j;wt[n]=L/j;w2[n]=I((L%j)*fine/j);sp[n+1]=sp[n]+wt[n];++n;}
    }
    assert(n==138 && p[n-1]==787);
    assert(sp[58]+L/797+M+65<2*L);
    assert(sp[53]+(sp[65]-sp[59])+M+65<2*L);
    populate(0,59,0);
    U entries=0;
    for(int j=0;j+5<=base;j+=step){
        tables[j/step].build(j);entries+=tables[j/step].data.size();
    }
    cout<<"cores "<<cores.size()<<" table entries "<<entries<<endl;
}
// Exact integer solution intervals for x + L^2/x <= r.
pair<I,I> interval(I r){
    assert(r>=2*L);
    auto ok=[&](I x){return X(x)*x+X(L)*L<=X(x)*r;};
    I l=0,h=L;
    while(l+1<h){I b=(l+h)/2;if(ok(b))h=b;else l=b;}
    I a=h;l=L;h=3*L/2;
    assert(!ok(h));
    while(l+1<h){I b=(l+h)/2;if(ok(b))l=b;else h=b;}
    return {a,l};
}
mpz_class toZ(X u){
    assert(u>=0);mpz_class z;
    mpz_import(z.get_mpz_t(),1,1,sizeof(u),0,0,&u);return z;
}
mutex lock_io;
struct Count{
    U queries=0,scanned=0,eligible=0,fine_ct=0,integer=0,positive=0,pass=0;
    void merge(Count u){
        queries+=u.queries;scanned+=u.scanned;eligible+=u.eligible;fine_ct+=u.fine_ct;
        integer+=u.integer;positive+=u.positive;pass+=u.pass;
    }
};
struct Solve{
    Count count;
    Core H;
    mpz_class D,A;
    I lo,hi,total2,prefix2;
    // Independently refine to 2^90 before GMP.  For w = v*F + a,
    // (w-L*F)^2 / w = r*F + ( (x^2-rv)*F^2 + (2x-r)*F*a + a^2 ) / w.
    inline void refine(I v,I x,I r,U mask){
        ++count.fine_ct;
        I a=prefix2;
        for(U u=mask;u;u&=u-1)a+=w2[first(u)];
        assert(abs(x)<(I(1)<<58) && a>=0 && a<12*fine);
        X rem=X(x)*x-X(r)*v;
        assert(-X(16)*v<=rem && rem<=X(16)*v);
        X val=rem*fine*fine + X(2*x-r)*fine*a+X(a)*a;
        X gap=X(2*L-H.total+r)*fine-total2+val/(X(v)*fine+a);
        if(gap>192){
            X q=X(L)*fine/gap,eps=X(L)*fine-q*gap;
            if(min(eps,gap-eps)>96*(q+1))return;
        }
        finish(mask);
    }
    int selected;
    void finish(U mask){
        ++count.integer;
        X d=1,a=0;
        auto add=[&](int i){a=a*p[i]+d;d*=p[i];};
        for(U u=mask;u;u&=u-1)add(first(u));
        for(int j=0;j<H.h;++j)if(selected>>j&1)add(H.big[j]);
        assert(__builtin_popcountll(mask)+__builtin_popcount(selected)==12);
        assert((mask&1)&&!(mask&H.miss));
        mpz_class m=toZ(d),b=toZ(a),mm=m*m,mb=m*b;
        // q = (m^4 + m*b*D) / ((m^2+b^2)*D - m*b*A).
        mpz_class den=(mm+b*b)*D-mb*A;
        if(den<=0){
            lock_guard<mutex> lock(lock_io);
            cout<<"nonpositive "<<mask<<" "<<H.miss<<" "<<selected<<" :";
            for(int j=0;j<H.h;++j)cout<<" "<<p[H.big[j]];
            cout<<endl;
            return;
        }
        ++count.positive;
        mpz_class num=mm*mm+mb*D;
        if(mpz_divisible_p(num.get_mpz_t(),den.get_mpz_t())){
            ++count.pass;
            lock_guard<mutex> lock(lock_io);
            cout<<"CHECK "<<H.miss<<" "<<mask<<" "<<selected<<" "<<num/den<<endl;
        }
    }
    inline void possible(I v,U mask){
        ++count.eligible;
        assert(v>=lo&&v<=hi);
        I x=v-L;
        double est=double(x)*double(x)/double(v);
        assert(est>=0&&est<1e18);
        I r=I(est);
        X rem0=X(x)*x-X(r)*v;
        assert(-X(16)*v<=rem0 && rem0<=X(16)*v);
        I gap=2*L-H.total+r;
        // Necessarily |gap - L/t| < 96, with t a positive integer.
        if(gap>192){
            I q=L/gap,rem=L-q*gap;
            if(min(rem,gap-rem)>96*(q+1))return;
        }
        refine(v,x,r,mask);
    }
    void find(int i,I v,U mask){
        const auto &g=tables[i/step];
        I l=lo-v,h=hi-v;
        if(l>g.data.back().v || h<g.data.front().v)return;
        ++count.queries;
        U ban=H.miss|(bit(i)-1);
        I le=max(l,g.data.front().v),ri=min(h,g.data.back().v);
        int a=g.pos[le>>shift],b=g.pos[(ri>>shift)+1];
        count.scanned+=b-a;
        for(int j=a;j<b;++j){
            const auto &t=g.data[j];
            if((t.mask&ban) || t.v<l || t.v>h)continue;
            if(!((mask|t.mask)&1))continue;
            possible(t.v+v,mask|t.mask);
        }
    }
    void prefix(int i,int k,I v,U mask){
        if(k==0){find(i,v,mask);return;}
        for(int j=i;j+k+5<=base;++j){
            if(v+(sp[j+k+5]-sp[j])<lo)break;
            if(v+wt[j]+(sp[base]-sp[base-k-4])>hi)continue;
            if(H.miss&bit(j))continue;
            prefix(j+1,k-1,v+wt[j],mask|bit(j));
        }
    }
    void run(I a,I b){
        if(a>b)return;
        lo=a;hi=b;
        for(selected=0;selected<(1<<H.h);++selected){
            int h=__builtin_popcount(selected);
            I v=0;prefix2=0;for(int j=0;j<H.h;++j)if(selected>>j&1){v+=wt[H.big[j]];prefix2+=w2[H.big[j]];}
            prefix(1,6-h,v+wt[0],1);
        }
    }
    void solve(Core row){
        H=row;
        D=1;A=0;total2=0;
        auto add=[&](int i){A=A*p[i]+D;D*=p[i];total2+=w2[i];};
        for(U x=limit^H.miss;x;x&=x-1)add(first(x));
        for(int j=0;j<H.h;++j)add(H.big[j]);
        I lower=H.total-128,upper=H.total+M+128;
        assert(upper>=2*L);
        auto all=interval(upper);
        if(lower<=2*L)run(all.first,all.second);
        else{
            auto exclude=interval(lower);
            run(all.first,exclude.first);run(exclude.second,all.second);
        }
    }
};
int main(int argc,char**argv){
    assert(argc==2 || argc==4);int jobs=atoi(argv[1]);assert(1<=jobs&&jobs<=4);
    init();
    int begin=0,end=(int)cores.size();
    if(argc==4){begin=atoi(argv[2]);end=atoi(argv[3]);assert(0<=begin&&begin<end&&end<=(int)cores.size());}
    atomic<int> next(begin),done(0);vector<thread> pool;vector<Count> totals(jobs);
    for(int j=0;j<jobs;++j)pool.emplace_back([&,j](){
        Solve s;
        for(;;){
            int i=next++;if(i>=end)break;
            s.solve(cores[i]);
            int k=++done;
            if(k%1000==0)cerr<<"completed "<<k<<endl;
        }
        totals[j]=s.count;
    });
    for(auto &t:pool)t.join();
    Count total;
    for(auto &c:totals)total.merge(c);
    cout<<"range "<<begin<<" "<<end<<" queries "<<total.queries<<" scanned "<<total.scanned
        <<" eligible "<<total.eligible<<" fine-window "<<total.fine_ct<<" integral-window "<<total.integer<<" positive "<<total.positive
        <<" survivors "<<total.pass<<endl;
    return total.pass?2:0;
}
