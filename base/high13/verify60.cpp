// Independent verifier for Bracket and Row from Check13.lean and Check14.lean.
// Reverse enumeration of the 59-prefix: choose the extra primes, then the holes.
// GMP checks the two square inequalities, the unimodular determinant, signs,
// and the exact row equation. The approximate Euclidean search is not trusted.
#ifdef NDEBUG
#error "requires assertions"
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <mutex>
#include <thread>
#include <atomic>
#include <vector>
using namespace std;
using I=int64_t;
using U=unsigned long;
static_assert(sizeof(U)==8);
const mpz_class L=mpz_class(1)<<246, R=2*L, R2=R*R, near2=R+(mpz_class(1)<<178);
const mpz_class topR=mpz_class(1)<<161, goal=mpz_class(1)<<278;
constexpr I S=I(1)<<59;
vector<int> primes;
vector<mpz_class> w;
vector<I> q,tot;
mpz_class small=0;
mutex output;
struct Record{
    mpz_class v,s,y,x,r,t,c,d,e,f,G,H,work,botR,bound,W;
    U slow=0;
    bool certificate(){
        if(t<botR || t>=topR || f < -bound || f > bound)return false;
        if(t!=R*e+f*x)return false;
        G=c*f-e*d;
        return G==1||G==-1;
    }
    bool ordinary(){
        ++slow;
        r=R;t=x;c=1;d=0;e=0;f=1;
        while(t>=topR){
            G=r/t;
            r-=t*G;c-=e*G;d-=f*G;
            r.swap(t);c.swap(e);d.swap(f);
        }
        return certificate();
    }
    bool verify(const mpz_class &h,int j){
        v=h+w[j];
        if(v<near2)return false;
        s=v*v-R2;
        mpz_sqrt(y.get_mpz_t(),s.get_mpz_t());
        work=s-y*y;
        if(work<0 || work>2*y)return false;
        int k=max(31,279-int(mpz_sizeinbase(y.get_mpz_t(),2)));
        assert(k>=31 && k<=70);
        mpz_set_ui(W.get_mpz_t(),1);
        W<<=k;
        assert(W*y>=goal);
        botR=W<<87;
        mpz_set_ui(bound.get_mpz_t(),1);
        bound<<=160-k;
        x=v+y-R;
        r=R;t=x;c=1;d=0;e=0;f=1;
        for(int z=0;z<8;++z){
            if(t>r){r.swap(t);c.swap(e);d.swap(f);}
            if(t<topR)return certificate()||ordinary();
            unsigned sh=mpz_sizeinbase(r.get_mpz_t(),2)-61;
            G=r>>sh;H=t>>sh;
            U a=G.get_ui(),b=H.get_ui(),i=1,k=0,l=0,m=1;
            int lowBits=max(37,153-int(sh));
            if(b<(U(1)<<lowBits))return ordinary();
            while(min(a,b)>=(U(1)<<lowBits)){
                if(a>=b){
                    U u=a/b;a%=b;i+=u*l;k+=u*m;
                }else{
                    U u=b/a;b%=a;l+=u*i;m+=u*k;
                }
            }
            auto update=[&](mpz_class &u,mpz_class &v){
                G=u*i-v*k;H=v*m-u*l;u.swap(G);v.swap(H);
            };
            update(r,t);update(c,e);update(d,f);
            if(r<=0||t<=0)return ordinary();
        }
        return ordinary();
    }
};
struct Task {
    vector<int> extra;
    int next;
};
vector<Task> tasks;
void setup(int cap){
    vector<bool> isprime(cap+1,true);
    tot.push_back(0);
    for(int a=2;a<=cap;++a)if(isprime[a]){
        primes.push_back(a);w.push_back(L/a);q.push_back(S/a);
        tot.push_back(tot.back()+q.back());
        for(int b=2*a;b<=cap;b+=a)isprime[b]=false;
    }
    assert(primes.size()>=60);
    for(int i=0;i<59;++i)small+=w[i];
    // Partition by the first 0, 1 or 2 extra indices.
    tasks.push_back({{},-1});
    int n=int(primes.size());
    for(int i=59;i+1<n;++i){
        if(tot[58]+q[i]+q[i+1]<2*S-60)break;
        tasks.push_back({{i},-1});
        for(int j=i+1;j+1<n;++j){
            if(tot[57]+q[i]+q[j]+q[j+1]<2*S-60)break;
            tasks.push_back({{i,j},j+1});
        }
    }
    // Use the heaviest jobs first.
    sort(tasks.begin(),tasks.end(),[](const Task&a,const Task&b){
        return a.extra<b.extra;
    });
    cout<<"primes "<<primes.size()<<" tasks "<<tasks.size()<<endl;
}
struct Worker {
    vector<int> extra,holes;
    Record rec;
    U count=0,prefix=0,bad=0;
    void omit(int i,int k,int start,I v){
        if(!k){
            ++prefix;
            mpz_class h=small;
            for(int u:extra)h+=w[u];
            for(int u:holes)h-=w[u];
            for(int j=start;j<(int)primes.size()&&v+q[j]>=2*S-60;++j){
                ++count;
                if(!rec.verify(h,j)){
                    ++bad;
                    lock_guard<mutex> lock(output);
                    cout<<"CHECK "<<primes[j]<<" extra";
                    for(int z:extra)cout<<" "<<primes[z];
                    cout<<" omit";
                    for(int z:holes)cout<<" "<<primes[z];
                    cout<<endl;
                }
            }
            return;
        }
        for(int j=i;j>=k-1;--j){
            if(v+q[start]-(tot[j+1]-tot[j+1-k])<2*S-60)break;
            holes.push_back(j);omit(j-1,k-1,start,v-q[j]);holes.pop_back();
        }
    }
    void more(int next,I v){
        int h=int(extra.size()),start=h?extra.back()+1:59;
        omit(58,h,start,tot[59]+v);
        if(next<0||h==59)return;
        for(int j=next;j+1<(int)primes.size();++j){
            if(tot[58-h]+v+q[j]+q[j+1]<2*S-60)break;
            extra.push_back(j);more(j+1,v+q[j]);extra.pop_back();
        }
    }
    void process(Task &t){
        extra=t.extra;
        I v=0;for(int i:extra)v+=q[i];
        more(t.next,v);
    }
};
int main(int argc,char **argv){
    assert(argc==3);int cap=atoi(argv[1]),nj=atoi(argv[2]);
    assert(cap>=281&&cap<=1000000&&nj>=1&&nj<=4);
    setup(cap);
    vector<thread> pool;
    vector<Worker> workers(nj);
    atomic<size_t> next(0),done(0);
    for(int j=0;j<nj;++j)pool.emplace_back([&,j](){
        for(;;){
            size_t ix=next++;
            if(ix>=tasks.size())break;
            workers[j].process(tasks[ix]);
            auto k=++done;
            if(k%500==0)cerr<<"finished "<<k<<endl;
        }
    });
    for(auto &t:pool)t.join();
    U count=0,prefix=0,bad=0,slow=0;
    for(auto &u:workers){count+=u.count;prefix+=u.prefix;bad+=u.bad;slow+=u.rec.slow;}
    cout<<"prefixes "<<prefix<<" checked "<<count<<" fallback "<<slow<<" failures "<<bad<<endl;
    return bad?2:0;
}

