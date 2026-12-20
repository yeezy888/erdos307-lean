// Cover supports with k primes, product <=10^h, and largest prime in [low,top].
// Usage: ./adjoin k h b low top [max_table_entries [target_num target_den [key_bits]]]
// For tests, still require 2, the same mod-4 condition, and all Legendre conditions.
#define VOLUME_LIBRARY
#include "volume.cpp"
#include <memory>
using namespace std;
static vector<U> symbol;
static W bits(int i){return W(1)<<i;}
static int lowbit(W x){return U(x)? __builtin_ctzll(U(x)) : 64+__builtin_ctzll(U(x>>64));}
static bool negative(int a,int p){
  L t=a%p,res=1;
  for(int h=p/2;h;h>>=1,t=t*t%p)if(h&1)res=res*t%p;
  return res==p-1;
}
static constexpr U parity_bit=U(1)<<63;
static U sumsym[129];
static void symbols(){
  symbol.resize(dataP.size());
  for(int i=0;i<int(dataP.size());i++)if(dataP[i].p%4==1)symbol[i]|=parity_bit;
  for(int i=1;i<min<int>(64,dataP.size());i++){
    int p=dataP[i].p;
    vector<U> s(p);
    for(int j=1;j<p;j++)if(negative(j,p))s[j]=U(1)<<(i-1);
    for(size_t j=0;j<dataP.size();j++)symbol[j]|=s[dataP[j].p%p];
  }
  for(int i=0;i<min<int>(128,dataP.size());i++)sumsym[i+1]=sumsym[i]^symbol[i];
}
// Left table nodes keep an exact bit mask, right table nodes an index into 'suffix'.
struct Node{U value,x,y;I next;};
struct Mode {bool putLeft;Need left,right;U n;};
struct Run : Box{
  int tuple[80]={};
  vector<Node> node;
  vector<int> suffix;
  vector<I> heads;
  U mod,rows=0,hits=0,seen=0,tested=0,expanded=0,candidates=0;
  int fixedKey,upper=0;
  bool omitCheap=false;
  Need cheap;
  explicit Run(const Box& z,int f):Box(z),fixedKey(f){}
  inline void add(U key,U val,U x,U y){
    I pos=key&mod;
    assert(node.size()<numeric_limits<I>::max()-1);
    node.push_back({val,x,y,heads[pos]});heads[pos]=node.size();
  }
  static inline U active(W mask){return U(mask>>1)|parity_bit;}
  void audit(W mask,const int* t){
    if(t[0]<128 && (mask>>t[0]))return;
    tested++;
    int list[80],m=0;
    for(W x=mask;x;x&=x-1)list[m++]=lowbit(x);
    assert(m==a&&list[0]==0);
    for(int i=0;i<r;i++)list[m++]=t[i];
    assert(m==k&&list[k-1]>=lo&&list[k-1]<hi);
    int mod4=0;
    Need tot={};
    for(int i=0;i<k;i++){
      assert((!i||list[i]>list[i-1])&&(i<a?list[i]<upper:list[i]>=b));
      tot=tot+item(list[i]);
      if(dataP[list[i]].p%4==1)++mod4;
    }
    if(mod4%4!=2||!tot.fits(need))return;
    for(int i=1;i<k;i++){
      int p=dataP[list[i]].p;
      L v=1;
      for(int j=0;j<k;j++)if(i!=j)v=v*dataP[list[j]].p%p;
      if(negative(v,p))return;
    }
    ++hits;
    printf("LEAF");
    for(int i=0;i<k;i++)printf(" %d",dataP[list[i]].p);
    puts("");fflush(stdout);
  }
  template<bool put> inline void visitL(U v,W mask,Need residual){
    // Cheap-left records were dealt with in the first pass of a split.
    if constexpr(!put)if(omitCheap&&(left-residual).fits(cheap))return;
    ++seen;
    U gaps=mod&~active(mask);
    U key=v&~gaps;
    U sub=gaps;
    for(;;){
      U bucket=(key|sub)&mod;
      if constexpr(put){
        add(bucket,v,U(mask),U(mask>>64));
      }else{
        for(I p=heads[bucket];p;p=node[p-1].next){
          const Node& z=node[p-1];candidates++;
          if(!((v^z.value)&active(mask)))
            audit(mask,suffix.data()+z.x);
        }
      }
      ++expanded;
      if(!sub)break;
      sub=(sub-1)&gaps;
    }
  }
  template<bool put> void walkL(int end,int size,Need z,U v,W mask){
    if(size==1||end==size){
      if(prefix[size].fits(z))
        visitL<put>(v^sumsym[size],mask|(bits(size)-1),z-prefix[size]);
      return;
    }
    for(int j=size-1;j<end&&(prefix[size-1]+item(j)).fits(z);j++)
      walkL<put>(j,size-1,z-item(j),v^symbol[j],mask|bits(j));
  }
  template<bool put> inline void visitR(U v){
    ++seen;
    if constexpr(put){
      add(v,v,suffix.size(),0);
      suffix.insert(suffix.end(),tuple,tuple+r);
    }else{
      for(I p=heads[v&mod];p;p=node[p-1].next){
        const Node& z=node[p-1];candidates++;
        if(!((v^z.value)&((z.x>>1)|parity_bit)))
          audit(W(z.x)|(W(z.y)<<64),tuple);
      }
    }
  }
  template<bool put> void walkR(int i,int size,Need z,U v){
    if(size==1){
      int first=max(i,lo),end=stop(first,hi,z);
      for(int j=first;j<end;j++){
        tuple[r-1]=j;
        visitR<put>(v^symbol[j]);
      }
      return;
    }
    for(int j=i;j+size<=hi&&best(j,size).fits(z);j++){
      tuple[r-size]=j;
      walkR<put>(j+1,size-1,z-item(j),v^symbol[j]);
    }
  }
  void join(Mode m){
    int keys=fixedKey?fixedKey:std::bit_width(m.n);
    if(!fixedKey&&keys<=21)keys=min(keys+4,23);
    keys=min({keys,b-1,28});
    mod=(U(1)<<keys)-1;
    heads.assign(mod+1,0);
    node.clear();suffix.clear();
    node.reserve(m.n);
    if(!m.putLeft)suffix.reserve(m.n*r);
    seen=0;
    if(m.putLeft)walkL<true>(upper,a,m.left,0,0);
    else walkR<true>(b,r,m.right,0);
    assert(seen==m.n);
    rows+=node.size();
    U tight=seen;seen=0;
    if(m.putLeft)walkR<false>(b,r,m.right,0);
    else walkL<false>(upper,a,m.left,0,0);
    printf("JOIN r=%d stored=%s key=%d records=%llu expanded=%zu probes=%llu L=%ld,%ld R=%ld,%ld\n",
        r,m.putLeft?"L":"R",keys,tight,node.size(),seen,(long)m.left.w,(long)m.left.c,(long)m.right.w,(long)m.right.c);
    fflush(stdout);
  }
  bool run(U cap){
    U nl=countL(upper,a,left,cap),nr=countR(b,r,right,cap);
    if(min(nl,nr)<cap){
      join({nl<=nr,left,right,min(nl,nr)});
      return true;
    }
    Need peakL=prefix[a], peakR=best(b,r);
    for(int type=0;type<2;type++){
      for(auto frac:{50,35,65,20,80,10,90,5,95,25,75,15,85,30,70,40,60,45,55}){
        Need u=left,v=right;
        if(type==0){
          u.w=left.w+L(W(peakL.w-left.w)*frac/100);
          // not cheap: L.w < u.w, so R.w >= need.w-u.w+1
          v.w=need.w-u.w+1;
        }else{
          u.c=left.c-int(L(left.c-peakL.c)*frac/100);
          v.c=need.c-u.c-1;
        }
        if(!peakL.fits(u)||!peakR.fits(v))continue;
        U x=countL(upper,a,u,cap);
        if(x>=cap)continue;
        U y=countR(b,r,v,cap);
        if(y>=cap)continue;
        join({true,u,right,x});
        omitCheap=true;cheap=u;
        join({false,left,v,y});
        return true;
      }
    }
    return false;
  }
};
// For selected sorted indices X, take the least r>=1 with # {i in X:i>=b_r} <= r.
// Then X[k-r-1]<b_r and X[k-r]>=b_(r-1). Both tests characterize this r.
// Usage: flex k h cuts low top cap [num den]   where cuts=b0,b1,... extended constantly.
int main(int argc,char**argv){
  if(argc!=7&&argc!=9)return 1;
  int k=atoi(argv[1]),h=atoi(argv[2]),low=atoi(argv[4]),top=atoi(argv[5]);
  string sizes=argv[3];vector<int> cuts;size_t pos=0;
  while(pos<sizes.size()){
    size_t last=sizes.find(',',pos);
    cuts.push_back(stoi(sizes.substr(pos,last-pos)));
    if(last==string::npos)break;
    pos=last+1;
  }
  U cap=atoll(argv[6]);int num=argc==9?atoi(argv[7]):2,den=argc==9?atoi(argv[8]):1;
  assert(k>1&&k<80&&h>=1&&h<=200&&0<low&&low<=top&&cap>0&&num>0&&den>0);
  double t0=wall();
  prepare(top);binom();symbols();
  int lo=lowerP(low),hi=lowerP(top+1);
  assert(!cuts.empty()&&cuts[0]>=k-1&&is_sorted(cuts.begin(),cuts.end())&&cuts.back()<=lo&&cuts.back()<128);
  while(cuts.size()<size_t(k))cuts.push_back(cuts.back());
  printf("BEGIN k=%d H=%d B=%s low=%d top=%d target=%d/%d lo=%d hi=%d cap=%llu\n",
    k,h,sizes.c_str(),low,top,num,den,lo,hi,cap);fflush(stdout);
  U leaves=0,compares=0,examined=0;
  int ran=0;
  for(int r=1;r<k;r++){
    Box z(k,h,cuts[r-1],r,lo,hi,num,den);
    if(!z.possible)continue;
    Run w(z,0);
    w.upper=cuts[r];double t=wall();
    if(!w.run(cap)){printf("CAP r=%d\n",r);return 3;}
    ran++;leaves+=w.hits;compares+=w.candidates;examined+=w.tested;
    printf("STEP r=%d lb=%d rb=%d rows=%llu comparisons=%llu tested=%llu leaves=%llu sec=%.5f\n",r,w.upper,w.b,w.rows,w.candidates,w.tested,w.hits,wall()-t);
    fflush(stdout);
  }
  printf("DONE k=%d H=%d B=%s low=%d top=%d levels=%d comparisons=%llu tested=%llu leaves=%llu sec=%.4f\n",
    k,h,sizes.c_str(),low,top,ran,compares,examined,leaves,wall()-t0);
  return 0;
}
