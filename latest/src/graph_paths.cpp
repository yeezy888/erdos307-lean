// Standalone finite experiments for the bipartite version with missing edges.
// Search order is heuristic. Recheck any reported witness by exact rational arithmetic.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
#include <random>
#include <utility>
using namespace std;
constexpr int LIM=6000;
int skip=0,scheme=0;
int n,cap,tail,best,used, color[LIM],p[LIM],deg[LIM],r[LIM];
uint16_t inv[LIM][LIM];int start[LIM], iters, cutoff;
vector<pair<int,int>> edges;
mt19937 rng(307);
double excess,leftmass;
struct Row {unsigned mask;int size;double cost;};
struct Block {vector<int> col;vector<vector<Row>> rows;};
vector<Block> bl;
inline int invmod(int a,int b){
  int u=1,v=0,m=b;
  while(b){int q=a/b; a-=q*b;swap(a,b);u-=q*v;swap(u,v);}
  return (u%m+m)%m;
}
void prepare(){
  for(int x=2,i=-skip;i<n;++x){
    bool ok=true;for(int d=2;d*d<=x;++d) if(x%d==0){ok=false;break;}
    if(ok){if(i>=0)p[i]=x;i++;}
  }
  double h[2]={};int cnt[2]={};
  for(int i=0;i<n;i++){
    int s=i%2;
    if(scheme>0&&i<scheme)s=0;
    else if(i<14&&!scheme)s=h[0]<=h[1]?0:1;
    else if(cnt[0]!=cnt[1])s=cnt[0]<cnt[1]?0:1;
    color[i]=s;++cnt[s];h[s]+=1./p[i];
    for(int j=0;j<n;j++)if(i!=j)inv[i][j]=invmod(p[j],p[i]);
  }
  excess=h[0]*h[1]-1;
  for(int i=0;i<n;i++){
    start[i]=0;
    for(int j=0;j<n;j++)if(color[i]!=color[j])start[i]=(start[i]+inv[i][j])%p[i];
  }
  bl.resize(tail);
  for(int i=0;i<tail;i++){
    auto &b=bl[i]; b.rows.resize(p[i]);
    for(int j=0;j<i;j++)if(color[i]!=color[j])b.col.push_back(j);
    for(unsigned z=0;z<(1u<<b.col.size());z++){
      int k=__builtin_popcount(z);if(k>cap)continue;
      int s=0;double x=0;
      for(unsigned u=z;u;u&=u-1){int j=b.col[__builtin_ctz(u)];s+=inv[i][j];x+=1./p[j];}
      b.rows[s%p[i]].push_back({z,k,x/p[i]});
    }
    for(auto& v:b.rows)sort(v.begin(),v.end(),[](auto u,auto v){return u.size==v.size?u.cost<v.cost:u.size<v.size;});
  }
}
inline void add(int i,int j) {
  edges.emplace_back(i,j);deg[i]++;deg[j]++;
  r[j]-=inv[j][i];if(r[j]<0)r[j]+=p[j];leftmass-=1./p[i]/p[j];
}
inline void back(int i,int j){
  edges.pop_back();deg[i]--;deg[j]--;
  r[j]+=inv[j][i];if(r[j]>=p[j])r[j]-=p[j];leftmass+=1./p[i]/p[j];
}
bool finish(int i){
  if(++used>cutoff || int(edges.size())>=best || leftmass< -1e-10)return false;
  if(i<0)return fabs(leftmass)<1e-9;
  auto& b=bl[i];
  for(auto a:b.rows[r[i]]){
    if(deg[i]+a.size>cap || int(edges.size())+a.size>=best)break;
    if(a.cost>leftmass+1e-10)continue;
    bool ok=true;for(unsigned u=a.mask;u;u&=u-1)if(deg[b.col[__builtin_ctz(u)]]>=cap){ok=false;break;}
    if(!ok)continue;
    for(unsigned u=a.mask;u;u&=u-1)add(i,b.col[__builtin_ctz(u)]);
    if(finish(i-1))return true;
    for(unsigned u=a.mask;u;u&=u-1)back(i,b.col[__builtin_ctz(u)]);
    if(used>cutoff)return false;
  }
  return false;
}
static int who[66000];
static bool closed[LIM],busy[LIM];
double temp;
struct Link {int v;bool seal;};
using Chain=vector<Link>;
double score(int v){
  double jitter=(0.65+temp*(rng()%10000)*.0001);
  return -jitter*(0.008*deg[v]*deg[v]+0.20/(v+1)+0.45/(cap-deg[v]));
}
pair<double,Chain> grow(int i,int j,int hi,int steps){
  double bests=score(j);
  Chain bestc{{j,false}};
  int x=(p[j]+r[j]-inv[j][i])%p[j];
  if(j>=tail&&x==0)return {2.1,Chain{{j,true}}};
  if(deg[j]>=cap-2)bests-=2;
  if(j<tail||j<hi/3||deg[j]+2>cap||steps==0||x==0)return {bests,bestc};
  int c=invmod(x,p[j]);
  busy[j]=true;
  for(int y=c;y<p[hi];y+=p[j]){
    int k=who[y];
    if(k<0||closed[k]||busy[k]||color[k]==color[j]||deg[k]>=cap)continue;
    auto b=grow(j,k,hi,steps-1);
    double s=b.first+0.95+score(j)*0.25;
    if(s>bests){
      bests=s;bestc={{j,true}};bestc.insert(bestc.end(),b.second.begin(),b.second.end());
    }
  }
  busy[j]=false;
  return {bests,bestc};
}
bool fast(int i,vector<int>& rev,const vector<int>& cand){
  double bs=-1e20; Chain ca,cb;
  auto consider=[&](int a,int b){
    if(b>=0&&deg[i]+2>cap)return;
    if(b>=0)busy[b]=true;
    auto s=grow(i,a,i,10);
    if(b>=0)busy[b]=false;
    for(auto t:s.second)busy[t.v]=true;
    auto t=b<0?pair<double,Chain>{1.2,{}}:grow(i,b,i,10);
    for(auto x:s.second)busy[x.v]=false;
    if(t.first+s.first>bs){
      bs=t.first+s.first;ca=s.second;cb=t.second;
    }
  };
  int c=rev[r[i]];
  if(c>=0)consider(c,-1);
  for(int j:cand){
    int k=rev[(p[i]+r[i]-inv[i][j])%p[i]];
    if(k>=0&&j>k){consider(j,k);consider(k,j);}
  }
  if(ca.empty())return false;
  for(auto &path:{ca,cb}){
    int v=i;
    for(auto t:path){add(v,t.v);if(t.seal)closed[t.v]=true;v=t.v;}
  }
  return true;
}
bool trial(int t){
  fill(closed,closed+n,false);
  fill(who,who+p[n-1]+2,-1);
  for(int i=0;i<n;i++)who[p[i]]=i+0;
  temp=(rng()%150+50)/100.;
  fill(deg,deg+n,0);copy(start,start+n,r);leftmass=excess;edges.clear();
  double jitter=(rng()%100)/50.;
  for(int i=n-1;i>=tail;i--){
    if(closed[i]||r[i]==0)continue;
    if(deg[i]>=cap)return false;
    vector<int> rev(p[i],-1),cand;
    for(int j=0;j<i;j++)if(!closed[j]&&color[i]!=color[j]&&deg[j]<cap){
      rev[inv[i][j]]=j;cand.push_back(j);
    }
    auto grade=[&](int j){
      return (1.+jitter*(rng()%10000)*.0001)*(0.7+0.18*deg[j]*deg[j])*(1.+13./(j+1));};
    if(fast(i,rev,cand))continue;
    int j0=rev[r[i]];
    if(j0>=0&&1./p[j0]/p[i]<leftmass){add(i,j0);continue;}
    if(deg[i]+2>cap)return false;
    double bestv=1e20;int a=-1,b=-1,c=-1;
    for(int j:cand){
      int k=rev[(r[i]-inv[i][j]+p[i])%p[i]];if(k<0||j<=k)continue;
      double s=grade(j)+grade(k);if(s<bestv)bestv=s,a=j,b=k;
    }
    if(a<0&&deg[i]+3<=cap)for(int j:cand)for(int k:cand){
      if(j<=k)continue;
      int l=rev[(r[i]-inv[i][j]-inv[i][k]+2*p[i])%p[i]];if(l<0||l>=k)continue;
      double s=grade(j)+grade(k)+grade(l);if(s<bestv)bestv=s,a=j,b=k,c=l;
    }
    if(a<0)return false;
    add(i,a);add(i,b);if(c>=0)add(i,c);
  }
  used=0;
  if(!finish(tail-1))return false;
  return true;
}
void dump(int t){
  best=(int)edges.size();
  cerr<<"improved at "<<t<<" to "<<best<<" gaps, max degree "<<*max_element(deg,deg+n)<<endl;
  for(int s:{0,1}){cout<<(s?"Q":"P");for(int i=0;i<n;i++)if(color[i]==s)cout<<" "<<p[i];cout<<"\n";}
  cout<<"F";for(auto e:edges){
    int x=e.first,y=e.second;if(color[x])swap(x,y);cout<<" "<<p[x]<<","<<p[y];}
  cout<<endl;
}
int main(int argc,char**argv){
  if(argc<6)return 1;
  n=atoi(argv[1]);cap=atoi(argv[2]);tail=atoi(argv[3]);iters=atoi(argv[4]);cutoff=atoi(argv[5]);
  if(n<60||n>LIM||tail<10||tail>30||tail>=n||cap<1)return 1;
  if(argc>6)rng.seed(atoi(argv[6]));
  if(argc>7)skip=atoi(argv[7]);
  if(argc>8)scheme=atoi(argv[8]);
  if(skip<0||skip>80||scheme<0||scheme>9)return 1;
  best=n*n;prepare();
  for(int t=0;t<iters;t++)if(trial(t))dump(t);
  return best==n*n;
}
