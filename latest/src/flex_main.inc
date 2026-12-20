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
