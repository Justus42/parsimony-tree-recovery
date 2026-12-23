// Annealing on min over r of F'(r)/(r F(1)), all colourings enumerated, any pair, n <= 22, floating point.
// usage: full n k seconds seed startfile|- temperature
#include "core.h"
int N;vector<int8_t> pc;
void len(const Tree&t,vector<int8_t>&L){ // leaf 0 fixed colour +
 function<pair<vector<int8_t>,vector<int8_t>>(int,int)> rec=[&](int v,int p){vector<int8_t>m(N),l(N,0);
  if(v<n){for(int x=0;x<N;x++)m[x]=(x>>(v-1)&1)?1:-1;return make_pair(m,l);}
  int q=t.slot(v,p);auto A=rec(t.a[v][(q+1)%3],v),B=rec(t.a[v][(q+2)%3],v);
  for(int x=0;x<N;x++){int8_t s=A.first[x]+B.first[x];m[x]=(s>0)-(s<0);l[x]=A.second[x]+B.second[x]+(A.first[x]*B.first[x]==-1);}return make_pair(m,l);};
 auto A=rec(t.a[0][0],0);L.resize(N);for(int x=0;x<N;x++)L[x]=A.second[x]+(A.first[x]==-1);}
void wal(vector<float>&a){for(int h=1;h<N;h*=2)for(int i=0;i<N;i+=2*h)for(int j=i;j<i+h;j++){float x=a[j],y=a[j+h];a[j]=x+y;a[j+h]=x-y;}}
int main(int c,char**v){n=atoi(v[1]);k=atoi(v[2]);double sec=atof(v[3]);rng.seed(atoi(v[4]));N=1<<(n-1);pc.resize(N);for(int x=0;x<N;x++){int p=__builtin_popcount(x);pc[x]=p+(p&1);}
 hs.resize(n);for(auto&x:hs)x=rng();Tree T,S;if(v[5][0]=='-'){T=randt();S=T;}else{ifstream f(v[5]);string a,b,d;getline(f,d);getline(f,a);getline(f,b);T=fromstr(a);S=fromstr(b);}
 double T0=atof(v[6]);double br=0;
 auto spec=[&](const Tree&t,vector<float>&w,vector<float>&l){vector<int8_t>L;len(t,L);w.resize(N);l.resize(N);for(int x=0;x<N;x++){w[x]=L[x]==k;l[x]=L[x];}wal(w);wal(l);};
 vector<float>w,lt,ls,w2,lt2,ls2,tmpv;double rr=0;
 auto val=[&](vector<float>&w,vector<float>&lt,vector<float>&ls){vector<double>C(n+2,0);for(int x=0;x<N;x++)C[pc[x]]+=(double)w[x]*(ls[x]-lt[x]);double F=0;for(double q:C)F+=q;if(fabs(F)<1e-3*N&&C[2]==0)return 99.;double mn=1e18;for(double r=.02;r<=1.001;r+=.02){double s=0;for(int d=2;d<=n;d+=2)s+=d*C[d]*pow(r,d-2);if(s<mn){mn=s;rr=r;}}if(F<=0){printf("LEAD<=0!\n");return -1e6;}return mn/F;};
 spec(T,w,lt);spec(S,tmpv,ls);double cur=val(w,lt,ls),best=cur;Tree bT=T,bS=S;br=rr;long ev=0;auto t0=chrono::steady_clock::now();double el=0;vector<array<int,2>>e,e2;vector<u64>h,h2;
 while((el=chrono::duration<double>(chrono::steady_clock::now()-t0).count())<sec){double tmp=T0*pow(.02,el/sec);Tree T2=T,S2=S;double u=U();bool chT=false,chS=true;
  if(u<.45){e.clear();h.clear();T2.dfs(0,-1,e,h);e2.clear();h2.clear();S2.dfs(0,-1,e2,h2);unordered_map<u64,int>mp;for(size_t i=0;i<h2.size();i++)mp[h2[i]]=i;
   int j=R(e.size());if(!mp.count(h[j]))continue;int j2=mp[h[j]];if(e[j][0]<n||e2[j2][0]<n)continue;auto[u1,v1]=e[j];auto[u2,v2]=e2[j2];T2.prune(u1,v1);S2.prune(u2,v2);e.clear();h.clear();T2.dfs(0,-1,e,h);e2.clear();h2.clear();S2.dfs(0,-1,e2,h2);mp.clear();for(size_t i=0;i<h2.size();i++)mp[h2[i]]=i;
   int g=R(e.size());if(!mp.count(h[g]))continue;int g2=mp[h[g]];T2.ins(u1,v1,e[g][0],e[g][1]);S2.ins(u2,v2,e2[g2][0],e2[g2][1]);chT=true;}
  else{Tree&X=(u<.6?T2:S2);chT=u<.6;chS=!chT;e.clear();h.clear();X.dfs(0,-1,e,h);int j=R(e.size());if(e[j][0]<n)continue;auto[u1,v1]=e[j];X.prune(u1,v1);e.clear();h.clear();X.dfs(0,-1,e,h);int g=R(e.size());X.ins(u1,v1,e[g][0],e[g][1]);}
  if(chT)spec(T2,w2,lt2);if(chS)spec(S2,tmpv,ls2);double x=val(chT?w2:w,chT?lt2:lt,chS?ls2:ls);ev++;
  if(x<cur||U()<exp((cur-x)/tmp)){T=T2;S=S2;cur=x;if(chT){w.swap(w2);lt.swap(lt2);}if(chS)ls.swap(ls2);if(x<best){best=x;bT=T;bS=S;br=rr;}}}
 printf("n=%d k=%d best=%.5f r=%.2f evals=%ld\n%s\n%s\n",n,k,best,br,ev,bT.str(0,-1).c_str(),bS.str(0,-1).c_str());}
