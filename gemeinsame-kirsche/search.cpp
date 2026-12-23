// Search (simulated annealing over pairs T,S, floating point, first 36 orders in w).  usage: search n seconds seed mode
// mode 0: smallest (F(T,S) - F(T-ij,S-ij)) / (2w F(T-ijl,S-ijl)) over all ends (i,j),l of T.  J fails where it is < 0.
// mode 2: smallest value of max over cherries {i,j} of T with T-ij != S-ij of min over k of (F(T,S)-F(T-ij,S-ij))_k / F_k, k >= 1.
// mode 1: smallest value of max over all ends of min over k of Br_k / F_k.  < 0: no end of T has a non-negative rest Br.
#include <bits/stdc++.h>
using namespace std; typedef signed char i8; typedef long long ll; typedef long double ld;
int n; const int K=36; typedef array<double,K> Ser;
struct Tree{ // rooted at leaf 0: node 0..n-1 leaves; internal n..2n-3 ; root child = rt
  int ch[64][2],pa[64],rt; };
mt19937_64 rng;
int R(int m){return rng()%m;}
void link(Tree&t,int p,int s,int c){ if(p<0){t.rt=c;t.pa[c]=-1;} else {t.ch[p][s]=c;t.pa[c]=p;} }
int side(Tree&t,int v){return t.ch[t.pa[v]][1]==v;}
void regraft(Tree&t,int v,int e){ // move subtree v (with its parent) onto edge above e
  int p=t.pa[v]; int s=t.ch[p][1-side(t,v)]; int g=t.pa[p]; int gs=g<0?0:side(t,p); link(t,g,gs,s);
  int q=t.pa[e]; int qs=q<0?0:side(t,e); link(t,q,qs,p); link(t,p,0,v); link(t,p,1,e);}
void caterpillar(Tree&t){ t.rt=n; t.pa[n]=-1; link(t,n,0,1); link(t,n,1,2); for(int l=3;l<n;l++){ int p=n+l-2,e=t.rt; link(t,-1,0,p); link(t,p,0,l); link(t,p,1,e);} }
bool under(Tree&t,int a,int v){ while(a>=0){ if(a==v)return true; a=t.pa[a];} return false;}
void rnd(Tree&t){ // random insertion
  t.rt=n; t.pa[n]=-1; link(t,n,0,1); link(t,n,1,2);
  for(int l=3;l<n;l++){ int k=R(2*(l)-3); // edges above nodes 1..l-1 and n..n+l-3
    int e= k<l-1? k+1 : n+(k-(l-1)); int p=n+l-2; int q=t.pa[e]; int qs=q<0?0:side(t,e); link(t,q,qs,p); link(t,p,0,l); link(t,p,1,e);} }
void spr(Tree&t){ for(;;){ int v=1+R(2*n-3); if(v>=2*n-2||v==t.rt) continue; int e=1+R(2*n-3); if(e>=2*n-2) continue; int p=t.pa[v]; if(e==p||e==v||under(t,e,v)) continue; if(R(3)){ // prefer near
      if(!(t.pa[e]==p|| (t.pa[p]>=0&&(e==t.pa[p]||t.pa[e]==t.pa[p])) || (t.pa[e]>=0&&t.pa[t.pa[e]]==p))) continue;}
    regraft(t,v,e); return; } }
vector<vector<i8>> col; int NN;
static i8 buf[64][1<<16];
void setup(){ NN=1<<(n-1); col.assign(n,vector<i8>(NN)); for(int i=0;i<n;i++)for(int x=0;x<NN;x++) col[i][x]= i==0?1:((x>>(i-1))&1?-1:1);}
int dep(Tree&t,int v,vector<i8>&cost,int N,unsigned rem,int&top){ // returns buffer idx
  if(v<n){ if(rem>>v&1) return -1; return v; }
  int a=dep(t,t.ch[v][0],cost,N,rem,top),b=dep(t,t.ch[v][1],cost,N,rem,top); if(a<0)return b; if(b<0)return a;
  int o=top++; i8*__restrict C=cost.data(); const i8*A=a<n?col[a].data():buf[a],*B=b<n?col[b].data():buf[b]; i8*O=buf[o];
  for(int x=0;x<N;x++){ i8 p=A[x]*B[x]; i8 s=A[x]+B[x]; C[x]+=(p==-1); O[x]= (i8)((s>0)-(s<0)); }
  return o; }
// removed leaves: handled by enumerating only x with removed bits = 0
void len(Tree&t,vector<i8>&cost,unsigned rem){ cost.assign(NN,0); int top=n; int m=dep(t,t.rt,cost,NN,rem,top); const i8*M=m<n?col[m].data():buf[m]; if(!(rem&1)) for(int x=0;x<NN;x++) cost[x]+= (M[x]*col[0][x]==-1); }
double U[80][K]; // series u^e for e=-40..39 scaled by wc^k
const double wc=1/(3*sqrt(3.0));
void initU(){ for(int e=-40;e<40;e++){ for(int k=0;k<K;k++){ ld v; if(k==0) v=1; else { v=e; for(int i=1;i<=k;i++) v/=i; for(int i=1;i<k;i++) v*=(3*k+e-2*i); } U[e+40][k]=(double)(v*powl(wc,k)); } } }
Ser Fser(vector<i8>&t,vector<i8>&s,int m,ld mult){ // m leaves; mult: duplicates factor
  ll D[40]={0}; for(int x=0;x<NN;x++) D[t[x]]+=s[x]-t[x];
  Ser F; F.fill(0); ll h=0; for(int k=1;k<=m/2;k++){ h+=D[k]; double r=h/mult; // R_{k-1}=h_k/2 *2(both colours)
    int j=k-1,e=3*j+8-m; for(int q=0;q+j<K;q++) F[q+j]+= r*U[e+40][q]*pow(wc,j); }
  return F; }
vector<i8> ct,cs,ct2,cs2;
string nw(Tree&t,int v){ if(v<n) return to_string(v); return "("+nw(t,t.ch[v][0])+","+nw(t,t.ch[v][1])+")";}
int arg;

void clad(Tree&t,int v,vector<unsigned>&m){ if(v<n){m[v]=1u<<v;return;} clad(t,t.ch[v][0],m);clad(t,t.ch[v][1],m);m[v]=m[t.ch[v][0]]|m[t.ch[v][1]]; }
bool verb=false;
double cherry(Tree&T,Tree&S,Ser&F,int&bi,int&bj){ // max over cherries with T-ij != S-ij of min_k (F(T,S)-F(T-ij,S-ij))_k / F_k
  vector<unsigned> m(2*n); clad(T,T.rt,m); unsigned full=(1u<<n)-1; set<unsigned> c2; for(int v=n;v<2*n-2;v++) for(unsigned q:{m[v],full&~m[v]}) if(__builtin_popcount(q)==2) c2.insert(q);
  double best=-9; for(unsigned q:c2){ len(T,ct2,q); len(S,cs2,q); if(ct2==cs2) continue; Ser G=Fser(ct2,cs2,n-2,4); double r=9; for(int k=1;k<K;k++) r=min(r,(F[k]-G[k])/F[k]); if(r>best){best=r;bi=__builtin_ctz(q);bj=31-__builtin_clz(q);} }
  return best<-8?9:best; }
double eval(Tree&T,Tree&S,int&bi,int&bj,int mode){ len(T,ct,0);len(S,cs,0); if(ct==cs) return 9; Ser F=Fser(ct,cs,n,1); if(mode==2) return cherry(T,S,F,bi,bj); double best=mode?-9:9;
  auto tr3=[&](int i,int j,int l){ unsigned rem=(1u<<i)|(1u<<j); len(T,ct2,rem);len(S,cs2,rem); Ser G=Fser(ct2,cs2,n-2,4); rem|=1u<<l; len(T,ct2,rem);len(S,cs2,rem); Ser H=Fser(ct2,cs2,n-3,8);
     double m=9; for(int k=0;k<K;k++) { if(mode) m=min(m,(F[k]-G[k]-(k?2*wc*H[k-1]:0))/F[k]); else if(k&&H[k-1]>1e-12) m=min(m,(F[k]-G[k])/(2*wc*H[k-1])); } if(verb)printf("  end (%d,%d),%d: %.5f\n",i,j,l,m); if(mode?m>best:m<best){best=m;bi=i;bj=j;} };
  vector<unsigned> m(2*n); clad(T,T.rt,m); unsigned full=(1u<<n)-1; vector<unsigned> c2,c3,c4; auto add=[&](unsigned q){int p=__builtin_popcount(q); auto&w= p==2?c2:p==3?c3:c4; if(p>=2&&p<=4&&find(w.begin(),w.end(),q)==w.end()) w.push_back(q);};
  for(int v=n;v<2*n-2;v++){ add(m[v]); add(full&~m[v]); }
  for(unsigned q:c2){ int i=__builtin_ctz(q),j=31-__builtin_clz(q); for(unsigned t:c3) if((t&q)==q) tr3(i,j,__builtin_ctz(t&~q)); for(unsigned t:c4) if((t&q)==q) for(unsigned p:c2) if(p==(t&~q)){ tr3(i,j,__builtin_ctz(p)); tr3(i,j,31-__builtin_clz(p)); } }
  return best; }
int main(int c,char**v){ n=atoi(v[1]); double secs=atof(v[2]); rng.seed(atoi(v[3])); int mode=atoi(v[4]); initU(); setup();
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  double gb=9; ll ev=0; int bi=0,bj=0;
  while(el()<secs){ Tree T,S; rnd(T); if(R(2)) caterpillar(T); S=T; int m=1+R(R(2)?6:3*n); for(int i=0;i<m;i++) spr(S); double cur=eval(T,S,bi,bj,mode); double temp=0.1;
    for(int it=0;it<1500&&el()<secs;it++){ temp*=0.996; Tree T2=T,S2=S; int w=R(3); if(w!=0) spr(S2); if(w==0){ spr(T2);} if(R(4)==0) spr(S2); double e=eval(T2,S2,bi,bj,mode); ev++;
      if(e<cur||exp((cur-e)/temp)*4294967296.0>(rng()&0xffffffff)){ cur=e;T=T2;S=S2; if(e<gb-1e-9){ gb=e; printf("%d %.6f cherry %d,%d T=(0,%s) S=(0,%s)\n",n,gb,bi,bj,nw(T,T.rt).c_str(),nw(S,S.rt).c_str()); } } } }
  printf("n=%d mode %d evals %lld best %.6f\n",n,mode,ev,gb); }
