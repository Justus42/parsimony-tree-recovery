// Orders w^1..w^{KM-1} of (F(T,S) - F(T-ij,S-ij)) / F(T,S) for larger n.  Lists all characters with at most KM changes.
// usage: low_orders n KM seconds seed all.  all = 1: smallest value over all cherries of T; all = 0: value of the best cherry of T.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long double ld; int n,KM; mt19937_64 rng; int R(int m){return rng()%m;}
struct Tree{int ch[130][2],pa[130],rt;};
void link(Tree&t,int p,int s,int c){ if(p<0){t.rt=c;t.pa[c]=-1;} else {t.ch[p][s]=c;t.pa[c]=p;} }
int side(Tree&t,int v){return t.ch[t.pa[v]][1]==v;}
void regraft(Tree&t,int v,int e){int p=t.pa[v];int s=t.ch[p][1-side(t,v)];int g=t.pa[p];int gs=g<0?0:side(t,p);link(t,g,gs,s);int q=t.pa[e];int qs=q<0?0:side(t,e);link(t,q,qs,p);link(t,p,0,v);link(t,p,1,e);}
bool under(Tree&t,int a,int v){while(a>=0){if(a==v)return true;a=t.pa[a];}return false;}
void ins(Tree&t,int l,int e){int p=n+l-2;int q=t.pa[e];int qs=q<0?0:side(t,e);link(t,q,qs,p);link(t,p,0,l);link(t,p,1,e);}
void start(Tree&t){t.rt=n;t.pa[n]=-1;link(t,n,0,1);link(t,n,1,2);}
void rnd(Tree&t){start(t);for(int l=3;l<n;l++){int k=R(2*l-3);ins(t,l,k<l-1?k+1:n+(k-(l-1)));}}
void cat(Tree&t){start(t);for(int l=3;l<n;l++)ins(t,l,t.rt);}
bool spr(Tree&t,bool far){for(int it=0;it<200;it++){int v=1+R(2*n-3);if(v==t.rt)continue;int e=1+R(2*n-3);int p=t.pa[v];if(p<0||e==p||e==v||under(t,e,v))continue;
  if(!far){bool nr=t.pa[e]==p||(t.pa[p]>=0&&(e==t.pa[p]||t.pa[e]==t.pa[p]))||(t.pa[e]>=0&&t.pa[t.pa[e]]==p);if(!nr)continue;} regraft(t,v,e);return true;}return false;}
typedef vector<u64> V; struct St{V a[5][3];}; // msg 0:+ (no bits) ,1:-,2:none
void gen(Tree&t,int v,u64 rem,St&o,bool&ab){ ab=false; if(v<n){ if(rem>>v&1){ab=true;return;} o.a[0][0]={0};o.a[0][1]={1ull<<v};return;}
  St A,B;bool x,y;gen(t,t.ch[v][0],rem,A,x);gen(t,t.ch[v][1],rem,B,y); if(x&&y){ab=true;return;} if(x){o=B;return;} if(y){o=A;return;}
  for(int i=0;i<=KM;i++)for(int p=0;p<3;p++)if(A.a[i][p].size())for(int j=0;i+j<=KM;j++)for(int q=0;q<3;q++){int c=i+j,m;if(p==2)m=q;else if(q==2)m=p;else if(p==q)m=p;else{m=2;c++;}if(c>KM)continue;for(u64 a:A.a[i][p])for(u64 b:B.a[j][q])o.a[c][m].push_back(a|b);}}
int dfs(Tree&t,int v,u64 rem,u64 x,int&c){ if(v<n){return rem>>v&1?0:(x>>v&1?-1:1);} int a=dfs(t,t.ch[v][0],rem,x,c),b=dfs(t,t.ch[v][1],rem,x,c); if(a*b==-1){c++;return 0;} return a?a:b;}
ld U(int e,int k){ if(k==0)return 1; ld v=e; for(int i=2;i<=k;i++)v/=i; for(int i=1;i<k;i++)v*=(3*k+e-2*i); return v;}
void Fs(Tree&T,Tree&S,u64 rem,ld*F,int ext){ // allow rem to contain 0 -> anchor lowest kept leaf
  St o;bool ab;gen(T,T.rt,rem,o,ab); int m=n-__builtin_popcountll(rem); ld D[5]={0}; bool z=rem&1; int an=0; if(z){an=__builtin_ctzll(~rem);}
  for(int i=0;i<=KM;i++)for(int p=0;p<3;p++){int t=i+(!z&&p==1); if(t>KM||t==0)continue; for(u64 x:o.a[i][p]){ if(z&&(x>>an&1))continue; int c=0;int g=dfs(S,S.rt,rem,x,c); if(!z&&g==-1)c++; D[t]+=c-t;}}
  ld h=0;ld Rr[5];for(int k=1;k<=KM;k++){h+=D[k];Rr[k-1]=h;} for(int k=0;k<KM;k++){F[k]=0;for(int j=0;j<=k;j++)F[k]+=Rr[j]*U(3*j+8-m,k-j);} }
string nw(Tree&t,int v){return v<n?to_string(v):"("+nw(t,t.ch[v][0])+","+nw(t,t.ch[v][1])+")";}
int bi,bj,bk;
int ALL=0; // ALL=1: worst cherry, ALL=0: best cherry
double eval(Tree&T,Tree&S,int){ ld F[5],G[5];Fs(T,S,0,F,0); if(F[0]<=0) return 99; double best=ALL?99:-99;
  auto go=[&](int i,int j){u64 rem=(1ull<<i)|(1ull<<j);Fs(T,S,rem,G,0); double m=99;int mk=0; for(int k=1;k<KM;k++){ double r=(double)((F[k]-G[k])/F[k]); if(r<m){m=r;mk=k;} } if(ALL?m<best:m>best){best=m;bi=i;bj=j;bk=mk;}};
  for(int v=n;v<2*n-2;v++)if(T.ch[v][0]<n&&T.ch[v][1]<n) go(T.ch[v][0],T.ch[v][1]); for(int s=0;s<2;s++)if(T.ch[T.rt][s]<n) go(0,T.ch[T.rt][s]); return best;}
int main(int c,char**v){n=atoi(v[1]);KM=atoi(v[2]);double secs=atof(v[3]);rng.seed(atoi(v[4]));ALL=atoi(v[5]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  double gb=99;long ev=0;string bs; while(el()<secs){Tree T,S;if(R(2))rnd(T);else cat(T); if(R(3)==0)rnd(S);else{S=T;int m=1+R(n);for(int i=0;i<m;i++)spr(S,R(2));} double cur=eval(T,S,0);double temp=0.05; int stale=0;
    while(el()<secs&&stale<400){temp*=0.98;Tree T2=T,S2=S;int w=R(4);if(w==0)spr(T2,R(2));else spr(S2,R(2)); if(w==1){spr(S2,0);} double e=eval(T2,S2,0);ev++; if(e<cur-1e-12||exp((cur-e)/max(temp,1e-6))*4294967296.0>(rng()&0xffffffff)){if(e<cur-1e-9)stale=0;cur=e;T=T2;S=S2;if(e<gb){gb=e;char b[60];sprintf(b,"%.6f ord %d ch %d,%d ",gb,bk,bi,bj);bs=string(b)+" T=(0,"+nw(T,T.rt)+") S=(0,"+nw(S,S.rt)+")";}}stale++;} }
  printf("n=%d KM=%d ev=%ld best %s\n",n,KM,ev,bs.c_str());}
