// Annealing over tree pairs, Fitch's algorithm on all characters. Floating point only for the ratios.
// ./search n mode seconds seed. The printed value is minimised:
//   mode 200: -max r_{j-1}r_{j+1}/r_j^2           (below -1 would refute log-concavity)
//   mode 100: (n-5) - smallest binomial order     (below 0 refutes ultra-log-concavity of order n-5)
//   mode 101: (n-4)/2 - smallest binomial order, only j <= J = floor((n-6)/3)
//   mode 0:   offset N-n of the path-matching reference in r_1/r_0 = 2(N-1)
//   mode -1:  smallest offset N-n with r_{j-1}r_{j+1}/r_j^2 = reference ratio, 1 <= j < J
#include <bits/stdc++.h>
using namespace std; typedef unsigned char u8; typedef long long ll;
int n; size_t N; mt19937_64 rng;
struct Tree{int p[64],c[64][2];}; // nodes 0..n-2 leaves, n-1..2n-4 internal (n-2 of them); root = node with p=-1 (attached to leaf n-1)
int nn;int root(const Tree&t){for(int i=0;i<nn;i++)if(t.p[i]<0)return i;return -1;}
void rep(Tree&t,int par,int a,int b){if(par<0)return; if(t.c[par][0]==a)t.c[par][0]=b;else t.c[par][1]=b;}
Tree rnd(){Tree t;memset(&t,-1,sizeof t);int next=n-1;vector<int>nodes={0};t.p[0]=-1;
 for(int i=1;i<n-1;i++){int e=nodes[rng()%nodes.size()];int v=next++;int q=t.p[e];rep(t,q,e,v);t.p[v]=q;t.c[v][0]=e;t.c[v][1]=i;t.p[e]=v;t.p[i]=v;nodes.push_back(v);nodes.push_back(i);}return t;}
bool spr(Tree&t){int v=rng()%nn;int u=t.p[v];if(u<0)return false;int w=t.c[u][0]==v?t.c[u][1]:t.c[u][0];int q=t.p[u];
 rep(t,q,u,w);t.p[w]=q; // u,v detached
 for(int tr=0;tr<50;tr++){int e=rng()%nn;if(e==u)continue;int a=e;bool in=false;while(a>=0){if(a==v){in=true;break;}a=t.p[a];}if(in)continue;
  int qq=t.p[e];rep(t,qq,e,u);t.p[u]=qq;t.c[u][0]=e;t.c[u][1]=v;t.p[e]=u;t.p[v]=u;return true;}
 rep(t,q,w,u);t.p[w]=u;t.p[u]=q;t.c[u][0]=v;t.c[u][1]=w;t.p[v]=u;return false;}
vector<vector<u8>> leaf; vector<vector<u8>> buf;
void len(const Tree&t,vector<u8>&out){ // state in low 2 bits, cost in buf cost
 static vector<vector<u8>> C; if(C.empty()){C.assign(64,vector<u8>(N,0));}
 vector<int> ord;function<void(int)>f=[&](int v){if(v>=n-1){f(t.c[v][0]);f(t.c[v][1]);ord.push_back(v);}};int r=root(t);f(r);
 for(int v:ord){int a=t.c[v][0],b=t.c[v][1];const u8*A=(a<n-1?leaf[a]:buf[a]).data(),*B=(b<n-1?leaf[b]:buf[b]).data();u8*O=buf[v].data();
  // pack: bits0-1 state, bits 2.. cost
  for(size_t i=0;i<N;i++){u8 s=A[i]&B[i]&3;u8 e=(s==0);u8 st=e?3:s;O[i]=(u8)((((A[i]>>2)+(B[i]>>2)+e)<<2)|st);}}
 u8*O=buf[r].data();for(size_t i=0;i<N;i++)out[i]=(O[i]>>2)+((O[i]&1)==0);}
double Bf(double M,int j){double a=(M-2*j)*(M-2*j-1)/((j+1)*(M-j)),b=(M-2*j+2)*(M-2*j+1)/(j*(M-j+1));return a/b;}
double solve(double q,int j){double lo=2*j+1,hi=2*j+3;if(q<=0)return lo;while(Bf(hi,j)<q){hi*=2;if(hi>1e6)return hi;}for(int i=0;i<45;i++){double m=(lo+hi)/2;(Bf(m,j)<q?lo:hi)=m;}return hi;}
int mode;double val(const vector<ll>&r){int J=(n-6)/3;if(r[0]<=0)return 1e9;if(mode==0)return (double)r[1]/r[0]/2+1-n;
 if(mode==-2)return (double)r[J]/r[J-1];
 if(mode==200){double w=-1;for(int j=1;j+1<n/2-1+1;j++)if(r[j]>0)w=max(w,(double)r[j-1]*r[j+1]/((double)r[j]*r[j]));return -w;}
 if(mode>=100){int K=n/2-1;int top=mode==100?K-2:mode==101?J:J-1;double w=-1e9;for(int j=1;j<=top&&j+1<=K;j++){if(r[j-1]<=0||r[j+1]<=0)continue;double L=(double)r[j]*r[j]*j-(double)(j+1)*r[j-1]*r[j+1];double m=L<=0?1e4:j+(j+1)*(double)r[j-1]*r[j+1]/L;w=max(w,m);}if(w<0)return 1e9;return -(w-(mode==100?n-5:(n-4)/2.0));}
 double b=1e9;for(int j=1;j<J;j++){if(mode>0&&j!=mode)continue;if(r[j]<=0)continue;b=min(b,solve((double)r[j-1]*r[j+1]/((double)r[j]*r[j]),j)-n);}return b;}
string str(const Tree&t,int v){if(v<n-1)return to_string(v);return "("+str(t,t.c[v][0])+","+str(t,t.c[v][1])+")";}
int main(int c,char**a){n=atoi(a[1]);mode=atoi(a[2]);double sec=atof(a[3]);rng.seed(atoi(a[4]));N=1ull<<(n-1);nn=2*n-3;
 leaf.assign(n,vector<u8>(N));buf.assign(nn+1,vector<u8>(N));for(int l=0;l<n-1;l++)for(size_t i=0;i<N;i++)leaf[l][i]=1+((i>>l)&1);
 double best=1e18;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};ll ev=0;
 vector<u8>t(N),s(N);auto R=[&](vector<u8>&t,vector<u8>&s){vector<ll>S(n,0),C(n,0);for(size_t i=0;i<N;i++){S[t[i]]+=s[i];C[t[i]]++;}vector<ll>r;ll q=0;for(int k=1;k<=n/2;k++){q+=S[k]-k*C[k];r.push_back(q);}r.resize(n+2,0);return r;};
 while(el()<sec){Tree T=rnd(),S=T;for(int i=0,m=1+rng()%6;i<m;i++)spr(S);if(rng()%4==0)S=rnd();len(T,t);len(S,s);auto r=R(t,s);double cur=val(r);
  double st=el(),dur=min(sec/6,sec-st);if(dur<=0)break;
  while(el()-st<dur){double T0=0.3*pow(0.01,(el()-st)/dur);if(mode==-2)T0*=0.2;Tree T2=T,S2=S;int w=rng()%3;if(w!=0)spr(S2);else{spr(T2);}
   vector<u8>&tt=t;static vector<u8>t2,s2;t2.resize(N);s2.resize(N);if(w==0)len(T2,t2);else t2=t;if(w!=0)len(S2,s2);else s2=s;
   auto r2=R(t2,s2);ev++;double v=val(r2);if(v>1e8)continue;
   if(v<=cur||exp((cur-v)/T0)>uniform_real_distribution<>(0,1)(rng)){T=T2;S=S2;cur=v;swap(t,t2);swap(s,s2);
    if(v<best-1e-9){best=v;printf("%d mode %d %.5f r=",n,mode,v);for(int j=0;j<=n/2-2;j++)printf("%lld ",r2[j]);printf(" (%s,%d) (%s,%d)\n",str(T,root(T)).c_str(),n-1,str(S,root(S)).c_str(),n-1);}}}
 }printf("evals %lld best %.5f\n",ev,best);}
