// Reviewer's program for pull request 43: small-tree tests straight from the definitions.
// Characters: all 2^(n-1) colourings with leaf n-1 coloured 0 (the colour swap gives the other half).
//   single N        every tree shape with 4..N leaves: (D), d <= 2v, Lemma 1, flip lemma, flow lemma, distribution
//   pairs N         every pair (T up to relabelling, S any) with 5..N leaves: equation (1), c_1 > 0, the case k = 1,
//                   and the smallest value of sum (s - k); n = 8, k = 2 must give -2 (positive control, both colours)
//   hunt n k secs seed     hill climbing on pairs for the smallest sum (s - j), j = 1..k
//   bal tab.txt n k pairs seed   the balance of section 4 on real pairs, every ingredient per character, k <= 12
//                   (tab.txt from: tables.py <folder> export k).  Floating point: a test, not a proof.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef vector<uint8_t> V;
struct Tree{int n,root;vector<int>L,R,P;};          // leaves 0..n-2, inner nodes n..; leaf n-1 hangs above root
mt19937_64 rng;
Tree start(int n){Tree t;t.n=n;t.root=0;t.L.assign(2*n,-1);t.R=t.P=t.L;return t;}
void put(Tree&t,int x,int p,int y){                 // hang x with new parent p on the edge above y
  int q=t.P[y];t.P[p]=q;if(q<0)t.root=p;else(t.L[q]==y?t.L[q]:t.R[q])=p;t.L[p]=y;t.R[p]=x;t.P[x]=t.P[y]=p;}
int cut(Tree&t,int x){int p=t.P[x],s=t.L[p]==x?t.R[p]:t.L[p],q=t.P[p];t.P[s]=q;if(q<0)t.root=s;else(t.L[q]==p?t.L[q]:t.R[q])=s;t.P[x]=-1;return p;}
void nodes(const Tree&t,int v,vector<int>&o){if(t.L[v]>=0){nodes(t,t.L[v],o);nodes(t,t.R[v],o);}o.push_back(v);}
Tree rnd(int n){Tree t=start(n);vector<int>q;for(int i=0;i<n-1;i++)q.push_back(i);shuffle(q.begin(),q.end(),rng);
  t.root=q[0];for(int i=1;i<n-1;i++){vector<int>o;nodes(t,t.root,o);put(t,q[i],n+i-1,o[rng()%o.size()]);}return t;}
void spr(Tree&t){for(;;){vector<int>o;nodes(t,t.root,o);int x=o[rng()%o.size()];if(x==t.root)continue;
  int p=cut(t,x);o.clear();nodes(t,t.root,o);put(t,x,p,o[rng()%o.size()]);return;}}
void all(int n,function<void(const Tree&)>f){Tree t=start(n);function<void(int)>go=[&](int i){if(i==n-1){f(t);return;}
  vector<int>o;nodes(t,t.root,o);for(int y:o){put(t,i,n+i-1,y);go(i+1);cut(t,i);}};go(1);}
string canonUnrooted(const Tree&t){ // smallest string over all leaf rootings
  int n=t.n;vector<vector<int>>a(2*n);auto e=[&](int x,int y){a[x].push_back(y);a[y].push_back(x);};
  vector<int>o;nodes(t,t.root,o);for(int v:o)if(t.P[v]>=0)e(v,t.P[v]);e(n-1,t.root);
  function<string(int,int)>s=[&](int v,int p)->string{if(a[v].size()==1)return "o";vector<string>c;for(int w:a[v])if(w!=p)c.push_back(s(w,v));sort(c.begin(),c.end());return "("+c[0]+c[1]+")";};
  string b;for(int i=0;i<n;i++){string x=s(a[i][0],i);if(b.empty()||x<b)b=x;}return b;}
set<string> splits(const Tree&t){set<string>r;vector<U>m(2*t.n,0);vector<int>o;nodes(t,t.root,o);for(int v:o){m[v]=t.L[v]<0?1ull<<v:m[t.L[v]]|m[t.R[v]];r.insert(to_string(m[v]));}return r;}
bool same(const Tree&a,const Tree&b){return splits(a)==splits(b);}
static const U PAT[6]={0xAAAAAAAAAAAAAAAAull,0xCCCCCCCCCCCCCCCCull,0xF0F0F0F0F0F0F0F0ull,0xFF00FF00FF00FF00ull,0xFFFF0000FFFF0000ull,0xFFFFFFFF00000000ull};
struct Ev{vector<array<int,3>>ops;int root,n;Ev(const Tree&t){n=t.n;root=t.root;vector<int>o;nodes(t,t.root,o);for(int v:o)if(t.L[v]>=0)ops.push_back({v,t.L[v],t.R[v]});}
  void run(U b,U c[5])const{U A[64],B[64];for(int i=0;i<n-1;i++){B[i]=i<6?PAT[i]:((b>>(i-6))&1?~0ull:0);A[i]=~B[i];}
    c[0]=c[1]=c[2]=c[3]=c[4]=0;auto ad=[&](U x){for(int q=0;q<5&&x;q++){U y=c[q]&x;c[q]^=x;x=y;}};
    for(auto&o:ops){U a=A[o[1]]&A[o[2]],d=B[o[1]]&B[o[2]],e=~(a|d);A[o[0]]=a|e;B[o[0]]=d|e;ad(e);}ad(~A[root]);}};
V scores(const Tree&t){U N=1ull<<(t.n-1);V r(N);Ev e(t);for(U b=0;b<(N+63)/64;b++){U c[5];e.run(b,c);for(U j=0;j<64&&b*64+j<N;j++)r[b*64+j]=((c[0]>>j)&1)|((c[1]>>j)&1)<<1|((c[2]>>j)&1)<<2|((c[3]>>j)&1)<<3|((c[4]>>j)&1)<<4;}return r;}
int slow(const Tree&t,U x){ // definition: fewest colour changes over all colourings of inner nodes
  vector<int>o;nodes(t,t.root,o);int m=t.n-2,b=99;for(int q=0;q<1<<m;q++){auto col=[&](int v){return v<t.n?(int)(x>>v&1):(q>>(v-t.n)&1);};
    int c=col(t.root)!=0;for(int v:o)if(t.P[v]>=0)c+=col(v)!=col(t.P[v]);b=min(b,c);}return b;}
U flip(U x,int i,int n){return i<n-1?x^(1ull<<i):x^((1ull<<(n-1))-1);}
#define CHECK(c) if(!(c)){printf("VIOLATION line %d\n",__LINE__);exit(1);}
void single(int N){map<string,Tree>sh;{Tree t=start(3);put(t,1,3,0);sh[canonUnrooted(t)]=t;}
  for(int n=4;n<=N;n++){map<string,Tree>nx;for(auto&kv:sh){vector<int>o;nodes(kv.second,kv.second.root,o);for(int y:o){
      Tree t=start(n);auto f=[&](int v){return v<0?-1:v<n-1?v:v+1;};const Tree&s=kv.second;for(int v:o){t.L[f(v)]=f(s.L[v]);t.R[f(v)]=f(s.R[v]);t.P[f(v)]=f(s.P[v]);}t.root=f(s.root);
      put(t,n-2,2*n-3,f(y));nx[canonUnrooted(t)]=t;}}sh=nx;
    vector<U>dist;long eq1=0,eqf=0,ed=0;double worst=0;
    for(auto&kv:sh){const Tree&t=kv.second;V v=scores(t);U M=v.size();if(n<=8)for(U x=0;x<M;x++)CHECK(slow(t,x)==v[x]);
      vector<U>h(n,0);for(auto x:v)h[x]++;if(dist.empty())dist=h;CHECK(h==dist);
      V u(M),d(M);for(U x=0;x<M;x++)for(int i=0;i<n;i++){int w=v[flip(x,i,n)];CHECK(abs(w-v[x])<=1);u[x]+=w>v[x];d[x]+=w<v[x];}
      for(U y=0;y<M;y++){int k=v[y];if(!k)continue;CHECK(d[y]<=2*k&&u[y]-d[y]>=n-4*k);if(n>4*k){CHECK(u[y]-d[y]>=n-4*k+1);eq1+=u[y]-d[y]==n-4*k+1;}
        double in=0;for(int i=0;i<n;i++){U x=flip(y,i,n);if(v[x]!=k-1)continue;ed++;CHECK(d[y]<=u[x]-(n-4*(k-1)-2));eqf+=d[y]==u[x]-(n-4*(k-1)-2);in+=1.0/u[x];}
        int w=k-1;if(w>=1&&n>=4*w+2){double q=in*(n-2*w)/(2*w+2);worst=max(worst,q);CHECK(q<1+1e-9);}}}
    printf("n=%d shapes=%zu ok; Lemma 1 equality %ld, flip lemma equality %ld of %ld, largest inflow*rho %.4f\n",n,sh.size(),eq1,eqf,ed,worst);fflush(stdout);}}
void pairs(int N){for(int n=5;n<=N;n++){map<string,Tree>sh;all(n,[&](const Tree&t){sh.emplace(canonUnrooted(t),t);});
    vector<long>mn(n,1e9);long cnt=0;for(auto&kv:sh){V a=scores(kv.second);auto sp=splits(kv.second);all(n,[&](const Tree&s){if(splits(s)==sp)return;cnt++;V b=scores(s);
      vector<long>S(n,0),lo(n+1,0),hi(n+1,0);for(U x=0;x<a.size();x++){int t=a[x],q=b[x];CHECK((t==0)==(q==0));S[t]+=q-t;for(int j=min(t,q)+1;j<=max(t,q);j++)(t<q?lo:hi)[j]++;}
      for(int j=1;j<=n;j++)CHECK(lo[j]==hi[j]);CHECK(lo[2]>0&&S[1]>0);for(int j=1;j<n;j++)mn[j]=min(mn[j],2*S[j]);});}
    printf("n=%d pairs=%ld min sum(s-k):",n,cnt);for(int j=1;j<=n/2;j++)printf(" k=%d:%ld",j,mn[j]);puts("");fflush(stdout);}}
void joint(const Tree&T,const Tree&S,int k,vector<long>&D,vector<long>&A,vector<long>&C){ // D[j]=sum_{t=j}(s-j), A[j]=#{t=j}, C[j]=#{t<j<=s}
  Ev e(T),f(S);U N=1ull<<(T.n-1);D.assign(k+1,0);A=C=D;for(U b=0;b<N/64;b++){U c[5],d[5];e.run(b,c);f.run(b,d);
    auto ge=[&](U*w,int j){U gt=0,eq=~0ull;for(int q=4;q>=0;q--){U m=(j>>q)&1?~0ull:0;gt|=eq&w[q]&~m;eq&=~(w[q]^m);}return gt|eq;};
    for(int j=1;j<=k;j++){U g=ge(c,j),m=g&~ge(c,j+1);A[j]+=__builtin_popcountll(m);for(int q=0;q<5;q++)D[j]+=(long)__builtin_popcountll(m&d[q])<<q;C[j]+=__builtin_popcountll(~g&ge(d,j));}}
  for(int j=1;j<=k;j++)D[j]-=j*A[j];}
void hunt(int n,int k,double secs,int seed){rng.seed(seed);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  long ev=0,st=0;vector<double>best(k+1,1e18);vector<long>D,A,C;while(el()<secs){Tree T=rnd(n),S=T;int m=1+rng()%4;if(rng()%3==0)S=rnd(n);else while(m--)spr(S);if(same(T,S))continue;st++;
    auto val=[&](const Tree&a,const Tree&b){joint(a,b,k,D,A,C);ev++;for(int j=1;j<=k;j++){if(D[j]<=0){printf("COUNTEREXAMPLE n=%d k=%d D=%ld\n",n,j,D[j]);exit(1);}CHECK(C[j]>0||j==1);best[j]=min(best[j],(double)D[j]/(j==1?1:C[j]));}return seed%2?(double)D[k]:(double)D[k]/C[k];};
    double cur=val(T,S);for(int f=0;f<60&&el()<secs;){Tree a=T,b=S;int w=rng()%4;if(w==0)spr(a);else spr(b);if(w==3)spr(b);if(same(a,b)){f++;continue;}double v=val(a,b);if(v<=cur){if(v<cur)f=0;else f++;cur=v;T=a;S=b;}else f++;}}
  printf("n=%d k<=%d seed %d: %ld starts, %ld pairs, no counterexample; smallest sum(s-j)/c_{j-1}:",n,k,seed,st,ev);for(int j=2;j<=k;j++)printf(" j=%d:%.4f",j,best[j]);puts("");}
void bal(const char*fn,int n,int k,int cnt,int seed){rng.seed(seed);ifstream in(fn);double Q,eps;int L,R,kk;in>>kk>>L>>R>>Q>>eps;CHECK(kk==k);vector<double>g(L+R+1);for(auto&x:g)in>>x;map<pair<int,int>,array<double,5>>c;int i,j;while(in>>i>>j){array<double,5>w;for(auto&x:w)in>>x;c[{i,j}]=w;}
  auto cl=[&](int x){return max(-L,min(R,x));};U N=1ull<<(n-1);double mrg=1e18;for(int p=0;p<cnt;p++){Tree T=rnd(n),S=T;if(p%3==0)S=rnd(n);else for(int q=0;q<1+p%4;q++)spr(S);if(same(T,S)){p--;continue;}
    V t=scores(T),s=scores(S);vector<array<double,5>>w(N);vector<uint8_t>uT(N),uS(N);double tot=0,sent=0,ded=0,goal=0,cc=0;
    for(U x=0;x<N;x++){if(!t[x])continue;auto it=c.find({cl(t[x]-k),cl(s[x]-k)});w[x]=it==c.end()?array<double,5>{}:it->second;w[x][0]/=k;w[x][1]/=k;w[x][2]/=k;for(int l=0;l<n;l++){U y=flip(x,l,n);uT[x]+=t[y]>t[x];uS[x]+=s[y]>s[x];}}
    for(U x=0;x<N;x++){int a=t[x],b=s[x];if(!a)continue;double ch=0,rf=0,rh=0,mf=0,mh=0;auto&W=w[x];for(int l=0;l<n;l++){U y=flip(x,l,n);int da=t[y]-a,db=s[y]-b;double q=W[0]+W[1]*da+W[2]*db;ch+=q;
        if(!t[y]){CHECK(q<=1e-6);}else{CHECK(q+w[y][0]-w[y][1]*da-w[y][2]*db<=1e-6);if(da<0){rf+=w[y][3]/uT[y];mf=max(mf,w[y][3]);}if(db<0){rh+=w[y][4]/uS[y];mh=max(mh,w[y][4]);}}}
      if(W[3]>0)CHECK(uT[x]>0);if(W[4]>0)CHECK(uS[x]>0);
      CHECK(ch>=n*W[0]+W[1]*(n-4*a+(n>4*a))+W[2]*(n-4*b+(n>4*b))-1e-5);
      if(mf>0)CHECK(rf<=mf*2*a/(n-2*a+2)+1e-5);if(mh>0)CHECK(rh<=mh*2*b/(n-2*b+2)+1e-5);
      double ind=(a==k?Q*(b-k):0)+g[cl(a-k)+L]-g[cl(b-k)+L]-(a<k&&k<=b?eps:0)+W[3]+W[4]+ch-rf-rh;CHECK(ind>=-1e-4);
      tot+=ch;sent+=W[3]+W[4];ded+=rf+rh;if(a==k)goal+=b-k;if(a<k&&k<=b)cc++;}
    CHECK(tot<=1e-2*1);CHECK(fabs(sent-ded)<=1e-9*sent+1e-3);CHECK(cc>0&&goal*Q>=eps*cc);mrg=min(mrg,goal/cc);}
  printf("balance k=%d n=%d: %d pairs, every ingredient holds, smallest sum(s-k)/c = %.4f\n",k,n,cnt,mrg);}
int main(int c,char**a){string m=a[1];if(m=="single")single(atoi(a[2]));if(m=="pairs")pairs(atoi(a[2]));if(m=="hunt")hunt(atoi(a[2]),atoi(a[3]),atof(a[4]),atoi(a[5]));if(m=="bal")bal(a[2],atoi(a[3]),atoi(a[4]),atoi(a[5]),atoi(a[6]));}
