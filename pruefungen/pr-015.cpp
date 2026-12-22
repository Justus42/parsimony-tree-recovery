// Independent numerical check: sum_{f in A_k(T)} l(f,T) < sum_{f in A_k(T)} l(f,S) for S != T.
// g++ -O3 -march=native -std=c++17 -pthread pr-015.cpp -o t; ./t self; ./t ex n k (all trees S); ./t search n k seconds (sample)
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef uint64_t u64; typedef vector<vector<int>> Adj;
// tree: vertices 0..n-1 leaves, n..2n-3 inner; adjacency lists
struct Tree{int n; vector<pair<int,int>> E;};
Adj adj(const Tree&t){Adj a(2*t.n-2);for(auto&e:t.E){a[e.first].push_back(e.second);a[e.second].push_back(e.first);}return a;}
Tree star3(int n){Tree t{n,{}};t.E={{0,n},{1,n},{2,n}};return t;}
Tree insertLeaf(const Tree&t,int leaf,int e){Tree r=t;int v=t.n+leaf-2;auto p=r.E[e];r.E[e]={p.first,v};r.E.push_back({v,p.second});r.E.push_back({leaf,v});return r;}
// canonical labelled form: set of splits (side without leaf 0)
vector<u64> splits(const Tree&t){auto a=adj(t);vector<u64> s;function<u64(int,int)> f=[&](int v,int p)->u64{u64 m=v<t.n?1ull<<v:0;for(int w:a[v])if(w!=p)m|=f(w,v);if(v>=t.n)s.push_back(m);return m;};f(a[0][0],0);sort(s.begin(),s.end());return s;}
string shape(const Tree&t){auto a=adj(t);function<string(int,int)> f=[&](int v,int p)->string{vector<string> c;for(int w:a[v])if(w!=p)c.push_back(f(w,v));sort(c.begin(),c.end());string r="(";for(auto&x:c)r+=x;return r+")";};string b;for(int l=0;l<t.n;l++){string s=f(a[l][0],l);if(b.empty()||s<b)b=s;}return b;}
void check(const Tree&t){auto a=adj(t);assert((int)t.E.size()==2*t.n-3);for(int v=0;v<2*t.n-2;v++)assert((int)a[v].size()==(v<t.n?1:3));}
// bit-parallel Fitch over all 2^n characters
static const u64 LOW[6]={0xAAAAAAAAAAAAAAAAull,0xCCCCCCCCCCCCCCCCull,0xF0F0F0F0F0F0F0F0ull,0xFF00FF00FF00FF00ull,0xFFFF0000FFFF0000ull,0xFFFFFFFF00000000ull};
struct Prog{int n;vector<array<int,3>> op;int last;};
Prog compile(const Tree&t){auto a=adj(t);Prog p{t.n,{},0};function<void(int,int)> f=[&](int v,int q){if(v<t.n)return;int c[2],k=0;for(int w:a[v])if(w!=q){f(w,v);c[k++]=w;}p.op.push_back({v,c[0],c[1]});};p.last=a[0][0];f(p.last,0);return p;}
inline void cnt(const Prog&p,u64 w,u64 c[4]){u64 A[64],B[64];for(int i=0;i<p.n;i++){u64 x=i<6?LOW[i]:((w>>(i-6))&1?~0ull:0);A[i]=x;B[i]=~x;}c[0]=c[1]=c[2]=c[3]=0;auto add=[&](u64 u){for(int j=0;j<4;j++){u64 t=c[j]&u;c[j]^=u;u=t;}};
 for(auto&o:p.op){u64 a=A[o[1]]&A[o[2]],b=B[o[1]]&B[o[2]],u=~(a|b);A[o[0]]=a|u;B[o[0]]=b|u;add(u);}
 add(~((A[0]&A[p.last])|(B[0]&B[p.last])));}
vector<u64> maskk(const Tree&t,int k){Prog p=compile(t);vector<u64> m(1ull<<(t.n-6));for(u64 w=0;w<m.size();w++){u64 c[4];cnt(p,w,c);u64 r=~0ull;for(int j=0;j<4;j++)r&=(k>>j&1)?c[j]:~c[j];m[w]=r;}return m;}
long total(const Tree&t,const vector<u64>&m,const vector<int>&nz){Prog p=compile(t);long s=0;for(int w:nz){u64 c[4];cnt(p,w,c);for(int j=0;j<4;j++)s+=(long)__builtin_popcountll(c[j]&m[w])<<j;}return s;}
int fitch1(const Tree&t,u64 f){Prog p=compile(t);u64 c[4];cnt(p,f>>6,c);int s=0;for(int j=0;j<4;j++)s|=((c[j]>>(f&63))&1)<<j;return s;}
// second method 1: definition, minimum over all extensions
int brute(const Tree&t,u64 f){int b=99;for(u64 g=0;g<(1ull<<(t.n-2));g++){u64 h=f|(g<<t.n);int c=0;for(auto&e:t.E)c+=((h>>e.first)^(h>>e.second))&1;b=min(b,c);}return b;}
// second method 2: edge-disjoint a-b paths (Menger), unit augmenting paths
int menger(const Tree&t,u64 f){int N=2*t.n-2;auto a=adj(t);map<pair<int,int>,int> fl;int val=0;while(1){vector<int> pr(N,-2);queue<int> q;for(int i=0;i<t.n;i++)if(f>>i&1){pr[i]=-1;q.push(i);}int end=-1;while(!q.empty()&&end<0){int v=q.front();q.pop();if(v<t.n&&!(f>>v&1)){end=v;break;}for(int w:a[v])if(pr[w]==-2&&fl[{v,w}]<1){pr[w]=v;q.push(w);}}if(end<0)break;val++;for(int v=end;pr[v]>=0;v=pr[v]){fl[{pr[v],v}]++;fl[{v,pr[v]}]--;}}return val;}
Tree randomTree(int n,mt19937_64&r){Tree t=star3(n);for(int l=3;l<n;l++)t=insertLeaf(t,l,r()%t.E.size());vector<int> p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),r);for(auto&e:t.E){if(e.first<n)e.first=p[e.first];if(e.second<n)e.second=p[e.second];}return t;}
Tree caterpillar(int n){Tree t{n,{}};for(int i=0;i<n-3;i++)t.E.push_back({n+i,n+i+1});t.E.push_back({0,n});t.E.push_back({1,n});for(int i=2;i<n-1;i++)t.E.push_back({i,n+i-1});t.E.push_back({n-1,2*n-3});return t;}
Tree balanced(int n){Tree t=star3(n);for(int l=3;l<n;l++){ // split a leaf edge closest to centre
  auto a=adj(t);vector<int> d(2*n-2,99);d[n]=0;queue<int> q;q.push(n);while(!q.empty()){int v=q.front();q.pop();for(int w:a[v])if(d[w]==99){d[w]=d[v]+1;q.push(w);}}
  int b=-1;for(int e=0;e<(int)t.E.size();e++){int x=min(t.E[e].first,t.E[e].second);if(x<n&&(b<0||d[x]<d[min(t.E[b].first,t.E[b].second)]))b=e;}t=insertLeaf(t,l,b);}return t;}
Tree swapSub(const Tree&t,mt19937_64&r){ // NNI
  auto a=adj(t);vector<int> in;for(int i=0;i<(int)t.E.size();i++)if(t.E[i].first>=t.n&&t.E[i].second>=t.n)in.push_back(i);auto e=t.E[in[r()%in.size()]];int u=e.first,v=e.second;vector<int> x,y;for(int w:a[u])if(w!=v)x.push_back(w);for(int w:a[v])if(w!=u)y.push_back(w);int p=x[r()%2],q=y[r()%2];Tree s=t;for(auto&g:s.E){if(minmax(g.first,g.second)==minmax(u,p))g={v,p};else if(minmax(g.first,g.second)==minmax(v,q))g={u,q};}return s;}
Tree swapLeaves(const Tree&t,mt19937_64&r){int x=r()%t.n,y=r()%t.n;Tree s=t;for(auto&g:s.E)for(int*z:{&g.first,&g.second})if(*z==x)*z=y;else if(*z==y)*z=x;return s;}
void all(int n,function<void(const Tree&)> cb){function<void(const Tree&,int)> f=[&](const Tree&t,int l){if(l==n){cb(t);return;}for(int e=0;e<(int)t.E.size();e++)f(insertLeaf(t,l,e),l+1);};f(star3(n),3);}
void exhaustive(int n,int k){map<string,Tree> sh;vector<Tree> ts;all(n,[&](const Tree&t){ts.push_back(t);});for(size_t i=0;i<ts.size();i++)sh.emplace(shape(ts[i]),ts[i]);
 long pairs=0,bad=0,eq=0,mn=1e18;for(auto&[s,T]:sh){auto m=maskk(T,k);vector<int> nz;long A=0;for(size_t w=0;w<m.size();w++)if(m[w]){nz.push_back(w);A+=__builtin_popcountll(m[w]);}long LT=total(T,m,nz);assert(LT==A*k);auto sT=splits(T);
  atomic<size_t> nx{0};mutex mu;vector<thread> th;for(int j=0;j<4;j++)th.emplace_back([&]{long p=0,b=0,q=0,mm=1e18;while(1){size_t i=nx.fetch_add(500);if(i>=ts.size())break;for(size_t h=i;h<min(i+500,ts.size());h++){long d=total(ts[h],m,nz)-LT;if(d<=0&&splits(ts[h])==sT){assert(d==0);continue;}if(d>0&&splits(ts[h])==sT)abort();p++;if(d<0)b++;if(d==0)q++;mm=min(mm,d);}}lock_guard<mutex> g(mu);pairs+=p;bad+=b;eq+=q;mn=min(mn,mm);});for(auto&x:th)x.join();}
 printf("exhaustive n=%d k=%d shapes=%zu trees=%zu pairs=%ld  S better:%ld  tie:%ld  min diff=%ld  [n>=5k+3:%s]\n",n,k,sh.size(),ts.size(),pairs,bad,eq,mn,n>=5*k+3?"yes":"no");fflush(stdout);}
void search(int n,int k,double sec){atomic<long> pairs{0},bad{0},eq{0},mn{(long)1e18};vector<thread> th;auto t0=chrono::steady_clock::now();for(int j=0;j<4;j++)th.emplace_back([&,j]{mt19937_64 r(1000*n+k*17+j);int it=0;auto left=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec;};
  while(left()){int c=(it++*4+j);Tree T=c==0?caterpillar(n):c==1?balanced(n):randomTree(n,r);check(T);auto m=maskk(T,k);vector<int> nz;long A=0;for(size_t w=0;w<m.size();w++)if(m[w]){nz.push_back(w);A+=__builtin_popcountll(m[w]);}long LT=total(T,m,nz);assert(LT==A*k);auto sT=splits(T);
   auto ev=[&](const Tree&S)->long{if(splits(S)==sT)return -1000000000;long d=total(S,m,nz)-LT;pairs++;if(d<0)bad++;if(d==0)eq++;long o=mn;while(d<o&&!mn.compare_exchange_weak(o,d));return d;};
   // start near T, and far away; descend
   for(int st=0;st<3&&left();st++){Tree S=st==0?swapSub(T,r):st==1?swapLeaves(T,r):randomTree(n,r);long d=ev(S);if(d==-1000000000)continue;for(int s=0;s<120&&left();s++){Tree Q=r()%3?swapSub(S,r):swapLeaves(S,r);long e=ev(Q);if(e==-1000000000)continue;if(e<=d){d=e;S=Q;}}}}});for(auto&x:th)x.join();
 printf("search n=%d k=%d pairs=%ld  S better:%ld  tie:%ld  min diff=%ld  [n>=5k+3:%s]\n",n,k,pairs.load(),bad.load(),eq.load(),mn.load(),n>=5*k+3?"yes":"no");fflush(stdout);}
int main(int c,char**v){string m=v[1];if(m=="self"){mt19937_64 r(5);long q=0;for(int i=0;i<60;i++){int n=6+r()%5;Tree t=randomTree(n,r);check(t);for(int j=0;j<60;j++){u64 f=r()&((1ull<<n)-1);int a=fitch1(t,f),b=brute(t,f),d=menger(t,f);if(a!=b||a!=d){printf("MISMATCH %d %d %d\n",a,b,d);return 1;}q++;}}printf("self-test: Fitch = min over extensions = Menger on %ld characters\n",q);}
 else if(m=="ex")exhaustive(atoi(v[2]),atoi(v[3]));else search(atoi(v[2]),atoi(v[3]),atof(v[4]));}
