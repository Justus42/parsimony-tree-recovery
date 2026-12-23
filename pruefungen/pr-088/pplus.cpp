// all pairs T != S on m blocks without common cherry (T up to shape, S arbitrary), all block sizes in {1,2}:
// prints the distinct (n, R) with multiplicity.   R = Delta/(2z(1-z))
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
struct N{int l,r;}; // tree: nodes 0..m-1 leaves; internal nodes appended
struct Tr{int ch[16][2]; int root;};
int m; vector<Tr> trees;
int par_[16];
void gen(Tr t,int k){ // t has leaves 1..k-1, internal m+1.. ; leaf 0 is the root leaf attached at root
  if(k==m){trees.push_back(t);return;}
  int in=m+k-2; // new internal node
  // insert on every edge above node v of the rooted tree
  vector<int> nodes; function<void(int)> dfs=[&](int v){nodes.push_back(v); if(v>=m){dfs(t.ch[v-m][0]);dfs(t.ch[v-m][1]);}}; dfs(t.root);
  for(int v:nodes){Tr s=t; s.ch[in-m][0]=v; s.ch[in-m][1]=k;
    if(v==t.root) s.root=in; else for(int x:nodes) if(x>=m) for(int j=0;j<2;j++) if(t.ch[x-m][j]==v) s.ch[x-m][j]=in;
    gen(s,k+1);} }
string canU(const Tr&t){ // unlabelled unrooted canonical form: min over rootings at leaves
  vector<vector<int>> adj(16); function<void(int)> d=[&](int v){ if(v>=m) for(int j=0;j<2;j++){int c=t.ch[v-m][j]; adj[v].push_back(c);adj[c].push_back(v);d(c);} }; d(t.root); adj[0].push_back(t.root); adj[t.root].push_back(0);
  function<string(int,int)> f=[&](int v,int p)->string{ if(v<m) return "."; vector<string> s; for(int c:adj[v]) if(c!=p) s.push_back(f(c,v)); sort(s.begin(),s.end()); return "("+s[0]+s[1]+")";};
  string b="~"; for(int l=0;l<m;l++) b=min(b,f(adj[l][0],l)); return b;}
set<pair<int,int>> cherries(const Tr&t){ set<pair<int,int>> r; vector<int> nb(m); 
  function<void(int)> d=[&](int v){ if(v>=m){int a=t.ch[v-m][0],b=t.ch[v-m][1]; if(a<m&&b<m) r.insert({min(a,b),max(a,b)}); d(a);d(b);} }; d(t.root);
  if(t.root>=m) for(int j=0;j<2;j++){int c=t.ch[t.root-m][j]; if(c<m) r.insert({0,c});} return r;}
static inline int len(const Tr&t,const int*f){ // f in {1,2,3}
  int st[16]; int c=0; function<int(int)> e; 
  struct R{static int go(const Tr&t,const int*f,int v,int&c){ if(v<m) return f[v]; int a=go(t,f,t.ch[v-m][0],c),b=go(t,f,t.ch[v-m][1],c); int x=a&b; if(x) return x; c++; return a|b;}};
  int a=R::go(t,f,t.root,c); if(!(a&f[0])) c++; return c;}
int main(int ac,char**av){ m=atoi(av[1]); Tr t; memset(&t,0,sizeof t); t.root=1; gen(t,2);
  map<string,int> reps; for(int i=0;i<(int)trees.size();i++) reps.insert({canU(trees[i]),i});
  int P3=1; for(int i=0;i<m;i++)P3*=3; vector<array<int,8>> msg; vector<int> star; 
  for(int x=0;x<P3;x++){array<int,8>f; int y=x,s=0; for(int i=0;i<m;i++){f[i]=1+y%3;y/=3; if(f[i]==3) s|=1<<i;} msg.push_back(f);star.push_back(s);}
  int M=msg.size(); map<pair<int,vector<ll>>,ll> out; ll pairs=0; 
  vector<vector<unsigned char>> L(trees.size());
  #pragma omp parallel for schedule(dynamic)
  for(int i=0;i<(int)trees.size();i++){L[i].resize(M); for(int x=0;x<M;x++) L[i][x]=len(trees[i],msg[x].data());}
  for(auto&rp:reps){ int ti=rp.second; auto ct=cherries(trees[ti]);
   #pragma omp parallel
   { map<pair<int,vector<ll>>,ll> loc; ll pc=0;
   #pragma omp for schedule(dynamic)
   for(int si=0;si<(int)trees.size();si++){ if(si==ti) continue; bool c=false; for(auto&p:cherries(trees[si])) if(ct.count(p)) c=true; if(c) continue; pc++;
     vector<array<ll,24>> D(1<<m); for(auto&d:D) d.fill(0);
     for(int x=0;x<M;x++){int tt=L[ti][x],ss=L[si][x]; if(tt!=ss){int k=__builtin_popcount(star[x]); D[star[x]][tt+k]+=(ll)(ss-tt)<<k;}}
     for(int i=0;i<m;i++) for(int q=0;q<1<<m;q++) if(q>>i&1) for(int j=0;j<24;j++) D[q][j]+=D[q^1<<i][j];
     for(int q=0;q<1<<m;q++){ vector<ll> R; ll H=0; for(int j=0;j<24;j++){H+=D[q][j]; if(j) {if(H%2) abort(); R.push_back(H/2);} else if(H) abort();} if(H) abort(); while(R.size()&&!R.back())R.pop_back();
       loc[{m+__builtin_popcount(q),R}]++; } }
   #pragma omp critical
   { pairs+=pc; for(auto&x:loc) out[x.first]+=x.second; } } }
  fprintf(stderr,"m=%d trees %zu shapes %zu ordered pairs (T fixed per shape) %lld distinct (n,R) %zu\n",m,trees.size(),reps.size(),pairs,out.size());
  for(auto&x:out){printf("%d %lld",x.first.first,x.second); for(ll c:x.first.second) printf(" %lld",c); puts("");} }
