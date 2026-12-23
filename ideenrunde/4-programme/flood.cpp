// flood n k budget shard of [maxT seed]: for each shape T: ALL trees S within two SPR moves of T (first step up to
// automorphisms of T), then `budget` further best-first expansions (lowest E first, T itself forbidden).
// Prints per run: smallest E at SPR distance 1, 2 (complete) and >=3 (best-first only), all pairs with E<=0.
#include "lib.h"
#include <queue>
#include <ctime>
static Tree relabel(const Tree&s,const std::vector<int>&pi){Tree t=s;for(int i=0;i<s.n;i++){int v=s.nb[i][0];for(int j=0;j<3;j++)if(s.nb[v][j]==i)t.nb[v][j]=pi[i];t.nb[pi[i]][0]=v;}return t;}
static void leavesInOrder(const Tree&t,int v,int from,std::vector<int>&o){ // canonical order
  if(v<t.n){o.push_back(v);return;}int c[2],j=0;for(int i=0;i<3;i++)if(t.nb[v][i]!=from)c[j++]=t.nb[v][i];
  if(canonR(t,c[1],v)<canonR(t,c[0],v))std::swap(c[0],c[1]);leavesInOrder(t,c[0],v,o);leavesInOrder(t,c[1],v,o);}
// generators of Aut(T): swaps of isomorphic branches at a node and across an edge
static std::vector<std::vector<int>> gens(const Tree&t){std::vector<std::vector<int>>g;
  auto sw=[&](int a,int fa,int b,int fb){if(canonR(t,a,fa)!=canonR(t,b,fb))return;std::vector<int>x,y;leavesInOrder(t,a,fa,x);leavesInOrder(t,b,fb,y);std::vector<int>p(t.n);for(int i=0;i<t.n;i++)p[i]=i;for(size_t i=0;i<x.size();i++){p[x[i]]=y[i];p[y[i]]=x[i];}
    if(thash(relabel(t,p))==thash(t))g.push_back(p);};
  for(int v=t.n;v<2*t.n-2;v++)for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)sw(t.nb[v][i],v,t.nb[v][j],v);
  for(int v=t.n;v<2*t.n-2;v++)for(int i=0;i<3;i++){int w=t.nb[v][i];if(w>v)sw(v,w,w,v);}
  return g;}
int main(int c,char**a){int n=atoi(a[1]),k=atoi(a[2]);long B=atol(a[3]);int sh=atoi(a[4]),of=atoi(a[5]);size_t maxT=c>6?atol(a[6]):0; // 0 = all shapes, shuffled if seed != 1
  int seed=c>7?atoi(a[7]):1;double lim=c>8?atof(a[8]):1e9;
  auto TT=shapes(n);std::mt19937 rng(seed);if(seed!=1||maxT)std::shuffle(TT.begin(),TT.end(),rng);if(maxT&&maxT<TT.size())TT.resize(maxT);
  i64 glob[4]={1ll<<60,1ll<<60,1ll<<60,1ll<<60};std::string who[4];long bad=0,trees2=0,scans=0,done=0,badT=0;double minr=9;std::string whor;time_t t0=time(0);
  for(size_t ti=sh;ti<TT.size();ti+=of){if(time(0)-t0>lim)break;const Tree&T=TT[ti];Eng E(T,k);u64 hT=thash(T);auto G=gens(T);
    auto mv=moves(T);std::vector<i64>o;E.scan(T,o,mv.size());scans++;
    std::unordered_map<u64,int>id;std::vector<Tree>L;std::vector<i64>LE;
    for(size_t i=0;i<mv.size();i++){Tree S=applyMove(T,mv[i]);u64 h=thash(S);if(h==hT)continue;if(id.emplace(h,L.size()).second){L.push_back(S);LE.push_back(o[i]);}}
    std::vector<int>uf(L.size());for(size_t i=0;i<uf.size();i++)uf[i]=i;std::function<int(int)>fi=[&](int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;};
    for(auto&g:G)for(size_t i=0;i<L.size();i++){auto it=id.find(thash(relabel(L[i],g)));if(it==id.end())abort();uf[fi(i)]=fi(it->second);}
    bool tb=false;auto note=[&](int d,i64 e,const Tree&S){if(e<glob[d]){glob[d]=e;who[d]=nwk(T)+" "+nwk(S);}if(e<=0){bad++;tb=true;if(bad<=3)printf("HIT n=%d k=%d d=%d E=%ld T=%s S=%s\n",n,k,d,e,nwk(T).c_str(),nwk(S).c_str());}};
    std::unordered_set<u64>seen;seen.insert(hT);for(auto&x:id)seen.insert(x.first);
    typedef std::pair<i64,int>Q;std::priority_queue<Q,std::vector<Q>,std::greater<Q>>pq;std::vector<Tree>pool;std::vector<i64>keep;
    i64 cap=1ll<<60;
    auto orbit=[&](const Tree&U){std::vector<Tree>st={U};while(!st.empty()){Tree V=st.back();st.pop_back();for(auto&g:G){Tree X=relabel(V,g);if(seen.insert(thash(X)).second)st.push_back(X);}}}; // mark all images under Aut(T)
    auto expand=[&](const Tree&S,int d,i64 cap){auto m=moves(S);E.scan(S,o,m.size());scans++;for(size_t i=0;i<m.size();i++){if(o[i]>cap&&o[i]>0)continue;Tree U=applyMove(S,m[i]);u64 h=thash(U);if(!seen.insert(h).second)continue;orbit(U);note(d,o[i],U);pq.push({o[i],(int)pool.size()});pool.push_back(U);}};
    i64 base=*std::min_element(LE.begin(),LE.end());
    for(size_t i=0;i<L.size();i++)note(1,LE[i],L[i]);
    cap=std::max<i64>(1,std::llabs(base))*10;
    for(size_t i=0;i<L.size();i++)if(fi(i)==(int)i){trees2+=L.size();expand(L[i],2,cap);}
    for(long b=0;b<B&&!pq.empty();b++){auto[e,i]=pq.top();pq.pop();Tree S=pool[i];if(b%16==0){i64 x,g;E.eval(S,x,g);if(x!=e)abort();double r=(double)x/(x+2*g);if(r<minr){minr=r;whor=nwk(T)+" "+nwk(S);}}expand(S,3,cap);}
    done++;if(tb)badT++;
    if(done%200==0){printf("  .. %ld T, %lds, minE %ld %ld %ld, E<=0: %ld\n",done,(long)(time(0)-t0),glob[1],glob[2],glob[3],bad);fflush(stdout);}
  }
  printf("RESULT n=%d k=%d shapes=%ld/%zu scans=%ld time=%lds E<=0: %ld pairs, %ld shapes\n",n,k,done,TT.size(),scans,(long)(time(0)-t0),bad,badT);
  for(int d=1;d<4;d++)if(glob[d]<(1ll<<60))printf("  min E dist%s%d: %ld  %s\n",d==3?">=":"=",d,glob[d],who[d].c_str());
  if(minr<9)printf("  min r=E/sum|W| (every 16th expanded): %.5f %s\n",minr,whor.c_str());
}
