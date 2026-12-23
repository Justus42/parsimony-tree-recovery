// Repeated-block pairs: T = skeleton(A,A,...,A), S = skeleton(B,B,...,B), same skeleton, A and B rooted trees on the same b
// "slots", slot i carrying a common clade of sz[i] leaves.  First-order messages: p0 = sum z^t, p1 = sum (s-t) z^t.
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef long double ld; typedef __int128 I; typedef mt19937_64 G;
struct Tr{int b=0; vector<pair<int,int>> c;};            // slots 0..b-1, inner node b+i has children c[i]; the last one is the root
static int nleaf(const vector<int>&s){return accumulate(s.begin(),s.end(),0);}
static string str(const Tr&t,int v=-1){ if(t.b==1) return "0"; if(v<0) v=t.b+t.c.size()-1; return v<t.b?to_string(v):"("+str(t,t.c[v-t.b].first)+","+str(t,t.c[v-t.b].second)+")";}
static Tr parse(const string&s){ Tr t; t.b=0; for(size_t i=0;i<s.size();i++) if(isdigit(s[i])&&(i==0||!isdigit(s[i-1]))) t.b++;
  size_t p=0; function<int()> f=[&]()->int{ if(s[p]=='('){p++;int a=f();p++;int b=f();p++;t.c.push_back({a,b});return t.b+t.c.size()-1;} int v=0;while(p<s.size()&&isdigit(s[p]))v=10*v+s[p++]-'0';return v;}; f(); return t;}
static Tr fromList(int b,vector<pair<int,int>> c){Tr t;t.b=b;t.c=c;return t;}
static Tr rnd(int b,G&g,int cat=0){ Tr t;t.b=b; vector<int> v(b); iota(v.begin(),v.end(),0); shuffle(v.begin(),v.end(),g);
  if(cat){int x=v[0];for(int i=1;i<b;i++){t.c.push_back({x,v[i]});x=b+i-1;}return t;}
  // uniform-ish: join two random parts
  while(v.size()>1){int i=g()%v.size();swap(v[i],v.back());int x=v.back();v.pop_back();int j=g()%v.size();t.c.push_back({v[j],x});v[j]=b+t.c.size()-1;} return t;}
// remove slot set R (bool per slot); remaining slots are renumbered in order
static Tr drop(const Tr&t,const vector<char>&R){ vector<int> id(t.b),m(t.b+t.c.size()); int k=0; for(int i=0;i<t.b;i++) if(!R[i]) id[i]=k++; Tr r;r.b=k;
  for(int i=0;i<t.b;i++) m[i]=R[i]?-1:id[i];
  for(size_t i=0;i<t.c.size();i++){int a=m[t.c[i].first],b=m[t.c[i].second]; if(a<0||b<0) m[t.b+i]=max(a,b); else {r.c.push_back({a,b}); m[t.b+i]=k+r.c.size()-1;}} return r;}
// slot j is cut off and hung next to slot i
static Tr regraft(const Tr&t,int j,int i){ int N=t.b+t.c.size(); vector<int> m(N,-1); Tr r;r.b=t.b;
  for(int v=0;v<N;v++){ if(v==j) m[v]=-1; else if(v==i){r.c.push_back({i,j});m[v]=t.b+r.c.size()-1;} else if(v<t.b) m[v]=v; else {int a=m[t.c[v-t.b].first],b=m[t.c[v-t.b].second]; if(a<0||b<0)m[v]=max(a,b); else {r.c.push_back({a,b});m[v]=t.b+r.c.size()-1;}}} return r;}
static vector<pair<int,int>> cherries(const Tr&t){vector<pair<int,int>> r;for(auto&c:t.c)if(c.first<t.b&&c.second<t.b)r.push_back(minmax(c.first,c.second));return r;}
static vector<unsigned> clusters(const Tr&t){vector<unsigned> m(t.b+t.c.size());for(int i=0;i<t.b;i++)m[i]=1u<<i;for(size_t i=0;i<t.c.size();i++)m[t.b+i]=m[t.c[i].first]|m[t.c[i].second];sort(m.begin(),m.end());return m;}

template<class F> using V=vector<F>;
template<class F> static void add(V<F>&r,const V<F>&a,const V<F>&b,int sh,int f){ if(a.empty()||b.empty())return; if(r.size()<a.size()+b.size()-1+sh)r.resize(a.size()+b.size()-1+sh);
  for(size_t i=0;i<a.size();i++) if(a[i]!=0){F x=a[i]*(F)f;F*q=&r[i+sh];for(size_t j=0;j<b.size();j++)q[j]+=x*b[j];}}
template<class F> struct M2{ V<F> p[9],q[9]; };          // index 3*(a-1)+(b-1); a,b Fitch sets 1,2,3 of T and S
static thread_local int CAP=1<<30;                                      // keep only powers < CAP
template<class F> static void cut(V<F>&v){ if((int)v.size()>CAP)v.resize(CAP); while(!v.empty()&&v.back()==0)v.pop_back(); }
static const int MIR[9]={4,3,5,1,0,2,7,6,8};
template<class F> static M2<F> join(const M2<F>&x,const M2<F>&y){ M2<F> r; for(int i=0;i<9;i++)if(!x.p[i].empty())for(int j=0;j<9;j++)if(!y.p[j].empty()){
  int a=i/3+1,b=i%3+1,c=j/3+1,d=j%3+1,t=!(a&c),s=!(b&d),k=3*((t?a|c:a&c)-1)+(s?b|d:b&d)-1; if(k>MIR[k])continue;
  add(r.p[k],x.p[i],y.p[j],t,1); add(r.q[k],x.q[i],y.p[j],t,1); add(r.q[k],x.p[i],y.q[j],t,1); if(s!=t)add(r.q[k],x.p[i],y.p[j],t,s-t);} 
  for(int k=0;k<9;k++)if(k<=MIR[k]){cut(r.p[k]);cut(r.q[k]);if(k<MIR[k]){r.p[MIR[k]]=r.p[k];r.q[MIR[k]]=r.q[k];}} return r;}
template<class F> static const M2<F>& clade(int m){ static thread_local vector<M2<F>> C; if(C.empty()){C.resize(2);C[1].p[0]={1};C[1].p[4]={1};} while((int)C.size()<=m)C.push_back(join(C.back(),C[1])); return C[m];}
static inline int fit(const Tr&t,const int*x,int*w,int&k){ k=0; for(int i=0;i<t.b;i++)w[i]=x[i]; int v=t.b; for(auto&c:t.c){int a=w[c.first],b=w[c.second];if(a&b)w[v]=a&b;else{w[v]=a|b;k++;}v++;} return w[v-1];}
template<class F> static M2<F> local(const Tr&A,const Tr&B,const vector<int>&sz){ int b=A.b,w[64],x[32]; M2<F> r; 
  bool one=true; for(int s:sz)one&=s==1; int base=one?2:3,N=1; for(int i=0;i<b;i++)N*=base;
  map<unsigned,vector<array<int,4>>> gr; unordered_map<long long,int> cnt; // key: free mask, state, t, s-t
  for(int q=0;q<N;q++){int y=q;unsigned fr=0;bool ok=true;for(int i=0;i<b;i++){x[i]=y%base+1;y/=base;if(x[i]==3){fr|=1u<<i;if(sz[i]==1)ok=false;}} if(!ok)continue;
    int t,s,a=fit(A,x,w,t),c=fit(B,x,w,s); cnt[((long long)fr<<24)|((3*(a-1)+c-1)<<16)|(t<<8)|(s-t+100)]++;}
  map<unsigned,V<F>> pr; for(auto&e:cnt){unsigned fr=e.first>>24;int k=(e.first>>16)&255,t=(e.first>>8)&255,d=(int)(e.first&255)-100;
    auto it=pr.find(fr); if(it==pr.end()){V<F> z={1};for(int i=0;i<b;i++){if(sz[i]==1)continue;V<F> u;add(u,z,clade<F>(sz[i]).p[fr>>i&1?8:0],0,1);z=u;} it=pr.emplace(fr,z).first;}
    V<F> u={(F)e.second}; add(r.p[k],it->second,u,t,1); if(d)add(r.q[k],it->second,u,t,d);} 
  for(int k=0;k<9;k++){cut(r.p[k]);cut(r.q[k]);} return r;}
// characters without homoplasy on T; states: 0 no colour leaves the cluster, 1 / 2 one colour leaves it in T and S offers it / does not
struct MC{V<ld> p[3],q[3];}; static thread_local int CAPC=1<<30;
static void cutc(MC&r){for(int i=0;i<3;i++)for(auto v:{&r.p[i],&r.q[i]})if((int)v->size()>CAPC)v->resize(CAPC);}
static V<ld> dn(const V<ld>&v){return v.empty()?v:V<ld>(v.begin()+1,v.end());}
static MC joinc(const MC&x,const MC&y){ MC r; for(int i=0;i<3;i++)if(!x.p[i].empty())for(int j=0;j<3;j++)if(!y.p[j].empty()){ 
  if(!i||!j){int k=i+j; add(r.p[k],x.p[i],y.p[j],0,1);add(r.q[k],x.q[i],y.p[j],0,1);add(r.q[k],x.p[i],y.q[j],0,1);} // two colour sets, both trees pay 1
  else{ V<ld> a=dn(x.p[i]),b=dn(x.q[i]); int c=!(i==1&&j==1),k=(i==2&&j==2)?2:1; for(int o:{0,k}){add(r.p[o],a,y.p[j],0,1);add(r.q[o],b,y.p[j],0,1);add(r.q[o],a,y.q[j],0,1);if(c)add(r.q[o],a,y.p[j],0,1);} } } cutc(r); return r;}
static const MC& cladec(int m){ static thread_local vector<MC> C; if(C.empty()){C.resize(2);C[1].p[0]={0,1};C[1].p[1]={0,1};} int sv=CAPC; CAPC=1<<30; while((int)C.size()<=m)C.push_back(joinc(C.back(),C[1])); CAPC=sv; return C[m];}
static MC localc(const Tr&A,const Tr&B,const vector<int>&sz){ int b=A.b; MC r; vector<int> c(b),x(b),w(64); 
  function<void(int,int)> g=[&](int i,int q){ if(i==b){ vector<int> n(q,0);for(int u:c)n[u]++; for(int u=0;u<b;u++)x[u]=1<<c[u]; int t,s,a=fit(A,x.data(),w.data(),t); if(t!=q-1)return; int e=fit(B,x.data(),w.data(),s);
      auto pt=[&](int o){V<ld> z={1};int sh=0;for(int u=0;u<b;u++){bool op=n[c[u]]>1||c[u]==o;V<ld> y;add(y,z,cladec(sz[u]).p[op?1:0],0,1);z=y;} for(int u:n)sh+=u-1; return V<ld>(z.begin()+sh,z.end());};
      V<ld> one={1}; V<ld> z=pt(-1); add(r.p[0],z,one,0,1); if(s!=t)add(r.q[0],z,one,0,s-t);
      for(int o=0;o<q;o++)if(a>>o&1){z=pt(o);int k=(e>>o&1)?1:2;add(r.p[k],z,one,0,1);if(s!=t)add(r.q[k],z,one,0,s-t);} return;}
    for(c[i]=0;c[i]<=q;c[i]++)g(i+1,max(q,c[i]+1)); }; g(0,0); cutc(r); return r;}
// skeleton: kind 0 = balanced (halving), 1 = caterpillar; copy `pos` may be replaced by another message
template<class X,class J> static X skel(const X&u,int r,int kind,const X*alt,int pos,J jn,map<int,X>&memo){
  if(kind==1){X z=pos==0&&alt?*alt:u; if(!(pos==0&&alt)){ // cached prefix
      int have=0; for(auto&e:memo)if(e.first<=((alt)?pos:r))have=e.first; if(have)z=memo[have]; else have=1;
      for(int i=have;i<r;i++){z=jn(z,(alt&&i==pos)?*alt:u); if(!alt||i<pos)if((i+1)%8==0||i+1==pos)memo[i+1]=z;} return z;}
    for(int i=1;i<r;i++)z=jn(z,u); return z;}
  if(!alt){auto it=memo.find(r);if(it!=memo.end())return it->second; X z=r==1?u:jn(skel<X,J>(u,r/2,0,nullptr,0,jn,memo),skel<X,J>(u,r-r/2,0,nullptr,0,jn,memo)); memo[r]=z; return z;}
  if(r==1)return *alt; int h=r/2; return pos<h?jn(skel<X,J>(u,h,0,alt,pos,jn,memo),skel<X,J>(u,r-h,0,nullptr,0,jn,memo)):jn(skel<X,J>(u,h,0,nullptr,0,jn,memo),skel<X,J>(u,r-h,0,alt,pos-h,jn,memo));}
template<class F> static V<F> lead(const M2<F>&m,int n){V<F> d(n/2+2,0);for(int k=0;k<9;k++)for(size_t i=0;i<m.q[k].size();i++)if(i<d.size())d[i]+=m.q[k][i];return d;}
