// r-colour version for pairs T,S built from b common blocks (rooted subtrees); exact in __int128 (n <= 33, r <= 4: 4^33 < 2^127).
// For each n and each number m of colour classes: the largest K such that D_{k,m} > 0 for all 1<k<=K over every pair tried
// (k from m-1), and a pair where it stops.  Usage: blocks b r seconds seed n1 n2 ...      b=4: all size patterns, else random
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef __int128 I; typedef vector<I> P;
static P mul(const P&a,const P&b){ P c(a.size()+b.size()-1,0); for(size_t i=0;i<a.size();i++) if(a[i]) for(size_t j=0;j<b.size();j++) c[i+j]+=a[i]*b[j]; return c; }
static void add(P&a,const P&b,I f,int sh){ if(a.size()<b.size()+sh) a.resize(b.size()+sh,0); for(size_t i=0;i<b.size();i++) a[i+sh]+=f*b[i]; }
int R;
typedef vector<P> W; // W[s] = polynomial for ONE given message set of size s (1..R)
static W leafW(){ W w(R+1,P{0}); w[1]=P{1}; return w; }
static W join(const W&a,const W&b){ // Fitch step on symmetric message weights
  W c(R+1,P{0}); int F=1<<R; for(int t=1;t<=R;t++){ int o=(1<<t)-1; for(int x=1;x<F;x++) for(int y=1;y<F;y++){ int q=x&y; int e=0; if(!q){q=x|y;e=1;} if(q!=o) continue; add(c[t],mul(a[__builtin_popcount(x)],b[__builtin_popcount(y)]),1,e);} } return c; }
map<pair<int,int>,W> memo;
static W shapeW(int kind,int s){ // 0 caterpillar, 1 balanced, 2 caterpillar of cherries
  auto key=make_pair(kind,s); auto it=memo.find(key); if(it!=memo.end()) return it->second; W r;
  if(s==1) r=leafW(); else if(kind==0) r=join(shapeW(0,s-1),leafW()); else if(kind==1) r=join(shapeW(1,s/2),shapeW(1,s-s/2));
  else r= s==2? join(leafW(),leafW()) : s==3? join(shapeW(2,2),leafW()) : join(shapeW(2,s-2),shapeW(2,2));
  return memo[key]=r; }
typedef vector<array<int,2>> Tr; // merges, last merge = root edge (its conflict counts)
static Tr rnd(int b,mt19937&g){ vector<int> a(b); iota(a.begin(),a.end(),0); Tr t; int nx=b; while(a.size()>1){ int i=g()%a.size(); swap(a[i],a.back()); int x=a.back(); a.pop_back(); int j=g()%a.size(); int y=a[j]; t.push_back({x,y}); a[j]=nx++; } return t; }
static vector<array<long,3>> table(const Tr&T,const Tr&S,int b,int r,vector<vector<long>>&cnt){ // cnt[sizecode][cT*16+cS]
  int F=(1<<r)-1; long tot=1,sc=1; for(int i=0;i<b;i++){tot*=F;sc*=r;} cnt.assign(sc,vector<long>(256,0)); vector<int> m(3*b);
  for(long c=0;c<tot;c++){ long q=c,code=0; for(int i=0;i<b;i++){ m[i]=q%F+1; q/=F; code=code*r+__builtin_popcount(m[i])-1; }
    int l[2]; int w=0; for(const Tr*t:{&T,&S}){ int nx=b,e=0; for(auto&k:*t){ int u=m[k[0]]&m[k[1]]; if(!u){u=m[k[0]]|m[k[1]];e++;} m[nx++]=u; } l[w++]=e; } cnt[code][l[0]*16+l[1]]++; } return {}; }
static P diff(const vector<vector<long>>&cnt,int b,int r,const vector<const W*>&w,bool count){ // sum z^{lT}(lS-lT)  (or sum z^{lT})
  P D{0}; for(long c=0;c<(long)cnt.size();c++){ map<int,I> f; for(int i=0;i<256;i++) if(cnt[c][i]){ int t=i/16,s=i%16; f[t]+=(I)cnt[c][i]*(count?1:s-t);} bool any=false; for(auto&x:f) any|=x.second!=0; if(!any) continue;
    vector<int> sz(b); long q=c; for(int i=b-1;i>=0;i--){ sz[i]=q%r+1; q/=r; } P p{1}; for(int i=0;i<b;i++) p=mul(p,(*w[i])[sz[i]]); for(auto&x:f) if(x.second!=0) add(D,p,x.second,x.first); } return D; }
int main(int c,char**v){ int b=atoi(v[1]),rmax=atoi(v[2]); double sec=atof(v[3]); int seed=atoi(v[4]); vector<int> ns; for(int i=5;i<c;i++) ns.push_back(atoi(v[i]));
  // block weights for each r
  vector<vector<vector<W>>> bw(rmax+1); int mx=*max_element(ns.begin(),ns.end());
  for(int r=2;r<=rmax;r++){ R=r; memo.clear(); bw[r].assign(3,{}); for(int k=0;k<3;k++){ bw[r][k].push_back({}); for(int s=1;s<=mx-b+1;s++) bw[r][k].push_back(shapeW(k,s)); } }
  map<pair<int,int>,pair<int,string>> best; long tested=0; double per=sec/ns.size();
  for(int n:ns){ double t0=omp_get_wtime(); vector<vector<int>> pats; if(b==4){ for(int a=1;a<=n;a++)for(int d=1;d<=n-a;d++)for(int e=1;e<=n-a-d;e++){int f=n-a-d-e; if(f<1) continue; for(int k=0;k<81;k++) pats.push_back({a,d,e,f,k%3,k/3%3,k/9%3,k/27});} mt19937 g(seed); shuffle(pats.begin(),pats.end(),g);} 
    #pragma omp parallel
    { mt19937 g(seed*1000+n*50+omp_get_thread_num()); long i=omp_get_thread_num(); while(omp_get_wtime()-t0<per){ Tr T,S; if(b==4){T={{0,1},{2,3},{4,5}};S={{0,2},{1,3},{4,5}};} else {T=rnd(b,g);S=rnd(b,g);} 
        vector<vector<vector<long>>> cnt(rmax+1); for(int r=2;r<=rmax;r++) table(T,S,b,r,cnt[r]);
        int reps=b==4?1:20; bool stop=false; for(int q=0;q<reps;q++){ vector<int> sz(b),kd(b); if(b==4){ if(i>=(long)pats.size()){stop=true;break;} for(int j=0;j<4;j++){sz[j]=pats[i][j];kd[j]=pats[i][4+j];} i+=omp_get_num_threads(); } else { fill(sz.begin(),sz.end(),1); int mode=g()%3; int rest=n-b; if(mode==0){ while(rest>0){ int j=g()%b; int a=min(rest,1+(int)(g()%4)); sz[j]+=a; rest-=a; } } else if(mode==1){ for(int j=0;rest>0;j=(j+1)%b){sz[j]++;rest--;} } else { int j=g()%b,h=g()%b; sz[j]+=rest/2; sz[h]+=rest-rest/2; } for(auto&x:kd) x=g()%3; }
          vector<P> D(rmax+1); for(int r=2;r<=rmax;r++){ vector<const W*> w(b); for(int j=0;j<b;j++) w[j]=&bw[r][kd[j]][sz[j]]; D[r]=diff(cnt[r],b,r,w,false); D[r].resize(n+2,0);} 
          bool zero=true; for(auto x:D[2]) zero&=x==0; if(zero) continue; // S = T
          #pragma omp atomic
          tested++;
          for(int m=2;m<=rmax;m++){ int K=m-2; for(int k=m-1;k<n;k++){ I s=0; I bin=1; for(int j=m;j>=2;j--){ s+=((m-j)%2?-1:1)*bin*D[j][k]; bin=bin*j/(m-j+1);} if(s<=0) break; K=k; }
            #pragma omp critical
            { auto key=make_pair(m,n); auto it=best.find(key); if(it==best.end()||K<it->second.first){ string d="sizes"; for(int j=0;j<b;j++) d+=" "+to_string(sz[j])+"cbk"[kd[j]]; d+=" T"; for(auto&x:T) d+=" "+to_string(x[0])+"-"+to_string(x[1]); d+=" S"; for(auto&x:S) d+=" "+to_string(x[0])+"-"+to_string(x[1]); best[key]={K,d}; } } }
        } if(stop) break; } } }
  printf("b=%d pairs tested %ld\n m  n  K(all k<=K fine)  first failing pair\n",b,tested); for(auto&[k,x]:best) printf("%2d %3d %3d   %s\n",k.first,k.second,x.first,x.second.c_str()); }
