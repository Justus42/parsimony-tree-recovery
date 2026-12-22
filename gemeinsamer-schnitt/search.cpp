// Randomised beam search for a counterexample to W (BEWEIS.md, section 1).  A side is a pair of rooted trees (T1, S1); it is stored as its
// 9 joint message counts by the cost in T1, and the same counts weighted by cost(S1) - cost(T1).  Sides are built by joining two sides or by
// T1 = ((A,B),C), S1 = ((A,C),B); all sides with at most <seed> leaves are listed completely.  Double precision (exact below 2^53).
// usage: search max_leaves_per_side pool_size random_seed new_sides_per_step seed [d]     n = 3k + 3 - d (default d = 0)
// Output per size: largest -2Z / (Delta_1 + Delta_2); W fails exactly if this exceeds 1.  min-ratio: the same for the larger of the two values.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef double D; const int K=24; typedef array<D,K> P;
// state idx (u+1)*3+(v+1), u=T msg, v=S msg; V: 0..8 weights z^{c_T}, 9..17 weights*(c_S-c_T)
typedef array<P,18> V; struct E{string s;int n;V v; P U,W,A,B,Ee; };
static int J(int u,int v,int&c){if(u*v==-1){c++;return 0;}return u?u:v;}
static bool nz(const P&a){for(D x:a)if(x)return 1;return 0;}
static P mul(const P&a,const P&b){P r{};for(int i=0;i<K;i++)if(a[i])for(int k=0;i+k<K;k++)r[i+k]+=a[i]*b[k];return r;}
static void add(P&r,const P&a,int c,D f=1){for(int i=0;i+c<K;i++)r[i+c]+=f*a[i];}
V join(const V&A,const V&B){V R{};for(int i=0;i<9;i++)if(nz(A[i]))for(int k=0;k<9;k++)if(nz(B[k])){int c=0,c2=0;int u=J(i/3-1,k/3-1,c),v=J(i%3-1,k%3-1,c2);if(u<0||(u==0&&v<0))continue;int o=(u+1)*3+v+1;P m=mul(A[i],B[k]);add(R[o],m,c);P d=mul(A[i+9],B[k]),d2=mul(A[i],B[k+9]);for(int q=0;q<K;q++)d[q]+=d2[q]+(c2-c)*m[q];add(R[o+9],d,c);}
 for(int o=0;o<9;o++){int u=o/3-1,v=o%3-1;if(u<0||(u==0&&v<0)){int q=(1-u)*3+(1-v);R[o]=R[q];R[o+9]=R[q+9];}}return R;}
V nni(const V&A,const V&B,const V&C){ // T ((A,B),C)  S ((A,C),B)
 V R{};for(int i=0;i<9;i++)if(nz(A[i]))for(int k=0;k<9;k++)if(nz(B[k])){P ab=mul(A[i],B[k]);P dab=mul(A[i+9],B[k]);{P y=mul(A[i],B[k+9]);for(int q=0;q<K;q++)dab[q]+=y[q];}
 for(int l=0;l<9;l++)if(nz(C[l])){int c=0,d=0;int u=J(J(i/3-1,k/3-1,c),l/3-1,c),v=J(J(i%3-1,l%3-1,d),k%3-1,d);if(u<0||(u==0&&v<0))continue;int o=(u+1)*3+v+1;P m=mul(ab,C[l]);add(R[o],m,c);P e=mul(dab,C[l]),e2=mul(ab,C[l+9]);for(int q=0;q<K;q++)e[q]+=e2[q]+(d-c)*m[q];add(R[o+9],e,c);}}
 for(int o=0;o<9;o++){int u=o/3-1,v=o%3-1;if(u<0||(u==0&&v<0)){int q=(1-u)*3+(1-v);R[o]=R[q];R[o+9]=R[q+9];}}return R;}
vector<P> X;
P Yp(int d){P r{};if(d==0)r[0]=1;if(d>=2)add(r,X[d-1],1,2);return r;}
void fin(E&e){ // idx: (a,a)=8,(a,b)=6,(a,*)=7,(*,a)=5,(*,*)=4
 P p1{},ps{};for(int o:{6,7,8})add(p1,e.v[o+9],0);for(int o:{3,4,5})add(ps,e.v[o+9],0);
 e.A=e.v[7];e.B=P{};add(e.B,e.v[5],0,2);e.Ee=e.A;add(e.Ee,e.v[6],0,2);
 e.W=P{};add(e.W,p1,0,2);add(e.W,ps,0);e.U=P{};add(e.U,p1,0,2);add(e.U,p1,1,2);add(e.U,ps,0,2);add(e.U,e.v[6],0,2);add(e.U,e.v[6],1,-2);add(e.U,e.A,1,-2);add(e.U,e.B,0);}
D cf(const P&a,const P&b,int k){D s=0;for(int i=0;i<=k&&i<K;i++)if(k-i<K&&k-i>=0)s+=a[i]*b[k-i];return s;}
vector<P> Ys;
static bool same(const E&e){return !nz(e.v[7])&&!nz(e.v[6])&&!nz(e.v[5]);}
struct R3{D d1,d2,z;};
R3 val(const E&a,const E&b,int k){D d1=cf(a.U,X[b.n],k)+cf(a.W,Ys[b.n],k),d2=cf(b.U,X[a.n],k)+cf(b.W,Ys[a.n],k);
 auto cz=[&](const P&p,const P&q){return cf(p,q,k);};D z=cf(a.A,b.A,k)+cf(a.A,b.A,k-1)-cz(a.A,b.B)-cz(a.B,b.A)+0.5*cz(a.B,b.B)-cz(a.Ee,b.Ee)+cf(a.Ee,b.Ee,k-1);return{d1,d2,z};}
// all rooted trees on labels
struct T{int l,r,f;};typedef vector<T> TR;
void allrooted(int m,vector<TR>&out){ // labelled rooted trees by insertion; root last index tracked in [0]? store root as last element
 vector<TR> cur={{{-1,-1,0}}}; vector<int> root={0};vector<vector<TR>>x;
 for(int l=1;l<m;l++){vector<TR>nx;vector<int>nr;for(size_t i=0;i<cur.size();i++)for(int e=0;e<(int)cur[i].size();e++){TR t=cur[i];int nn=t.size()+1;for(auto&q:t){if(q.l==e)q.l=nn;if(q.r==e)q.r=nn;}t.push_back({-1,-1,l});t.push_back({e,nn-1,-1});nx.push_back(t);nr.push_back(e==root[i]?nn:root[i]);}cur=nx;root=nr;}
 for(size_t i=0;i<cur.size();i++){cur[i].push_back({root[i],-2,-2});out.push_back(cur[i]);}}
pair<int,int> ev(const TR&t,int u,int x){if(t[u].f>=0)return{(x>>t[u].f&1)?1:-1,0};auto a=ev(t,t[u].l,x),b=ev(t,t[u].r,x);int c=a.second+b.second;int m=J(a.first,b.first,c);return{m,c};}
string sh(const TR&t,int u){if(t[u].f>=0)return "1";string a=sh(t,t[u].l),b=sh(t,t[u].r);if(a>b)swap(a,b);return "("+a+b+")";}
string st(const TR&t,int u){return t[u].f>=0?to_string(t[u].f):"("+st(t,t[u].l)+","+st(t,t[u].r)+")";}
int main(int ac,char**av){int NM=atoi(av[1]),cap=atoi(av[2]);mt19937_64 rng(atoi(av[3]));long budget=atol(av[4]);int seedn=atoi(av[5]),off=ac>6?atoi(av[6]):0;
 X.assign(NM+3,P{});X[1][0]=X[2][0]=1;for(int d=3;d<=NM+2;d++){X[d]=X[d-1];add(X[d],X[d-2],1,2);}for(int d=0;d<=NM+2;d++)Ys.push_back(Yp(d));
 vector<vector<E>> F(NM+1);
 auto keyof=[&](const E&e){string k;for(int o:{8,6,7,5,4,17,15,16,14,13})k.append((const char*)e.v[o].data(),sizeof(P));return k;};
 vector<unordered_set<string>> seen(NM+1);
 auto put=[&](vector<E>&v,E e){fin(e);if(seen[e.n].insert(keyof(e)).second)v.push_back(e);};
 {E e;e.s=".";e.n=1;e.v=V{};e.v[8][0]=e.v[0][0]=1;put(F[1],e);}
 D glob=0;
 for(int n=2;n<=NM;n++){vector<E> all;
  if(n<=seedn){vector<TR> tr;allrooted(n,tr);set<string> shp;vector<vector<signed char>> ms(tr.size()),cs(tr.size());for(size_t i=0;i<tr.size();i++){ms[i].resize(1<<n);cs[i].resize(1<<n);for(int x=0;x<1<<n;x++){auto r=ev(tr[i],tr[i].back().l,x);ms[i][x]=r.first;cs[i][x]=r.second;}}
   for(size_t i=0;i<tr.size();i++)if(shp.insert(sh(tr[i],tr[i].back().l)).second)for(size_t j=0;j<tr.size();j++){E e;e.n=n;e.s="{"+st(tr[i],tr[i].back().l)+"|"+st(tr[j],tr[j].back().l)+"}";e.v=V{};for(int x=0;x<1<<n;x++){int o=(ms[i][x]+1)*3+ms[j][x]+1;e.v[o][cs[i][x]]++;e.v[o+9][cs[i][x]]+=cs[j][x]-cs[i][x];}put(all,e);}
  } else {
   for(int a=1;a<=n/2;a++){long tot=(long)F[a].size()*F[n-a].size();double pr=min(1.0,(double)budget/tot);for(auto&A:F[a])for(auto&B:F[n-a])if(pr>=1||(rng()%1000000)<pr*1e6){E e;e.n=n;e.s="("+A.s+B.s+")";e.v=join(A.v,B.v);put(all,e);}}
   for(long q=0;q<budget;q++){int a=1+rng()%(n-2),b=1+rng()%(n-a-1),c=n-a-b;auto&A=F[a][rng()%F[a].size()];auto&B=F[b][rng()%F[b].size()];auto&C=F[c][rng()%F[c].size()];E e;e.n=n;e.s="["+A.s+B.s+C.s+"]";e.v=nni(A.v,B.v,C.v);put(all,e);}
  }
  // score against partners from pools with n2<=n and (n+n2)%3==0
  vector<array<D,3>> sc(all.size(),{0,0,0});vector<const E*> wh(all.size(),nullptr);vector<int> wk(all.size());
  D lowest[2]={1e300,1e300};
  #pragma omp parallel for schedule(dynamic,64) reduction(min:lowest[:2])
  for(size_t i=0;i<all.size();i++){for(int m=max(2,1);m<=n;m++){if((n+m+off)%3)continue;int k=(n+m+off)/3-1;if(k<1||k>=K)continue;auto&pool=m==n?all:F[m];size_t lim=min<size_t>(pool.size(),500);for(size_t q=0;q<lim;q++){const E&b=pool[pool.size()<=500||q<250?q:(q*2654435761u+i)%pool.size()];R3 r=val(all[i],b,k);if(same(all[i])||same(b))continue;D s=r.d1+r.d2,v=s+2*r.z,mv=max(r.d1,r.d2)+r.z;
 // ratio > 1 exactly if the value is negative; a nonpositive denominator is measured by the value itself
 D w=s>0?-2*r.z/s:1-v,mx=max(r.d1,r.d2)>0?-r.z/max(r.d1,r.d2):1-mv;
 if(v<lowest[0])lowest[0]=v;if(mv<lowest[1])lowest[1]=mv;if(w>sc[i][0]){sc[i][0]=w;wh[i]=&b;wk[i]=k;}if(mx>sc[i][1])sc[i][1]=mx;}}}
  size_t b0=0,b1=0;for(size_t i=0;i<all.size();i++){if(sc[i][0]>sc[b0][0])b0=i;if(sc[i][1]>sc[b1][1])b1=i;}
  if(all.size()){printf("n1=%d cand %zu  W-ratio %.4f (fails if >1) k=%d  min-ratio %.4f  lowest values %.0f, %.0f\n",n,all.size(),sc[b0][0],wk[b0],sc[b1][1],lowest[0],lowest[1]);if(wh[b0]){R3 r=val(all[b0],*wh[b0],wk[b0]);printf("   %s\n   %s  d1 %.0f d2 %.0f z %.0f\n",all[b0].s.c_str(),wh[b0]->s.c_str(),r.d1,r.d2,r.z);}fflush(stdout);}
  // keep: best by scores + random + identical (no change) ones
  vector<size_t> id(all.size());iota(id.begin(),id.end(),0);vector<char> kp(all.size(),0);if((int)all.size()<=cap)fill(kp.begin(),kp.end(),1);{sort(id.begin(),id.end(),[&](size_t a,size_t b){return sc[a][0]>sc[b][0];});for(size_t q=0;q<min<size_t>(cap/2,id.size());q++)kp[id[q]]=1;for(int q=0;q<cap/3;q++)kp[rng()%all.size()]=1;for(size_t i=0;i<all.size();i++)if(!nz(all[i].A)&&!nz(all[i].B)&&!nz(all[i].W)&&!nz(all[i].U))kp[i]=1;}
  for(size_t i:id)if(kp[i])F[n].push_back(all[i]);seen[n].clear();}
}
