// Test BV, BV+, C_{1/2}, J* (the part of "Flaechen-Systeme" that real tree pairs can test) and the bridge on pairs made of r
// copies of a small block.  Two-colour counts are exact (__int128, n <= 100) or long double; colour-convex counts are long double
// sums of non-negative terms.
//   repeat rand  seconds seed bmin bmax rmin rmax nmax mode   random pairs, exact           mode 0: single leaves, 1: slots may carry clades
//   repeat climb seconds seed b r kind idea nmax [sizes 0/1]  local search, long double     idea: bv bvp omega chalf jstar jstarK bridge bridgeK
//   repeat one   "A" "B" "sizes|1" kind r1 r2 ...             one block pair, long double   (add "x" after "one" for exact)
#include "blocks.h"
#include <omp.h>
struct Res{int n=0; bool ok=false; ld fv=9e9,bv=9e9,bvrel=9e9,bvp=9e9,bvprel=9e9,ch=-1,js=9e9,jse=9e9,br=9e9,omega=0; int fvk=0,bvj=0,chk=0,jsk=0,jsa=0,brk=0; ld bred=0; string chs,jss;};
static const Tr NT=fromList(4,{{0,1},{2,3},{4,5}}),NS=fromList(4,{{0,2},{1,3},{4,5}});
template<class F> static V<ld> toLd(const V<F>&v){return V<ld>(v.begin(),v.end());}
static V<ld> nniD(const vector<int>&s){ V<ld> h={0,2}; for(int m:s){V<ld> u;add(u,h,clade<ld>(m).p[0],0,1);h=u;} int n=nleaf(s); h.resize(n/2+2,0); for(int i=h.size()-1;i>0;i--)h[i]-=h[i-1]; return h;}
static V<ld> nniH(int n){V<ld> h=nniD({2,2,2,n-6});for(size_t i=1;i<h.size();i++)h[i]+=h[i-1];return h;}
// smallest D_{k,2}/C_k over neighbour trees, all size patterns for n <= FULLN, else (2,2,2,n-6)
static int FULLN=60; static map<int,V<ld>> QN; static mutex mu;
static V<ld> qnni(int n){ {lock_guard<mutex> l(mu); auto it=QN.find(n); if(it!=QN.end())return it->second;} int K=(n-3)/3; V<ld> q(K+1,9e9);
  auto one=[&](vector<int> s){ V<ld> d=nniD(s); MC c=localc(NT,NS,s); for(int k=1;k<=K;k++){ld C=k+1<(int)c.q[0].size()?c.q[0][k+1]:0; if(C>0)q[k]=min(q[k],d[k]/2/C);} };
  if(n<=FULLN){for(int a=1;4*a<=n;a++)for(int b=a;a+3*b<=n;b++)for(int c=b;a+b+2*c<=n;c++)one({a,b,c,n-a-b-c});} else one({2,2,2,n-6});
  lock_guard<mutex> l(mu); QN[n]=q; return q;}
// S arises from T by moving one slot (for r = 1 such pairs are excluded from C_{1/2})
static set<unsigned> splits(const Tr&t){unsigned full=(1u<<t.b)-1;set<unsigned> r;for(unsigned c:clusters(t)){if(c&1)c=full^c;if(__builtin_popcount(c)>1&&__builtin_popcount(c)<t.b-1)r.insert(c);}return r;}
static bool oneMove(const Tr&A,const Tr&B){for(int i=0;i<A.b;i++){vector<char> v(A.b,0);v[i]=1;if(splits(drop(A,v))==splits(drop(B,v)))return true;}return false;}
enum{BV=1,CH=2,JS=4,BR=8};
template<class F> static Res eval(const Tr&A,const Tr&B,const vector<int>&sz,int r,int kind,int what){
  Res R; int n=R.n=r*nleaf(sz); if(n<9)return R; typedef M2<F> M; auto J=[](const M&a,const M&b){return join(a,b);}; map<int,M> memo; int b=A.b;
  int save=CAP; CAP=1<<30; M u=local<F>(A,B,sz); M top=skel<M>(u,r,kind,nullptr,0,J,memo); V<F> D=lead(top,n); int K=(n-3)/3; R.ok=true;
  { bool z=true; for(F x:D)z&=x==0; if(z){R.ok=false;return R;} } // T = S
  V<F> h=D; for(size_t i=1;i<h.size();i++)h[i]+=h[i-1]; V<ld> hd=toLd(h),d=toLd(D),nh=nniH(n);
  { ld s=0,t=0; for(size_t i=0;i<h.size();i++){s+=hd[i];t+=i*hd[i];} R.omega=t/s-(ld)(n-5)/3; }
  for(int k=1;k<=K;k++){ld x=d[k]/hd[k]; if(x<R.fv){R.fv=x;R.fvk=k;}}
  for(int j=1;3*j<=n-5;j++){ if(hd[j]==0)continue; ld q=(j+1)*hd[j+1]/((n-5-2*j)*hd[j]),qn=(j+1)*nh[j+1]/((n-5-2*j)*nh[j]);
    if(3*j<=n-6){if(q<R.bv){R.bv=q;R.bvj=j;} if(3*j==n-6)R.bvrel=(q-1)/(qn-1);} else {R.bvp=q;R.bvprel=(q-1)/(qn-1);} }
  if(what&BR){ V<ld> q=qnni(n); map<int,MC> mc; CAPC=K+2; auto JC=[](const MC&a,const MC&b){return joinc(a,b);}; MC c=localc(A,B,sz); c=skel<MC>(c,r,kind,nullptr,0,JC,mc);
    for(int k=1;k<=K;k++){ld C=c.q[0][k+1]; ld v=d[k]/2/C/q[k]; if(v<R.br){R.br=v;R.brk=k;} if(k==K)R.bred=v;} }
  vector<int> ps={0}; if(kind==1&&r>2)ps.push_back(r/2); if(r>1&&(kind==1||(r&(r-1))))ps.push_back(r-1);
  auto cA=cherries(A),cB=cherries(B);
  if((what&CH)&&!(r==1&&(b<4||oneMove(A,B)))){ map<string,V<F>> dummy; for(auto&c:cA){ if(find(cB.begin(),cB.end(),c)!=cB.end())continue; Tr Bi=regraft(B,c.second,c.first),Bj=regraft(B,c.first,c.second); M ui=local<F>(A,Bi,sz),uj=local<F>(A,Bj,sz);
      for(int p:ps){ V<ld> x=toLd(lead(skel<M>(u,r,kind,&ui,p,J,memo),n)),y=toLd(lead(skel<M>(u,r,kind,&uj,p,J,memo),n));
        for(int k=1;k<=K;k++){ld v=min(x[k],y[k])/d[k]; if(d[k]<=0)v=9e9; if(v>R.ch){R.ch=v;R.chk=k;R.chs="cherry "+to_string(c.first)+","+to_string(c.second)+" copy "+to_string(p);}} } } }
  if(what&JS){ vector<vector<char>> rem; for(auto&c:cA)if(sz[c.first]==1&&sz[c.second]==1){vector<char> v(b,0);v[c.first]=v[c.second]=1;rem.push_back(v);} for(int i=0;i<b;i++)if(sz[i]==2){vector<char> v(b,0);v[i]=1;rem.push_back(v);}
    for(auto&v:rem){ vector<int> s2; for(int i=0;i<b;i++)if(!v[i])s2.push_back(sz[i]); if(s2.empty())continue; M um=local<F>(drop(A,v),drop(B,v),s2);
      for(int p:ps){ V<F> x=lead(skel<M>(u,r,kind,&um,p,J,memo),n-2); V<F> e=D; e.resize(D.size()+1,0); for(size_t i=0;i<x.size();i++){e[i]-=x[i];e[i+1]-=x[i]*2;}
        V<ld> P=toLd(e),Q=d; int KK=n+n/2; P.resize(KK+1,0);Q.resize(KK+1,0); int a=0; auto up=[](V<ld>&w){for(int i=w.size()-1;i>0;i--)w[i]+=2*w[i-1];};
        for(int k=1;k<=KK;k++){int na=max(0,(3*k+3-n+1)/2); if(3*k+3-n<=0)na=0; while(a<na){up(P);up(Q);a++;} ld m=P[k]/Q[k]; if(Q[k]<=0)m=P[k]>=0?9e9:-9e9; if(k>=K)R.jse=min(R.jse,m); if(m<R.js){R.js=m;R.jsk=k;R.jsa=a; R.jss="removed"; for(int i=0;i<b;i++)if(v[i])R.jss+=" "+to_string(i); R.jss+=" copy "+to_string(p);}} } } }
  CAP=save; CAPC=1<<30; return R;}
static string ds(const vector<int>&s){string r;for(int x:s)r+=(r.empty()?"":",")+to_string(x);return r;}
static void show(const char*tag,const Res&R,const string&w){ printf("%s n=%d | FV D/h %.5Lf (k=%d) | BV %.5Lf (j=%d) edge/NNI %.4Lf | BV+ %.5Lf rel %.4Lf | omega %.5Lf | C1/2 rho %.5Lf (k=%d %s) | J* %.5Lf (k=%d a=%d %s) k>=K %.5Lf | bridge %.4Lf (k=%d) at K %.4Lf | %s\n",tag,R.n,R.fv,R.fvk,R.bv,R.bvj,R.bvrel>1e9?-1:R.bvrel,R.bvp>1e9?-1:R.bvp,R.bvprel>1e9?-1:R.bvprel,R.omega,R.ch,R.chk,R.chs.c_str(),R.js,R.jsk,R.jsa,R.jss.c_str(),R.jse,R.br>1e9?-1:R.br,R.brk,R.bred,w.c_str()); fflush(stdout);}
static ld score(const Res&R,const string&id){ if(!R.ok)return 9e9; if(id=="bv")return R.bvrel<1e9?R.bvrel:9e9; if(id=="bvp")return R.bvprel<1e9?R.bvprel:9e9; if(id=="omega")return R.omega; if(id=="chalf")return R.ch<0?9e9:-R.ch; if(id=="jstar")return R.js; if(id=="jstarK")return R.jse; if(id=="bridge")return R.br; if(id=="bridgeK")return R.bred>0?R.bred:-9e8; return 9e9;}
static int need(const string&id){return id=="chalf"?CH:id[0]=='j'?JS:id[0]=='b'&&id[1]=='r'?BR:0;}
int main(int c,char**v){ string m=v[1]; setvbuf(stdout,nullptr,_IOLBF,0);
  if(m=="one"){ bool ex=string(v[2])=="x"; int o=ex?3:2; Tr A=parse(v[o]),B=parse(v[o+1]); string s=v[o+2]; vector<int> sz(A.b,1); if(s!="1"){sz.clear();stringstream ss(s);string t;while(getline(ss,t,','))sz.push_back(stoi(t));}
    int kind=atoi(v[o+3]); for(int i=o+4;i<c;i++){int r=atoi(v[i]); int w=15; Res R=ex?eval<I>(A,B,sz,r,kind,w):eval<ld>(A,B,sz,r,kind,w); show(("r="+to_string(r)).c_str(),R,str(A)+" | "+str(B)+" sizes "+ds(sz)+(kind?" cat":" bal"));} return 0;}
  double secs=atof(v[2]); int seed=atoi(v[3]);
  if(m=="rand"){ int b0=atoi(v[4]),b1=atoi(v[5]),r0=atoi(v[6]),r1=atoi(v[7]),nm=atoi(v[8]),mode=atoi(v[9]); 
    const char*ids[]={"bv","bvp","omega","chalf","jstar","jstarK","bridge","bridgeK"}; const int NI_=8; Res best[8]; string wh[8]; ld bs[8]; fill(bs,bs+8,9e9); ld rawbv=9e9; Res rb; string rbw; long cnt=0,bad[7]={0}; map<int,array<ld,8>> byr;
    #pragma omp parallel
    { G g(seed*1000+omp_get_thread_num()); auto t0=chrono::steady_clock::now(); 
      while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ int b=b0+g()%(b1-b0+1),r=r0+g()%(r1-r0+1),kind=g()%2; vector<int> sz(b,1); if(mode)for(int&x:sz)if(g()%3==0)x=1+g()%4; int n=r*nleaf(sz); if(n>nm||n<9)continue;
        Tr A=rnd(b,g,g()%2),B=g()%3?rnd(b,g,g()%2):A; if(B.c==A.c){int k=1+g()%2;while(k--){int i=g()%b,j=g()%b;if(i!=j)B=regraft(B,i,j);}} if(clusters(A)==clusters(B))continue;
        Res R=eval<I>(A,B,sz,r,kind,b<=8?15:7); if(!R.ok)continue; string w=str(A)+" | "+str(B)+" sizes "+ds(sz)+" r="+to_string(r)+(kind?" cat":" bal");
        #pragma omp critical
        { cnt++; if(R.fv<=0)bad[0]++; if(R.bv<1)bad[1]++; if(R.bvp<1)bad[2]++; if(R.ch>2)bad[3]++; if(R.js<-1e-12)bad[4]++; if(R.br<=0)bad[5]++; if(R.bv<rawbv){rawbv=R.bv;rb=R;rbw=w;}
          auto it=byr.find(r); if(it==byr.end()){array<ld,8> z;z.fill(9e9);it=byr.emplace(r,z).first;} for(int i=0;i<NI_;i++){ld s=score(R,ids[i]); it->second[i]=min(it->second[i],s); if(s<bs[i]){bs[i]=s;best[i]=R;wh[i]=w;}} } } }
    printf("pairs %ld  violations: FV %ld BV %ld BV+ %ld C1/2 %ld J* %ld bridge<=0 %ld\n",cnt,bad[0],bad[1],bad[2],bad[3],bad[4],bad[5]); show("smallest BV quotient",rb,rbw);
    for(int i=0;i<NI_;i++)if(bs[i]<1e9)show((string("extreme ")+ids[i]).c_str(),best[i],wh[i]);
    printf("copies:  bv/NNI  bv+/NNI  omega  rho  J*  J*(k>=K)  bridge  bridge(K)\n"); for(auto&e:byr){printf("%d:",e.first);for(int i=0;i<NI_;i++)printf(" %.4Lf",e.second[i]>1e8?-1:i==3?-e.second[i]:e.second[i]);puts("");} return 0;}
  if(m=="climb"){ int b=atoi(v[4]),r=atoi(v[5]),kind=atoi(v[6]); string id=v[7]; int nm=atoi(v[8]),mode=c>9?atoi(v[9]):0; ld gb=9e9; string gs; Res gr; long cnt=0;
    #pragma omp parallel
    { G g(seed*1000+omp_get_thread_num()); auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; int w=need(id);
      while(el()<secs){ Tr A,B; vector<int> sz; ld s=9e9; Res R; auto ok=[&](const vector<int>&z){int n=r*nleaf(z);return n<=nm&&(id!="bvp"?(id=="bv"||id=="bridgeK"?n%3==0:true):n%3==2);}; int tr=0;
        while(s>1e8&&el()<secs&&tr++<100000){A=rnd(b,g,g()%2);B=rnd(b,g,g()%2);sz.assign(b,1);if(mode)for(int&x:sz)if(g()%2)x=1+g()%4;if(!ok(sz))continue;R=eval<ld>(A,B,sz,r,kind,w);s=score(R,id);} if(s>1e8)break; ld T0=.03,T=T0; int st=0;
        while(st<250&&el()<secs){ Tr A2=A,B2=B; auto z2=sz; int h=g()%4; if(h<2||(!mode&&h==3)){int i=g()%b,j=g()%b;if(i==j)continue;(g()%2?A2:B2)=regraft(g()%2?A2:B2,i,j); if(g()%3==0){i=g()%b;j=g()%b;if(i!=j)B2=regraft(B2,i,j);} } else if(h==2){ // swap two slots in B
              int i=g()%b,j=g()%b;for(auto&e:B2.c)for(int*q:{&e.first,&e.second}){if(*q==i)*q=j;else if(*q==j)*q=i;} } else {int i=g()%b; if(g()%6==0)z2[i]=1+g()%(r<3?30:12); else z2[i]=max(1,z2[i]+(g()%2?1:-1)); if(g()%2){int j=g()%b;z2[j]=max(1,z2[j]+(g()%2?1:-1));}}
          if((int)A2.c.size()!=b-1||(int)B2.c.size()!=b-1||!ok(z2)){st++;continue;} Res R2=eval<ld>(A2,B2,z2,r,kind,w); ld s2=score(R2,id); 
          #pragma omp atomic
          cnt++;
          if(s2<s||exp((double)((s-s2)/T))>(g()>>11)*0x1p-53){if(s2<s-1e-9)st=0;else st++;A=A2;B=B2;sz=z2;s=s2;R=R2;}else st++; T=max((ld)1e-4,T*.99L);
          if(s2<gb)
          #pragma omp critical
          if(s2<gb){gb=s2;gs=str(A2)+" | "+str(B2)+" sizes "+ds(z2)+(kind?" cat":" bal");gr=R2;} } } }
    show(("climb "+id+" b="+to_string(b)+" r="+to_string(r)+" evals="+to_string(cnt)).c_str(),gr,gs); return 0;}
}
