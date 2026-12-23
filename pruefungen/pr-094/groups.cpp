// Own check of inequality (1) of gruppen/BEWEIS.md, section 5, for all groups with m arms.
// Own enumeration (T: one tree per shape, S: every labelled tree without a common cherry, no use of automorphisms),
// lengths by minimising over the states of the inner vertices (Sankoff, not Fitch), all nine message pairs of arm U.
// Positivity: coefficients k < K0 in floating point with an error bound, k >= K0 by proved intervals (tables.py).
// usage: groups m table lambda_denominator
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef long long ll;
int m, K0, JT;
struct Tree { vector<array<int,3>> in; };                  // inner vertices 8.., neighbours; leaves 0..m-1
typedef vector<vector<int>> Adj;
Adj adj(const vector<pair<int,int>>&E){ Adj a(2*m-2); for(auto&e:E){a[e.first].push_back(e.second);a[e.second].push_back(e.first);} return a; }
vector<vector<pair<int,int>>> all;
void gen(vector<pair<int,int>> E,int leaf){ if(leaf==m){all.push_back(E);return;} int x=m+leaf-2;
  for(size_t i=0;i<E.size();i++){ auto F=E; auto e=E[i]; F[i]={e.first,x}; F.push_back({x,e.second}); F.push_back({x,leaf}); gen(F,leaf+1);} }
string code(const Adj&a,int v,int p){ if(v<m) return "o"; vector<string> s; for(int c:a[v]) if(c!=p) s.push_back(code(a,c,v)); sort(s.begin(),s.end()); string r="["; for(auto&x:s) r+=x; return r+"]"; }
string shape(const Adj&a){ string b; for(int l=0;l<m;l++) b=max(b,code(a,a[l][0],l)); return b; }
set<pair<int,int>> cherries(const Adj&a){ set<pair<int,int>> r; for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) if(a[i][0]==a[j][0]) r.insert({i,j}); return r; }
void sank(const Adj&a,int v,int p,const int*f,int*c){ if(v<m){c[0]=f[v]==1?99:0; c[1]=f[v]==0?99:0; return;}   // 0,1: fixed state, 2: free
  c[0]=c[1]=0; for(int w:a[v]) if(w!=p){int d[2]; sank(a,w,v,f,d); int c0=min(d[0],d[1]+1),c1=min(d[1],d[0]+1); c[0]+=c0;c[1]+=c1;} }
int len(const Adj&a,const int*f){ int c[2]; sank(a,m,-1,f,c); return min(c[0],c[1]); }
const int NS[5]={1,2,5,6,7};
struct Tab{ vector<double> v; double lo[3][16],hi[3][16],mx[3][16]; } tab[15][5];
int main(int ac,char**av){ m=atoi(av[1]); FILE*f=fopen(av[2],"r"); double lam=1./atoi(av[3]); if(fscanf(f,"%d %d",&K0,&JT)!=2) return 1;
  int D,n; while(fscanf(f,"%d %d",&D,&n)==2){ Tab&t=tab[D][find(NS,NS+5,n)-NS]; t.v.resize(3*JT*K0);
    for(int a=0;a<3;a++) for(int j=0;j<JT;j++){ double x,L; t.mx[a][j]=0; for(int k=0;k<K0;k++){ if(fscanf(f,"%la",&x)!=1) return 1; t.v[(a*JT+j)*K0+k]=x; t.mx[a][j]=max(t.mx[a][j],fabs(x)); }
      if(fscanf(f,"%la %la %la",&t.lo[a][j],&t.hi[a][j],&L)!=3) return 1; } }
  gen({{0,m},{1,m},{2,m}},3); int NT=all.size(); vector<Adj> A; for(auto&E:all) A.push_back(adj(E));
  map<string,int> reps; for(int i=0;i<NT;i++) reps.insert({shape(A[i]),i});
  int P=1; for(int i=0;i<m;i++) P*=3; vector<vector<signed char>> L(NT,vector<signed char>(P));
  #pragma omp parallel for schedule(dynamic)
  for(int i=0;i<NT;i++) for(int x=0;x<P;x++){ int g[8],y=x; for(int j=0;j<m;j++){g[j]=y%3;y/=3;} L[i][x]=len(A[i],g); }
  const double Cs[3]={79/1024.,712/1024.,590/1024.};       // q, a, b: larger constant of the ball at weight 1
  ll pairs=0,cases=0,bad1=0,badP=0; double lmin[5]={9e9,9e9,9e9,9e9,9e9}; vector<string> msg; 
  for(auto&rp:reps){ int ti=rp.second; auto ct=cherries(A[ti]); auto&LT=L[ti];
  #pragma omp parallel for schedule(dynamic) reduction(+:pairs,cases,bad1,badP)
  for(int si=0;si<NT;si++){ if(si==ti) continue; bool c=false; for(auto&p:cherries(A[si])) if(ct.count(p)) c=true; if(c) continue; pairs++; auto&LS=L[si];
    int k=m-1; vector<array<array<ll,20>,5>> H(1<<k); vector<double> num(K0),per(K0); double lm[5]={9e9,9e9,9e9,9e9,9e9};
    for(int arm=0;arm<m;arm++){ memset(H.data(),0,sizeof(H[0])*H.size()); int pa=1; for(int i=0;i<arm;i++) pa*=3;
      for(int r=0;r<P/3;r++){ int base=r%pa+(r/pa)*pa*3; int st=0,y=r; for(int i=0;i<k;i++){ if(y%3==2) st|=1<<i; y/=3; } int pc=__builtin_popcount(st);
        for(int h=0;h<3;h++){ int d=LS[base+h*pa]-LT[base+h*pa]; if(!d) continue; ll dd=(ll)d<<pc;
          for(int g=0;g<3;g++){ int e=LT[base+g*pa]+pc; auto&X=H[st];
            if(g<2&&h==g){X[0][e]+=dd;X[2][e]-=dd;X[3][e]-=dd;} else if(g<2&&h<2) X[2][e]+=dd; else if(g<2) X[3][e]+=dd; else if(h<2) X[4][e]+=dd; else {X[1][e]+=dd;X[4][e]-=2*dd;} } } }
      for(int i=0;i<k;i++) for(int q=0;q<1<<k;q++) if(q>>i&1) for(int s=0;s<5;s++) for(int e=0;e<20;e++) H[q][s][e]+=H[q^(1<<i)][s][e];
      for(int q=0;q<1<<k;q++){ double l[5][16]={}; int D=k+__builtin_popcount(q);
        for(int s=0;s<5;s++){ ll a=0; for(int e=0;e<20;e++){ a+=H[q][s][e]; if(e==0?a!=0:(a&1)) {fprintf(stderr,"divisibility\n");abort();} if(e>16&&a) abort(); if(e&&e<17) l[s][e-1]=a/2; } if(a) abort(); }
        for(int ni=0;ni<5;ni++){ Tab&t=tab[D][ni]; fill(num.begin(),num.end(),0.); double err=0,lo=0;
          for(int a=0;a<2;a++) for(int j=0;j<16;j++) if(l[a][j]){ double x=l[a][j]; double*v=&t.v[(a*JT+j)*K0]; for(int z=0;z<K0;z++) num[z]+=x*v[z]; err+=fabs(x)*t.mx[a][j]; lo+=x>0?x*t.lo[a][j]:x*t.hi[a][j]; }
          err*=1e-13; bool ok=lo>err; for(int z=0;z<K0;z++) ok&=num[z]>err;
          if(!ok){ badP++; if(!(m==4&&q==7&&NS[ni]==2))
              #pragma omp critical
              { ostringstream o; o<<"P+ fails: S#"<<si<<" arm "<<arm<<" q "<<q<<" n "<<NS[ni]; msg.push_back(o.str()); } }
          if(ni<2) continue; cases++;
          fill(per.begin(),per.end(),0.); double ph=0;
          for(int j=0;j<16;j++){ double x=0; for(int s=0;s<3;s++) x+=Cs[s]*fabs(l[2+s][j]); if(x){ double*v=&t.v[(2*JT+j)*K0]; for(int z=0;z<K0;z++) per[z]+=x*v[z]; err+=x*t.mx[2][j]*1e-13; ph+=x*t.hi[2][j]; } }
          bool o1=lo-lam*ph>err; double r=ph>0?lo/ph:9e9; for(int z=0;z<K0;z++) o1&=num[z]-lam*per[z]>err; for(int z=0;z<K0;z++) if(per[z]>0) r=min(r,num[z]/per[z]);
          lm[ni]=min(lm[ni],r); if(!o1) bad1++; } } }
    #pragma omp critical
    for(int i=0;i<5;i++) lmin[i]=min(lmin[i],lm[i]); } }
  printf("m=%d trees %d shapes %zu ordered pairs (T one per shape) %lld | inequalities (1): %lld, not positive: %lld | largest admissible lambda for n=5,6,7: %.4f %.4f %.4f | P+ with F'(sqrt 3) > 0 fails for U of 1,2,5,6,7 leaves: %lld\n",m,NT,reps.size(),pairs,cases,bad1,lmin[2],lmin[3],lmin[4],badP);
  for(size_t i=0;i<msg.size()&&i<5;i++) puts(msg[i].c_str()); }
