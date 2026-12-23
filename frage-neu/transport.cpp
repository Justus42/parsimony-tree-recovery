// Transport step with payment: T has a cherry (i,j) of common blocks; S' = S with j regrafted next to i (or i next to j).
// Question: is F(T,S)-F(T,S') >= gamma*(Q(T,S)-Q(T,S')) coefficientwise for at least one transport?   Blocks have given sizes.
// usage: transport "sizes" secs seed [K]  : random T,S on the blocks;   transport pair "T" "S" "sizes" : one pair on block labels, prints every transport
#include "quart.h"
static Tree regraft(const Tree&S,int i,int j){ // j next to i, via strings
  function<string(int)> f=[&](int v)->string{ if(v<S.n) return v==j?"":v==i?"("+to_string(i)+","+to_string(j)+")":to_string(v); string a=f(S.L[v]),b=f(S.R[v]); return a.empty()?b:b.empty()?a:"("+a+","+b+")"; };
  string r=f(S.root); if(i==0) r="((0,"+to_string(j)+"),"+r+")"; else if(j!=0) r="(0,"+r+")"; return fromstr(r,S.n); }
static Tree blow(const Tree&t,const vector<int>&d,int n){ vector<string> b; int c=0; for(int s:d){ string x=to_string(c++); for(int q=1;q<s;q++) x="("+x+","+to_string(c++)+")"; b.push_back(x);} function<string(int)> f=[&](int v)->string{ return v<t.n?b[v]:"("+f(t.L[v])+","+f(t.R[v])+")"; }; return fromstr("("+b[0]+","+f(t.root)+")",n); }
int main(int ac,char**av){ KM=12; vector<double> gs={0,.05,.1,.25,.5,1}; auto sizes=[&](string s){ vector<int> d; stringstream q(s); int x; while(q>>x) d.push_back(x); return d; };
  auto run=[&](const Tree&T0,const Tree&S0,const vector<int>&d,bool pr,vector<char>&ok){ int n=0; for(int x:d) n+=x; static map<int,Eng> en; static int last=0; if(last!=n){initX(n);initP(n);last=n;} auto&e=en[n]; e.n=n; Tree T=blow(T0,d,n); auto m=qalg(T); auto fq=[&](const Tree&s,VL&F,VL&Q){ Tree S=blow(s,d,n); vector<double> D; e.D(T,S,D); F=Fser(D,n); Q=QserB(m,S); };
    VL F,Q; fq(S0,F,Q); ok.assign(gs.size(),0); if(F[0]==0){ ok.assign(gs.size(),1); return; } for(auto&c:cherries(T0)) for(int r=0;r<2;r++){ Tree S1=regraft(S0,r?c.j:c.i,r?c.i:c.j); VL F1,Q1; fq(S1,F1,Q1); for(size_t g=0;g<gs.size();g++){ bool o=true; for(int k=0;k<=KM;k++) if(F[k]-F1[k]-gs[g]*(Q[k]-Q1[k])<-1e-9*(1+fabsl(F[k]))) o=false; if(o) ok[g]=1; }
      if(pr){ printf("move %d to %d\n  dF",r?c.i:c.j,r?c.j:c.i); for(int k=0;k<8;k++) printf(" %.1Lf",F[k]-F1[k]); printf("\n  dQ"); for(int k=0;k<8;k++) printf(" %.1Lf",Q[k]-Q1[k]); puts(""); } } };
  if(string(av[1])=="pair"){ auto d=sizes(av[4]); vector<char> ok; run(fromstr(av[2],d.size()),fromstr(av[3],d.size()),d,true,ok); printf("some transport ok for gamma=0,.05,.1,.25,.5,1:"); for(char c:ok) printf(" %d",c); puts(""); return 0; }
  auto d=sizes(av[1]); double secs=atof(av[2]); mt19937 g(atoi(av[3])); auto t0=chrono::steady_clock::now(); long np=0; vector<long> bad(gs.size(),0); vector<string> ex(gs.size()); int m=d.size();
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ Tree T=randtree(m,g),S=randtree(m,g); vector<char> ok; run(T,S,d,false,ok); np++; for(size_t i=0;i<gs.size();i++) if(!ok[i]&&!bad[i]++) ex[i]=str(T)+" "+str(S); }
  printf("sizes %s pairs %ld; pairs without good transport by gamma 0,.05,.1,.25,.5,1:",av[1],np); for(long b:bad) printf(" %ld",b); puts(""); for(auto&x:ex) if(!x.empty()) printf("   %s\n",x.c_str()); }
