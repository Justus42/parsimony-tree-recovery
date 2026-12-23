// All pairs for one n: T up to symmetry with a marked cherry {n-2,n-1}, S every tree without that cherry.
// usage: exhaustive n part parts
#include "jinf.h"
static string canon(const Tr&t,int v,int from,vector<array<int,3>>&ad){ // unrooted shape seen from the cherry node
 if(v<t.n)return "x"; vector<string>s;for(int w:ad[v])if(w!=from)s.push_back(canon(t,w,v,ad));sort(s.begin(),s.end());string r="(";for(auto&q:s)r+=q;return r+")";}
int main(int c,char**v){int n=atoi(v[1]),part=atoi(v[2]),parts=atoi(v[3]),I=n-2,J=n-1;
 Ev e,e0;e.init(n);e0.init(n-2);int mp[64],mp0[64];for(int i=0;i<64;i++){mp[i]=i;mp0[i]=i<n-2?i:-1;}
 map<string,Tr> reps; vector<Tr> stack;
 auto edges=[&](const Tr&t,int m,int nx){vector<int>E;for(int q=1;q<m;q++)E.push_back(q);for(int q=n;q<nx;q++)E.push_back(q);return E;};
 function<void(Tr,int,int,int,const function<void(const Tr&,int)>&)> all=[&](Tr t,int l,int nx,int upto,const function<void(const Tr&,int)>&f){
  if(l==upto){f(t,nx);return;} for(int x:edges(t,l,nx)){Tr u=t;ins(u,l,nx,x);all(u,l+1,nx+1,upto,f);}};
 Tr b;b.n=n;b.root=1;b.par[1]=-1;
 all(b,2,n,n-1,[&](const Tr&t,int nx){Tr u=t;ins(u,J,nx,I);vector<array<int,3>>ad(2*n,{-1,-1,-1});
  for(int q=n;q<2*n-2;q++)ad[q]={u.c[q][0],u.c[q][1],u.par[q]<0?0:u.par[q]};
  int p=u.par[I];int w=u.par[p]<0?0:u.par[p]; string s=canon(u,w,p,ad); if(!reps.count(s))reps[s]=u;});
 vector<Tr> R;for(auto&p:reps)R.push_back(p.second);
 vector<Tr> R0=R;for(auto&t:R0){cut(t,J);cut(t,I);}
 ll pairs=0,viol=0,eq=0;double best=-1e9;string bs; ll cnt=0;
 all(b,2,n,n-2,[&](const Tr&s0,int nx){ if(cnt++%parts!=part)return; vector<ll>L0(R.size());
  for(size_t r=0;r<R.size();r++)L0[r]=3*Lam(lam(R0[r],s0,e0,mp0),n-2);
  all(s0,n-2,nx,n,[&](const Tr&s,int){ if(s.par[I]==s.par[J])return;
   for(size_t r=0;r<R.size();r++){ll L=Lam(lam(R[r],s,e,mp),n);pairs++; if(L<L0[r])viol++; if(L==L0[r])eq++; double q=(double)L0[r]/max(1LL,L); if(q>best){best=q;bs=R[r].str()+" | "+s.str();}}});});
 printf("n=%d part %d/%d: shapes with marked cherry %zu, pairs %lld, violations %lld, equalities %lld, least slack %.5f at %s\n",n,part,parts,R.size(),pairs,viol,eq,1-best,bs.c_str());}
