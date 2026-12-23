// Second, independent evaluation: sum over the 3^m block messages (a, b, undecided) with weights (X_d, X_d, Y_d),
// X_1=X_2=1, X_d=X_{d-1}+2z X_{d-2}; Y_1=0, Y_d=2z X_{d-1}.  Returns half of the true D_k.
#pragma once
#include "pairs.h"
struct Poly{ll c[14];};
struct Msg{ int K; vector<Poly> X,Y;
  Msg(int K,int nmax):K(K),X(nmax+2),Y(nmax+2){assert(K<14);memset(X.data(),0,sizeof(Poly)*X.size());memset(Y.data(),0,sizeof(Poly)*Y.size());
    X[1].c[0]=1;X[2].c[0]=1;for(int d=3;d<=nmax;d++)for(int i=0;i<=K;i++)X[d].c[i]=X[d-1].c[i]+(i?2*X[d-2].c[i-1]:0);
    for(int d=2;d<=nmax;d++)for(int i=1;i<=K;i++)Y[d].c[i]=2*X[d-1].c[i-1];}
  // cost table over messages; index = sum msg_i*3^i with 0=undecided,1=a,2=b
  static void cost(const Tree&t,vector<signed char>&c){int m=t.m;size_t N=1;for(int i=0;i<m;i++)N*=3;c.assign(N,0);
    vector<array<int,3>> ops;int nx=m;function<int(int,int)> f=[&](int v,int from)->int{if(v<m)return v;int x=-1,y=-1;for(int k=0;k<3;k++)if(t.nb[v][k]!=from){int q=f(t.nb[v][k],v);if(x<0)x=q;else y=q;}ops.push_back({nx,x,y});return nx++;};
    int r=f(t.nb[0][0],0);ops.push_back({nx,r,0});signed char s[64];
    for(size_t q=0;q<N;q++){size_t z=q;for(int i=0;i<m;i++){s[i]=z%3;z/=3;}int k=0;for(auto&o:ops){int a=s[o[1]],b=s[o[2]];if(a&&b){if(a==b)s[o[0]]=a;else{s[o[0]]=0;k++;}}else s[o[0]]=a|b;}c[q]=k;}}
  ll gap(const vector<signed char>&ct,const vector<signed char>&cs,const vector<int>&d,int k){int m=d.size();ll tot=0;vector<size_t>p3(m+1,1);for(int i=0;i<m;i++)p3[i+1]=p3[i]*3;
    // group by cost: build recursively from the top block down
    function<void(int,size_t,const Poly&,bool)> rec=[&](int i,size_t base,const Poly&w,bool dec){
      if(i<0){int t=ct[base],s=cs[base];if(t<=k&&s!=t)tot+=(dec?2:1)*(ll)(s-t)*w.c[k-t];return;}
      auto mul=[&](const Poly&b){Poly r;for(int x=0;x<=k;x++){ll q=0;for(int y=0;y<=x;y++)q+=w.c[y]*b.c[x-y];r.c[x]=q;}return r;};
      {Poly r=mul(X[d[i]]);rec(i-1,base+p3[i],r,true);if(dec)rec(i-1,base+2*p3[i],r,true);}
      if(d[i]>1)rec(i-1,base,mul(Y[d[i]]),dec);};
    Poly one;memset(&one,0,sizeof one);one.c[0]=1;rec(m-1,0,one,false);return tot/2;}
  ll one(const Tree&T,const Tree&S,const vector<int>&d,int k){vector<signed char>a,b;cost(T,a);cost(S,b);return gap(a,b,d,k);}
};
