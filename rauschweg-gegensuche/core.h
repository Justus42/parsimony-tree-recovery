// Shared by pairs.cpp, two.cpp and full.cpp: labelled unrooted trees (leaf 0 fixed), prune and regraft,
// lam = prod f over the path i..j (S side), what = [z^k] coefficients of the pair weights of T (contour integral).
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef complex<double> cd;
mt19937_64 rng; double U(){return (rng()>>11)*0x1p-53;} int R(int m){return rng()%m;}
int n,k,Mh,M; vector<cd> zs; vector<vector<float>> gre,gim; vector<double> pre,pim; vector<double> f; vector<u64> hs; u64 H;
struct Tree{ vector<array<int,3>> a; // leaves 0..n-1 (only a[0]), internal n..2n-3
 Tree():a(2*n-2,{-1,-1,-1}){}
 int slot(int u,int v)const{for(int i=0;i<3;i++)if(a[u][i]==v)return i;return -1;}
 void rep(int u,int o,int w){a[u][slot(u,o)]=w;}
 // prune: u internal, v nbr; returns after joining other two nbrs p,q
 pair<int,int> prune(int u,int v){int o[2],c=0;for(int x:a[u])if(x!=v)o[c++]=x;rep(o[0],u,o[1]);rep(o[1],u,o[0]);return{o[0],o[1]};}
 void ins(int u,int v,int x,int y){rep(x,y,u);rep(y,x,u);a[u]={v,x,y};}
 u64 dfs(int v,int p,vector<array<int,2>>&e,vector<u64>&h)const{ if(v<n&&p>=0){e.push_back({p,v});h.push_back(hs[v]);return hs[v];}
   u64 s=0;for(int x:a[v])if(x>=0&&x!=p)s^=dfs(x,v,e,h); if(p>=0){e.push_back({p,v});h.push_back(s);}return s;}
 string str(int v,int p)const{if(v<n&&p>=0)return to_string(v);string s="(";bool f1=true;if(v<n)return "(0, "+str(a[v][0],v)+")";for(int x:a[v])if(x!=p){if(!f1)s+=", ";s+=str(x,v);f1=false;}return s+")";}
};
int parse(const string&s,size_t&p,Tree&t,int&nx){while(s[p]==' '||s[p]==',')p++;if(s[p]=='('){p++;int u=nx++;int x=parse(s,p,t,nx),y=parse(s,p,t,nx);while(s[p]!=')')p++;p++;t.a[u]={x,y,-1};for(int c:{x,y}){if(c<n)t.a[c][0]=u;else t.a[c][2]=u;}return u;}int v=0;while(isdigit(s[p]))v=v*10+s[p++]-'0';return v;}
Tree fromstr(const string&s){Tree t;size_t p=0;int nx=n;while(s[p]!=','){p++;}p++;int u=parse(s,p,t,nx);t.a[0][0]=u;t.a[u][2]=0;return t;}
Tree randt(){Tree t;vector<int>p(n-1);iota(p.begin(),p.end(),1);shuffle(p.begin(),p.end(),rng);t.a[0][0]=p[0];t.a[p[0]][0]=0;vector<array<int,2>>e{{0,p[0]}};
 for(int i=1;i<n-1;i++){int u=n+i-1,j=R(e.size());auto[x,y]=e[j];t.a[p[i]][0]=u;t.ins(u,p[i],x,y);e[j]={x,u};e.push_back({u,y});e.push_back({u,p[i]});}return t;}
void sizes(const Tree&t,vector<array<int,3>>&sz){ // sz[u][i]= leaves beyond nbr i
 sz.assign(2*n-2,{0,0,0}); function<int(int,int)> d=[&](int v,int p)->int{ if(v<n)return 1;int s=0;for(int i=0;i<3;i++)if(t.a[v][i]!=p){sz[v][i]=d(t.a[v][i],v);s+=sz[v][i];}sz[v][t.slot(v,p)]=n-s;return s;}; d(t.a[0][0],0);}
void lam(const Tree&t,vector<double>&L){vector<array<int,3>>sz;sizes(t,sz);L.assign(n*n,0);
 struct S{int v,p;double x;};vector<S>st; for(int i=0;i<n;i++){st.clear();st.push_back({t.a[i][0],i,1});while(!st.empty()){auto s=st.back();st.pop_back();if(s.v<n){L[i*n+s.v]=s.x;continue;}
  int q=t.slot(s.v,s.p),x=(q+1)%3,y=(q+2)%3;st.push_back({t.a[s.v][x],s.v,s.x*f[sz[s.v][y]]});st.push_back({t.a[s.v][y],s.v,s.x*f[sz[s.v][x]]});}}}
void what(const Tree&t,vector<double>&W){vector<array<int,3>>sz;sizes(t,sz);W.assign(n*n,0);
 static vector<float> br,bi;br.resize((2*n)*Mh);bi.resize((2*n)*Mh);
 function<void(int,int,int,int)> go=[&](int i,int v,int p,int dep){float*r=&br[dep*Mh],*m=&bi[dep*Mh]; if(v<n){if(v>i){double s=0;for(int q=0;q<Mh;q++)s+=r[q]*pre[q]-m[q]*pim[q];W[i*n+v]=W[v*n+i]=s;}return;}
  int q=t.slot(v,p);for(int w=1;w<=2;w++){int x=(q+w)%3,y=(q+3-w)%3;float*g=gre[sz[v][y]].data(),*h=gim[sz[v][y]].data(),*R2=&br[(dep+1)*Mh],*I2=&bi[(dep+1)*Mh];
   for(int c=0;c<Mh;c++){R2[c]=r[c]*g[c]-m[c]*h[c];I2[c]=r[c]*h[c]+m[c]*g[c];}go(i,t.a[v][x],v,dep+1);}};
 for(int i=0;i<n;i++){for(int c=0;c<Mh;c++){br[c]=1;bi[c]=0;}go(i,t.a[i][0],i,0);}}
void setup(){
 double lo=1e-6,hi=5;for(int i=0;i<80;i++){double z=(lo+hi)/2,s=sqrt(1+8*z);((s-1)/(2*s)*n<k?lo:hi)=z;}double z0=lo;
 M=int(9*sqrt(2*n/27.))+10;Mh=M/2+1;f.resize(n+1);for(int m=1;m<=n;m++)f[m]=2/3.+pow(-.5,m)/3;
 gre.assign(n+1,vector<float>(Mh));gim=gre;pre.resize(Mh);pim.resize(Mh);double nm=0;
 for(int q=0;q<Mh;q++){cd z=polar(z0,2*M_PI*q/M),s=sqrt(1.+8.*z),r=(1.+s)/2.,p=1./r,Q=0;for(int m=1;m<=n;m++){cd g=p+Q;gre[m][q]=g.real();gim[m][q]=g.imag();cd a=p;p=(p+Q)/r;Q=2.*z*a/r;}
  cd l=double(n-2)*log(r)-double(k)*log(z/z0);if(q==0)nm=l.real();cd w=exp(l-nm)*(1.-z)*(q==0||2*q==M?1.:2.);pre[q]=w.real();pim[q]=w.imag();}
}
