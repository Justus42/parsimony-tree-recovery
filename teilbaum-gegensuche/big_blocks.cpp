// Search for a violation of K among pairs T, S that are built from b common blocks (sizes 1..big).
// U = union of blocks forming one side of an edge of T is randomised, C is the rest.
// value = sum over x of pi_C w(x) W(x), w = [z^k](1+2z)^a z^t ; reported: value / sum |pi_C w * pi_C W|.
// usage: big_blocks b seconds seed slack maxsize [mode [nmin]]   slack s: n + 2a = 3k + 3 + s or s+1 (s = -1, -2 outside the range = control)
// mode bits 1: a = 0 only; 2: |U| <= 4; 4: |C| <= 16; 8: |U| >= n/4 and |C| >= n/4. Environment CH: mostly cherries
#include <bits/stdc++.h>
using namespace std; typedef complex<double> cd; typedef unsigned long long u64;
mt19937_64 rng; int R(int m){return rng()%m;} double U01(){return (rng()>>11)*0x1p-53;}
int b,N3; 
struct Tr{vector<array<int,2>> c;}; // rooted at block 0: nested; node ids: 0..b-1 leaves, b.. internal ; root child top = last; b-2 internal nodes
struct Ut{ vector<array<int,3>> a; Ut():a(2*b-2,{-1,-1,-1}){} int sl(int u,int v)const{for(int i=0;i<3;i++)if(a[u][i]==v)return i;return -1;} void rep(int u,int o,int w){a[u][sl(u,o)]=w;}
 pair<int,int> prune(int u,int v){int o[2],c=0;for(int x:a[u])if(x!=v)o[c++]=x;rep(o[0],u,o[1]);rep(o[1],u,o[0]);return{o[0],o[1]};}
 void ins(int u,int v,int x,int y){rep(x,y,u);rep(y,x,u);a[u]={v,x,y};}
 int mask(int v,int p)const{if(v<b)return 1<<v;int m=0;for(int x:a[v])if(x!=p)m|=mask(x,v);return m;}
 void edges(vector<array<int,2>>&e)const{e.clear();for(int u=0;u<2*b-2;u++)for(int x:a[u])if(x>=0)e.push_back({u,x});}
 string str(int v,int p,const vector<int>*sz=0)const{if(v<b)return to_string(v);string s="(";bool f=true;for(int x:a[v])if(x!=p){if(!f)s+=", ";s+=str(x,v);f=false;}return s+")";}
 string all()const{return "(0, "+str(a[0][0],0)+")";}
};
Ut rnd(){Ut t;t.a[0][0]=1;t.a[1][0]=0;vector<array<int,2>>e{{0,1}};for(int i=2;i<b;i++){int u=b+i-2;auto[x,y]=e[R(e.size())];t.a[i][0]=u;t.ins(u,i,x,y);t.edges(e);vector<array<int,2>>g;for(auto q:e)if(q[0]<q[1])g.push_back(q);e=g;}return t;}
bool spr(Ut&t){vector<array<int,2>>e;t.edges(e);auto[u,v]=e[R(e.size())];if(u<b)return false;auto pq=t.prune(u,v);vector<array<int,2>>g;function<void(int,int)>go=[&](int x,int p){g.push_back({p,x});if(x>=b)for(int y:t.a[x])if(y!=p)go(y,x);};
 go(pq.first,pq.second);if(pq.second>=b)for(int y:t.a[pq.second])if(y!=pq.first)go(y,pq.second);auto[x,y]=g[R(g.size())];t.ins(u,v,x,y);return true;}
vector<vector<int8_t>> dig; // dig[i][m] in {1,0,-1}
void len(const Ut&t,vector<int8_t>&L){function<void(int,int,vector<int8_t>&,vector<int8_t>&)>rec=[&](int v,int p,vector<int8_t>&m,vector<int8_t>&l){if(v<b){m=dig[v];l.assign(N3,0);return;}int q=t.sl(v,p);vector<int8_t>m2,l2;rec(t.a[v][(q+1)%3],v,m,l);rec(t.a[v][(q+2)%3],v,m2,l2);
  for(int i=0;i<N3;i++){int8_t s=m[i]+m2[i];l[i]+=l2[i]+(m[i]*m2[i]==-1);m[i]=(s>0)-(s<0);}};
 vector<int8_t>m;rec(t.a[0][0],0,m,L);for(int i=0;i<N3;i++)L[i]+=(m[i]*dig[0][i]==-1);}
struct St{Ut T,S;vector<int>d;int U;int k,a;};
int slack,maxs,mode,minn=0;
double evalK(const St&s,bool verbose=false,double*val=0){
 int n=0;for(int x:s.d)n+=x;int k=s.k,a=s.a;
 // saddle
 double lo=1e-7,hi=50;for(int i=0;i<60;i++){double z=sqrt(lo*hi),q=sqrt(1+8*z);double g=n*(q-1)/(2*q)+a*2*z/(1+2*z)-k;(g<0?lo:hi)=z;}double z0=lo;
 double sg=sqrt(k+1.);int M=min(n+a+2*b+8,int(10*sg)+24),Mh=M/2+1;
 static vector<cd> z,P[16],Q[16];z.resize(Mh);vector<cd>w(Mh);double nm=0;
 vector<cd> rho(Mh),sq(Mh);for(int q=0;q<Mh;q++){z[q]=polar(z0,2*M_PI*q/M);sq[q]=sqrt(1.+8.*z[q]);rho[q]=(1.+sq[q])/2.;cd l=double(n)*log(rho[q])+double(a)*log(1.+2.*z[q])-double(k)*log(z[q]/z0);if(!q)nm=l.real();w[q]=exp(l-nm)*(q==0||2*q==M?1.:2.);}
 // p_m = (rho^m - sig^m)/sq, q_m = 2 z p_{m-1}; divided by rho^m
 vector<double> pr(b); // uniform prob of message 0
 for(int i=0;i<b;i++){int m=s.d[i];P[i].resize(Mh);Q[i].resize(Mh);for(int q=0;q<Mh;q++){cd r=(1.-rho[q])/rho[q];auto pw=[&](int e){return e==0?cd(1):(abs(r)<1e-300?cd(0):pow(r,e));};P[i][q]=(1.-pw(m))/sq[q];Q[i][q]=m==1?cd(0):2.*z[q]*(1.-pw(m-1))/sq[q]/rho[q];}
  pr[i]=1/3.+2/3.*pow(-.5,m);/* check: m=1:0 */}
 // table coef[pattern of zeros][j]
 static vector<double> tab;int NP=1<<b,J=b;tab.assign(NP*(J+1),0);vector<cd> cur(Mh);
 function<void(int,int,const vector<cd>&)>rec=[&](int i,int pat,const vector<cd>&c){if(i==b){vector<cd>x=c;for(int j=0;j<=J;j++){double t=0;for(int q=0;q<Mh;q++){t+=x[q].real();x[q]*=z[q];}tab[pat*(J+1)+j]=t/M;}return;}
   vector<cd>x(Mh);for(int q=0;q<Mh;q++)x[q]=c[q]*P[i][q];rec(i+1,pat,x);if(s.d[i]>1){for(int q=0;q<Mh;q++)x[q]=c[q]*Q[i][q];rec(i+1,pat|1<<i,x);}};
 rec(0,0,w);
 static vector<int8_t>LT,LS;len(s.T,LT);len(s.S,LS);
 static vector<double>c,W;c.assign(N3,0);W.assign(N3,0);
 for(int m=0;m<N3;m++){int key=0,pat=0,p3=1;double pu=1;for(int i=0,x=m;i<b;i++,x/=3,p3*=3){int g=x%3;if(g==1)pat|=1<<i;if(s.U>>i&1)pu*=g==1?pr[i]:(1-pr[i])/2;else key+=g*p3;}
   if(LT[m]<=k)c[key]+=tab[pat*(J+1)+LT[m]];W[key]+=pu*(LS[m]-LT[m]);}
 double A=0,B=0,mx=0;for(int m=0;m<N3;m++){A+=c[m]*W[m];B+=fabs(c[m]*W[m]);mx+=fabs(c[m]);}
 if(val)*val=A/mx;
 return B>1e-7*mx?A/B*(n+2*a):9;}
bool fix(St&s){int n=0;for(int x:s.d)n+=x;int nu=0;for(int i=0;i<b;i++)if(s.U>>i&1)nu+=s.d[i];int nc=n-nu;if(nc<2||nu<1||n<minn)return false;
 if((mode&2)&&nu>4)return false;if((mode&4)&&nc>16)return false;if((mode&8)&&(4*nu<n||4*nc<n))return false;
 // smallest a with n+2a>=3k+3+slack
 if(s.k<1)return false;int t=3*s.k+3+slack-n;s.a=t>0?(t+1)/2:0;if(slack<0&&n+2*s.a>=3*s.k+3)return false;if((mode&1)&&s.a>0)return false;return true;}
bool clade(const St&s){vector<array<int,2>>e;s.T.edges(e);for(auto[u,v]:e)if(s.T.mask(v,u)==s.U)return true;return false;}
int main(int c,char**v){b=atoi(v[1]);double sec=atof(v[2]);rng.seed(atoi(v[3]));slack=atoi(v[4]);maxs=atoi(v[5]);mode=c>6?atoi(v[6]):0;minn=c>7?atoi(v[7]):0;
 N3=1;for(int i=0;i<b;i++)N3*=3;dig.assign(b,vector<int8_t>(N3));for(int m=0;m<N3;m++)for(int i=0,x=m;i<b;i++,x/=3)dig[i][m]=1-x%3;
 vector<int> pal{1,1,1,2,2,2,3,3,4,4,5,6,7,8,12,20,50,200,1000};while(pal.back()>maxs)pal.pop_back();if(getenv("CH"))for(int i=0;i<25;i++)pal.push_back(2);
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 double gb=9;St G;long ev=0,neg=0;
 while(el()<sec){St s;s.T=rnd();s.S=s.T;s.d.resize(b);for(int&x:s.d)x=pal[R(pal.size())];vector<array<int,2>>e;s.T.edges(e);auto[u,q]=e[R(e.size())];s.U=s.T.mask(q,u);int r=1+R(4);if(R(3)==0)s.S=rnd();else while(r--)spr(s.S);
  int n=0;for(int x:s.d)n+=x;s.k=max(1,(n-3-slack)/3)+(R(2)?0:R(6));if(R(5)==0)s.k=1+R(max(1,n/3));if(!fix(s))continue;double cur=evalK(s);ev++;double Tm=.05;int idle=0;
  for(int it=0;it<1500&&idle<400&&el()<sec;it++){St t=s;int m=R(10);if(m<3)spr(t.S);else if(m<5){spr(t.T);if(R(2)){t.S=t.T;spr(t.S);}}else if(m<8){int i=R(b);int old=t.d[i];t.d[i]=R(2)?pal[R(pal.size())]:max(1,min(maxs,t.d[i]+R(5)-2));if(R(3)){int n1=0;for(int x:t.d)n1+=x;int n0=n1-t.d[i]+old;t.k+=(n1-(int)n0)/3;}}else if(m==8){t.T.edges(e);auto[u2,q2]=e[R(e.size())];t.U=t.T.mask(q2,u2);}else t.k+=R(7)-3;
   if(!clade(t)){t.T.edges(e);auto[u2,q2]=e[R(e.size())];t.U=t.T.mask(q2,u2);}
   if(!fix(t))continue;double x=evalK(t);ev++;if(x<-1e-7)neg++;Tm*=.995;if(x<cur||U01()<exp((cur-x)/Tm)){if(x<cur-1e-9)idle=0;else idle++;s=t;cur=x;}else idle++;if(x<gb){gb=x;G=t;}}
 }
 int n=0;string sz;for(int x:G.d){n+=x;sz+=to_string(x)+" ";}string us;for(int i=0;i<b;i++)if(G.U>>i&1)us+=to_string(i)+" ";double val;evalK(G,false,&val);
 printf("b=%d slack=%d mode=%d max=%d evals=%ld negative=%ld best=%.6g (value/weight %.3g) n=%d k=%d a=%d sizes %s| U= %s| T=%s S=%s\n",b,slack,mode,maxs,ev,neg,gb,val,n,G.k,G.a,sz.c_str(),us.c_str(),G.T.all().c_str(),G.S.all().c_str());}
