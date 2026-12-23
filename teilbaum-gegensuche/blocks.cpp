// K on block pairs, fast version for many cherries: sizes mostly 2, U = side of an edge of T (blocks), a = 0 or smallest a.
// value / sum |weight * (s-t)| * (n+2a), annealed over T, S, U, sizes.   usage: blocks b seconds seed amode nmin nmax   (environment ONE=1: U is one block)
//   amode 0: a = 0 only, 1: any smallest a with n+2a = 3k+3 or 3k+4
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

int amode,nmin,nmax;bool one=getenv("ONE");
int parse(const string&s,size_t&p,Ut&t,int&nx){while(s[p]==' '||s[p]==',')p++;if(s[p]=='('){p++;int u=nx++;int x=parse(s,p,t,nx),y=parse(s,p,t,nx);while(s[p]!=')')p++;p++;t.a[u]={x,y,-1};for(int c:{x,y}){if(c<b)t.a[c][0]=u;else t.a[c][2]=u;}return u;}int v=0;while(isdigit(s[p]))v=v*10+s[p++]-'0';return v;}
Ut fromstr(const string&s){Ut t;size_t p=0;int nx=b;while(s[p]!=',')p++;p++;int u=parse(s,p,t,nx);t.a[0][0]=u;t.a[u][2]=0;return t;}
struct St{Ut T,S;vector<int>d;int U,k,a;};
vector<double> tab;vector<int>td;int tk=-1,ta=-1;
void table(const vector<int>&d,int k,int a){if(d==td&&k==tk&&a==ta)return;td=d;tk=k;ta=a;int n=0;for(int x:d)n+=x;
 double lo=1e-7,hi=50;for(int i=0;i<60;i++){double z=sqrt(lo*hi),q=sqrt(1+8*z);(n*(q-1)/(2*q)+a*2*z/(1+2*z)-k<0?lo:hi)=z;}double z0=lo;int M=min(n+a+2*b+8,int(10*sqrt(k+1.))+24),Mh=M/2+1;
 vector<cd>z(Mh),w(Mh);vector<vector<cd>>P(b,vector<cd>(Mh)),Q=P;double nm=0;map<int,int>first;
 for(int q=0;q<Mh;q++){z[q]=polar(z0,2*M_PI*q/M);cd s=sqrt(1.+8.*z[q]),r=(1.+s)/2.;cd l=double(n)*log(r)+double(a)*log(1.+2.*z[q])-double(k)*log(z[q]/z0);if(!q)nm=l.real();w[q]=exp(l-nm)*(q==0||2*q==M?1.:2.);
  int mx=*max_element(d.begin(),d.end());vector<cd>p(mx+1),g(mx+1);p[1]=1./r;for(int m=2;m<=mx;m++){p[m]=(p[m-1]+g[m-1])/r;g[m]=2.*z[q]*p[m-1]/r;}for(int i=0;i<b;i++){P[i][q]=p[d[i]];Q[i][q]=g[d[i]];}}
 tab.assign((1<<b)*(b+1),0);map<vector<int>,vector<double>>memo;
 for(int pat=0;pat<1<<b;pat++){vector<int>key;bool z0f=false;for(int i=0;i<b;i++){if((pat>>i&1)&&d[i]==1)z0f=true;key.push_back(d[i]*2+(pat>>i&1));}if(z0f)continue;sort(key.begin(),key.end());auto&r=memo[key];
  if(r.empty()){vector<cd>x=w;for(int i=0;i<b;i++)for(int q=0;q<Mh;q++)x[q]*=(pat>>i&1)?Q[i][q]:P[i][q];for(int j=0;j<=b;j++){double t=0;for(int q=0;q<Mh;q++){t+=x[q].real();x[q]*=z[q];}r.push_back(j<=k?t/M:0);}}
  copy(r.begin(),r.end(),tab.begin()+pat*(b+1));}}
vector<int> patOf;
// weight per message vector after randomising U: cw[m]
void weights(const St&s,vector<float>&cw,vector<int8_t>&LT){table(s.d,s.k,s.a);len(s.T,LT);cw.resize(N3);vector<double>c(N3);for(int m=0;m<N3;m++)c[m]=tab[patOf[m]*(b+1)+LT[m]];
 int p3=1;for(int i=0;i<b;i++,p3*=3)if(s.U>>i&1){double u0=1/3.+2/3.*pow(-.5,s.d[i]),u1=(1-u0)/2;for(int m=0;m<N3;m++)if(m/p3%3==0){double t=c[m]+c[m+p3]+c[m+2*p3];c[m]=c[m+2*p3]=t*u1;c[m+p3]=t*u0;}}
 double t=0;for(double x:c)t+=x;for(int m=0;m<N3;m++)cw[m]=c[m]/t;}
double A,B;
double score(const vector<float>&cw,const vector<int8_t>&LT,const vector<int8_t>&LS,double n2,const St&t){static vector<float>D;D.resize(N3);for(int m=0;m<N3;m++)D[m]=LS[m]-LT[m];
 // average s-t over the random blocks; the average is stored in the slice "message + of all U blocks"; cw already holds pi_C w times P(message of U)
 int p3=1;for(int i=0;i<b;i++,p3*=3)if(t.U>>i&1){float u0=1/3.+2/3.*pow(-.5,t.d[i]),u1=(1-u0)/2;for(int o=0;o<N3;o+=3*p3)for(int m=o;m<o+p3;m++){float x=u1*(D[m]+D[m+2*p3])+u0*D[m+p3];D[m]=D[m+p3]=D[m+2*p3]=x;}}
 double AA=0,BB=0;int st=N3>=729?729:N3;for(int s=0;s<N3;s+=st){float a=0,bb=0;for(int m=s;m<s+st;m++){a+=cw[m]*D[m];bb+=cw[m]*fabsf(D[m]);}AA+=a;BB+=bb;}A=AA;B=BB;return BB<1e-4||fabs(AA)<1e-5*BB?9:AA/BB*n2;}
bool ok(St&s){int n=0,nu=0;for(int i=0;i<b;i++){n+=s.d[i];if(s.U>>i&1)nu+=s.d[i];}if(n<nmin||n>nmax||n-nu<2)return false;if(amode==0){s.k=(n-3)/3;s.a=0;}else{if(3*s.k+3<n)return false;s.a=(3*s.k+3-n+1)/2;}if(one&&(s.U&(s.U-1)))return false;return s.k>=1;}
int main(int ac,char**v){b=atoi(v[1]);double sec=atof(v[2]);rng.seed(atoi(v[3]));amode=atoi(v[4]);nmin=atoi(v[5]);nmax=atoi(v[6]);
 N3=1;for(int i=0;i<b;i++)N3*=3;dig.assign(b,vector<int8_t>(N3));patOf.assign(N3,0);for(int m=0;m<N3;m++)for(int i=0,x=m;i<b;i++,x/=3){dig[i][m]=1-x%3;if(x%3==1)patOf[m]|=1<<i;}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double gb=99;St G;long ev=0,neg=0;double gA=0;
 while(el()<sec){St s;s.T=rnd();s.d.assign(b,2);vector<array<int,2>>e,e2;s.T.edges(e);auto[u,q]=e[R(e.size())];s.U=s.T.mask(q,u);int i0=R(b);if(one||R(2)){s.U=1<<i0;}
  int n=2*b;while(n>nmax){int i=R(b);if(s.d[i]==2){s.d[i]=1;n--;}}while(n<nmin||(amode==0&&n%3)||(R(2)&&n<nmax)){s.d[i0]++;n++;}s.S=s.T;for(int r=1+R(3);r--;)spr(s.S);s.k=(n-3)/3+1+(R(2)?0:R(20));if(ac>7){s.T=fromstr(v[7]);s.S=fromstr(v[8]);stringstream f(v[9]);for(int&x:s.d)f>>x;s.U=atoi(v[10]);s.k=atoi(v[11]);n=0;for(int x:s.d)n+=x;}if(!ok(s))continue;
  vector<float>cw,cw2;vector<int8_t>LT,LT2,LS,LS2;weights(s,cw,LT);len(s.S,LS);double n2=n+2*s.a,cur=score(cw,LT,LS,n2,s);double Tm=ac>12?atof(v[12]):.3;int idle=0;if(ac>7&&ev==0){double Kv=A,Kb=B;St f=s;f.U=0;vector<float>c0;vector<int8_t>l0;weights(f,c0,l0);score(c0,l0,LS,n2,f);printf("start: score %.4f  K/lead %.4f (n=%d k=%d a=%d)\n",cur,Kv/A,n,s.k,s.a);if(sec<1)return 0;}
  while(idle<1500&&el()<sec){St t=s;bool cT=false,cS=false;int m=R(60);
   if(m<30){cS=spr(t.S);if(!cS)continue;}
   else if(m<50){t.T.edges(e);auto[u1,v1]=e[R(e.size())];if(u1<b)continue;int mk=t.T.mask(v1,u1);t.S.edges(e2);int u2=-1,v2=-1;for(auto[x,y]:e2)if(x>=b&&t.S.mask(y,x)==mk){u2=x;v2=y;}if(u2<0)continue;auto p1=t.T.prune(u1,v1),p2=t.S.prune(u2,v2);
     int full=((1<<b)-1)^mk;auto rem=[&](const Ut&X,pair<int,int>p,vector<array<int,3>>&o){function<void(int,int)>go=[&](int x,int pp){int k1=X.mask(x,pp);o.push_back({pp,x,min(k1,full^k1)});if(x>=b)for(int y:X.a[x])if(y!=pp)go(y,x);};go(p.first,p.second);if(p.second>=b)for(int y:X.a[p.second])if(y!=p.first)go(y,p.second);};
     vector<array<int,3>>o1,o2;rem(t.T,p1,o1);rem(t.S,p2,o2);auto f=o1[R(o1.size())];int g=-1;for(size_t i=0;i<o2.size();i++)if(o2[i][2]==f[2])g=i;if(g<0)continue;t.T.ins(u1,v1,f[0],f[1]);t.S.ins(u2,v2,o2[g][0],o2[g][1]);cT=cS=true;}
   else if(m<53){cT=spr(t.T);if(!cT)continue;}
   else if(m<57){t.T.edges(e);auto[u2,q2]=e[R(e.size())];t.U=t.T.mask(q2,u2);cT=true;}
   else if(m<59){int i=R(b),j=R(b);int x=1+R(3);if(R(2)&&i!=j&&t.d[j]>x){t.d[i]+=x;t.d[j]-=x;}else t.d[i]=max(1,t.d[i]+(R(2)?1:-1)*(1+R(3)));cT=true;}
   else{if(amode==0)continue;t.k+=R(9)-4;cT=true;}
   if(cT){t.T.edges(e);bool f=false;for(auto[x,y]:e)if(t.T.mask(y,x)==t.U)f=true;if(!f)continue;}
   if(!ok(t))continue;if(cT)weights(t,cw2,LT2);if(cS)len(t.S,LS2);int nn=0;for(int x:t.d)nn+=x;double x=score(cT?cw2:cw,cT?LT2:LT,cS?LS2:LS,nn+2*t.a,t);ev++;if(x<-1e-4)neg++;Tm*=.9985;
   if(x<cur||U01()<exp((cur-x)/Tm)){if(x<cur-1e-5)idle=0;else idle++;s=t;cur=x;if(cT){cw.swap(cw2);LT.swap(LT2);}if(cS)LS.swap(LS2);}else idle++;if(x<gb){gb=x;G=t;gA=A;}}
 }
 int n=0;string sz,us;for(int i=0;i<b;i++){n+=G.d[i];sz+=to_string(G.d[i])+" ";if(G.U>>i&1)us+=to_string(i)+" ";}
 printf("b=%d evals=%ld negative=%ld best=%.4f (value/weight %.3g) n=%d k=%d a=%d sizes %s| U= %s| T=%s S=%s\n",b,ev,neg,gb,gA,n,G.k,G.a,sz.c_str(),us.c_str(),G.T.all().c_str(),G.S.all().c_str());}
