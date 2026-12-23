// K for a single NNI, U hidden inside one of the four blocks (or equal to it).
// T = ((d1,d2),(d3,X)), S = ((d1,d3),(d2,X)); X = path: U (size u) with sibling clades s_1..s_m on the way up.
// ratio = K value / full lead (U visible).  usage: nni n k a seconds seed [largest u]   seconds = 0: every single NNI, no search
#include <bits/stdc++.h>
using namespace std; typedef complex<double> cd; mt19937_64 rng;int R(int m){return rng()%m;}double U01(){return (rng()>>11)*0x1p-53;}
int n,k,a,M,Mh;vector<cd> z,w;vector<vector<cd>> P,Q; const int mt[3][3]={{0,0,1},{0,1,2},{1,2,2}};
double p0(int m){return 1/3.+2/3.*pow(-.5,m);}
int L(int p,int q,int u,int v){int m=mt[p][q],o=mt[u][v];return (abs(p-q)==2)+(abs(u-v)==2)+(abs(m-o)==2);}
struct C{int d[3];int u;vector<int>s;int tot()const{int t=u+d[0]+d[1]+d[2];for(int x:s)t+=x;return t;}};
int DW[3][3][3][3],LT[3][3][3][3];
double val(const C&c,double*full=0){ // state X[m][m'] : z-vector
 vector<array<cd,9>> X(Mh);double u0=p0(c.u);
 for(int q=0;q<Mh;q++)for(int m=0;m<3;m++)for(int m2=0;m2<3;m2++)X[q][m*3+m2]=(m==1?Q[c.u][q]:P[c.u][q])*(m2==1?u0:(1-u0)/2);
 int xs=c.u;
 for(int s:c.s){xs+=s;for(int q=0;q<Mh;q++){array<cd,9>Y{};for(int g=0;g<3;g++){cd b=g==1?Q[s][q]:P[s][q];for(int m=0;m<3;m++){cd f=b*(abs(m-g)==2?z[q]:cd(1));for(int m2=0;m2<3;m2++)Y[mt[m][g]*3+mt[m2][g]]+=f*X[q][m*3+m2];}}X[q]=Y;}}
 double A=0,F=0;
 for(int q=0;q<Mh;q++){cd zz[4]={w[q],w[q]*z[q],w[q]*z[q]*z[q],w[q]*z[q]*z[q]*z[q]};cd sA=0,sF=0;
  for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int l=0;l<3;l++){cd b=(i==1?Q:P)[c.d[0]][q]*(j==1?Q:P)[c.d[1]][q]*(l==1?Q:P)[c.d[2]][q];cd t=0,f=0;
   for(int m=0;m<3;m++){cd h=0;for(int m2=0;m2<3;m2++)if(DW[i][j][l][m2])h+=X[q][m*3+m2]*(double)DW[i][j][l][m2];t+=zz[LT[i][j][l][m]]*h;if(full&&DW[i][j][l][m])f+=zz[LT[i][j][l][m]]*(double)DW[i][j][l][m]*(m==1?Q:P)[xs][q];}
   sA+=b*t;sF+=b*f;}
  A+=sA.real();F+=sF.real();}
 if(full)*full=F;return A;}
int main(int ac,char**v){n=atoi(v[1]);k=atoi(v[2]);a=atoi(v[3]);double sec=atof(v[4]);rng.seed(atoi(v[5]));int maxu=ac>6?atoi(v[6]):n;
 for(int i=0;i<3;i++)for(int j=0;j<3;j++)for(int l=0;l<3;l++)for(int m=0;m<3;m++){LT[i][j][l][m]=L(i,j,l,m);DW[i][j][l][m]=L(i,l,j,m)-L(i,j,l,m);}
 double lo=1e-7,hi=50;for(int i=0;i<60;i++){double x=sqrt(lo*hi),q=sqrt(1+8*x);((n*(q-1)/(2*q)+a*2*x/(1+2*x)-k<0)?lo:hi)=x;}double z0=lo;
 M=min(n+a+16,int(10*sqrt(k+1.))+24);Mh=M/2+1;z.resize(Mh);w.resize(Mh);P.assign(n+1,vector<cd>(Mh));Q=P;double nm=0;
 for(int q=0;q<Mh;q++){z[q]=polar(z0,2*M_PI*q/M);cd s=sqrt(1.+8.*z[q]),r=(1.+s)/2.;cd l=double(n)*log(r)+double(a)*log(1.+2.*z[q])-double(k)*log(z[q]/z0);if(!q)nm=l.real();w[q]=exp(l-nm)*(q==0||2*q==M?1.:2.);
  cd p=1./r,qq=0;for(int m=1;m<=n;m++){P[m][q]=p;Q[m][q]=qq;cd t=p;p=(p+qq)/r;qq=2.*z[q]*t/r;}}
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double best=9;C B;long ev=0;
 auto score=[&](const C&c){double f;double x=val(c,&f);ev++;return x/f;};
 if(sec<=0){long tot=0,neg=0,led=0;double mn=9;C c;function<void(int)>go=[&](int r){if(r==0){double f,x=val(c,&f);tot++;if(f<=0)led++;x/=f;if(x<-1e-9)neg++;if(x<best){best=x;B=c;}return;}for(int s=1;s<=r;s++){c.s.push_back(s);go(r-s);c.s.pop_back();}};
  for(int u=1;u<=n-3&&u<=maxu;u++)for(int i=1;i<n;i++)for(int j=1;i+j<n;j++)for(int l=1;l<n;l++){int r=n-u-i-j-l;if(r<0)break;c.u=u;c.d[0]=i;c.d[1]=j;c.d[2]=l;c.s.clear();go(r);}
  printf("all single NNI: %ld cases, K<0: %ld, lead<=0: %ld; ",tot,neg,led);}
 while(el()<sec){C c;c.d[0]=c.d[1]=c.d[2]=2;c.u=1+R(min(maxu,max(1,n-7)));int r=n-6-c.u;if(r<0)continue;while(r>0){int x=min(r,1+R(4));c.s.push_back(x);r-=x;}
  double cur=score(c),T=.1;int idle=0;while(idle<600&&el()<sec){C t=c;int m=R(5);auto slots=[&](C&t){vector<int*>o{&t.d[0],&t.d[1],&t.d[2],&t.u};for(int&x:t.s)o.push_back(&x);return o;};
   if(m<3){auto o=slots(t);int i=R(o.size()),j=R(o.size());int q=1+R(R(3)?2:8);if(i==j||*o[i]<=q)continue;*o[i]-=q;*o[j]+=q;}
   else if(m==3&&!t.s.empty()){int i=R(t.s.size());int x=t.s[i];t.s.erase(t.s.begin()+i);auto o=slots(t);*o[R(o.size())]+=x;}
   else{auto o=slots(t);int*i=o[R(o.size())];if(*i<2)continue;int x=1+R(*i-1);*i-=x;t.s.insert(t.s.begin()+R(t.s.size()+1),x);}
   if(t.u>maxu)continue;double x=score(t);T*=.998;if(x<cur||U01()<exp((cur-x)/T)){if(x<cur-1e-9)idle=0;else idle++;c=t;cur=x;}else idle++;if(x<best){best=x;B=t;}}}
 string s;for(int x:B.s)s+=" "+to_string(x);printf("n=%d k=%d a=%d best K/lead=%.6f evals=%ld  d=%d,%d,%d u=%d path:%s\n",n,k,a,best,ev,B.d[0],B.d[1],B.d[2],B.u,s.c_str());}
