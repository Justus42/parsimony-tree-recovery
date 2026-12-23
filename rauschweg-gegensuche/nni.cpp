// exhaustive over all NNI pairs with n leaves at level k: min over r of F'(r)/(r F(1)).  usage: nni n k part parts [largest block [size limit of two of the other blocks]]
#include <bits/stdc++.h>
using namespace std; typedef complex<float> cf; typedef complex<double> cd;
int n,k,M,Mz; vector<cd> z,w,rho; vector<double> rs={.02,.15,.3,.45,.6,.75,.9,1.}; const int R=8;
const int mt[3][3]={{0,0,1},{0,1,2},{1,2,2}};
struct B{vector<cd> v,d;string s;}; // [9][R][Mz]
vector<vector<B>> sh; inline int ix(int m,int q,int r,int c){return ((m*3+q)*R+r)*Mz+c;}
B merge(const B&A,const B&C){B P;P.v.assign(9*R*Mz,0);P.d=P.v;P.s="("+A.s+","+C.s+")";
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int a2=0;a2<3;a2++)for(int b2=0;b2<3;b2++){int m=mt[a][b],m2=mt[a2][b2];bool u=abs(a-b)==2;
  for(int r=0;r<R;r++)for(int c=0;c<Mz;c++){cd f=u?z[c]:cd(1);int i=ix(a,a2,r,c),j=ix(b,b2,r,c),o=ix(m,m2,r,c);P.v[o]+=f*A.v[i]*C.v[j];P.d[o]+=f*(A.d[i]*C.v[j]+A.v[i]*C.d[j]);}}return P;}
int L(int p,int q,int u,int v){int m=mt[p][q],o=mt[u][v];return (abs(p-q)==2)+(abs(u-v)==2)+(abs(m-o)==2);}
int main(int ac,char**av){n=atoi(av[1]);k=atoi(av[2]);int part=atoi(av[3]),parts=atoi(av[4]);int maxd=ac>5?atoi(av[5]):n-3;int SM=ac>6?atoi(av[6]):0;
 double lo=1e-6,hi=5;for(int i=0;i<80;i++){double x=(lo+hi)/2,s=sqrt(1+8*x);((s-1)/(2*s)*n<k?lo:hi)=x;}
 M=n+1<22?n+1:22;Mz=M/2+1;double nm=0;for(int q=0;q<Mz;q++){z.push_back(polar(lo,2*M_PI*q/M));rho.push_back((1.+sqrt(1.+8.*z[q]))/2.);cd l=double(n)*log(rho[q])-double(k)*log(z[q]/lo);if(!q)nm=l.real();w.push_back(exp(l-nm)*(q==0||2*q==M?1.:2.));}
 sh.resize(n);B lf;lf.v.assign(9*R*Mz,0);lf.d=lf.v;lf.s="1";for(int a:{0,2})for(int b:{0,2})for(int r=0;r<R;r++)for(int c=0;c<Mz;c++){lf.v[ix(a,b,r,c)]=(a==b?1+rs[r]:1-rs[r])/2/rho[c];lf.d[ix(a,b,r,c)]=(a==b?.5:-.5)/rho[c];}
 sh[1].push_back(lf);for(int m=2;m<=maxd;m++){for(int a=1;2*a<=m;a++)for(size_t i=0;i<sh[a].size();i++)for(size_t j=(2*a==m?i:0);j<sh[m-a].size();j++)sh[m].push_back(merge(sh[a][i],sh[m-a][j]));}
 double best=1e9;string bs;long cnt=0,neg=0,tr=0,negF=0;double minR=0;
 for(int d=maxd;d>=(n+3)/4;d--)for(int a=1;a<=d;a++)for(int b=1;b<=d;b++){int c=n-d-a-b;if(c<b||c>d)continue; if(SM&&(a>SM||b>SM))continue; // symmetry b<->c swaps T,S so handle both
  for(auto&A:sh[a])for(auto&Bb:sh[b])for(auto&C:sh[c]){if(tr++%parts!=part)continue;
   for(int sw=0;sw<(b==c&&Bb.s==C.s?1:2);sw++){const B&b1=sw?C:Bb,&c1=sw?Bb:C;
   // X[m][a'][b'] = side(a,b)
   static vector<cd> X,Xd,G,Gd;X.assign(27*R*Mz,0);Xd=X;G.assign(9*R*Mz,0);Gd=G;
   for(int p=0;p<3;p++)for(int q=0;q<3;q++)for(int p2=0;p2<3;p2++)for(int q2=0;q2<3;q2++){bool u=abs(p-q)==2;int o=((mt[p][q]*3+p2)*3+q2)*R*Mz;
     for(int i=0;i<R*Mz;i++){cd f=u?z[i%Mz]:cd(1);cd x=A.v[(p*3+p2)*R*Mz+i],y=b1.v[(q*3+q2)*R*Mz+i];X[o+i]+=f*x*y;Xd[o+i]+=f*(A.d[(p*3+p2)*R*Mz+i]*y+x*b1.d[(q*3+q2)*R*Mz+i]);}}
   for(int p2=0;p2<3;p2++)for(int q2=0;q2<3;q2++)for(int u2=0;u2<3;u2++){int D[3];bool any=false;for(int v2=0;v2<3;v2++){D[v2]=L(p2,u2,q2,v2)-L(p2,q2,u2,v2);any|=D[v2]!=0;}if(!any)continue;
    // H[m]= X[m][p2][q2]; combine with c message u and d message v
    for(int m=0;m<3;m++)for(int u=0;u<3;u++)for(int v=0;v<3;v++){int o=mt[u][v];int e=(abs(u-v)==2)+(abs(m-o)==2);
      int x0=((m*3+p2)*3+q2)*R*Mz,c0=(u*3+u2)*R*Mz;
      static cd t[8*16],td[8*16];for(int i=0;i<R*Mz;i++){cd f=w[i%Mz];if(e>0)f*=z[i%Mz];if(e>1)f*=z[i%Mz];t[i]=f*X[x0+i]*c1.v[c0+i];td[i]=f*(Xd[x0+i]*c1.v[c0+i]+X[x0+i]*c1.d[c0+i]);}
      for(int v2=0;v2<3;v2++)if(D[v2]){double s=D[v2];int g=(v*3+v2)*R*Mz;for(int i=0;i<R*Mz;i++){G[g+i]+=s*t[i];Gd[g+i]+=s*td[i];}}}}
   for(auto&Dd:sh[d]){double F1=0,mn=1e9;int mr=0;for(int r=0;r<R;r++){double f=0,fd=0;for(int g=0;g<9;g++)for(int c2=0;c2<Mz;c2++){int i=(g*R+r)*Mz+c2;f+=G[i].real()*Dd.v[i].real()-G[i].imag()*Dd.v[i].imag();fd+=G[i].real()*Dd.d[i].real()-G[i].imag()*Dd.d[i].imag()+Gd[i].real()*Dd.v[i].real()-Gd[i].imag()*Dd.v[i].imag();}
      if(r==R-1)F1=f;fd/=rs[r];if(fd<mn){mn=fd;mr=r;}}
     cnt++;if(F1<=0)negF++;mn/=F1;if(mn<-1e-9)neg++;if(mn<best){best=mn;minR=rs[mr];bs=A.s+" | "+b1.s+" | "+c1.s+" | "+Dd.s;}}
  }}}
 printf("n=%d k=%d part %d/%d NNI pairs %ld  F(1)<=0: %ld  F'<0 somewhere: %ld  min F'/(r F(1)) = %.4f at r=%.2f  %s\n",n,k,part,parts,cnt,negF,neg,best,minR,bs.c_str());}
