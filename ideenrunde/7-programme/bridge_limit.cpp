// Bridge ratio D_{k,2}/C_k (divided by the same ratio of the best neighbour pair) for r -> infinity copies, by exponential tilting:
//   bulk(kappa), kappa = k/n < 1/3 fixed:  (E_z[w]/E_y[w]) of the pair / the same of the neighbour pair,
//   edge (n = 3k+3):  bulk(1/3) * omega / (2/9).      Long double, no truncation; r = 2^levels copies on a balanced skeleton.
//   bridge_limit one "A" "B" sizes|1 levels...      bridge_limit climb seconds seed b levels sizes(0/1)
#define main limit_main  // compile with -DFEW for only two values of kappa (faster), -DNOMAIN to use this file as a header
#include "limit.cpp"
#undef main
struct D2{ld p[9],q[9];}; struct DC{ld p[3],q[3];};
static ld Z,Y,Lz,Ly; // tilts and growth per leaf
#ifdef FEW
static const int NK=3; static ld KAP[NK]={.18L,.22L,1/3.L};
#else
static const int NK=9; static ld KAP[NK]={.02L,.06L,.1L,.14L,.18L,.22L,.26L,.3L,1/3.L};
#endif
static ld ZT[NK],YT[NK];
static ld kz(ld z){ld r=sqrtl(1+8*z),l=(1+r)/2;return z*2/r/l;} static ld ky(ld y){ld r=sqrtl(1+4*y),l=(1+r)/2;return 2*y/r/l;}
static ld solve(ld(*f)(ld),ld k){ld a=0,b=1e6;for(int i=0;i<200;i++){ld m=(a+b)/2;(f(m)<k?a:b)=m;}return (a+b)/2;}
static D2 j2(const D2&x,const D2&y,ld z){D2 r;memset(&r,0,sizeof r);for(int i=0;i<9;i++)if(x.p[i]>0)for(int j=0;j<9;j++)if(y.p[j]>0){int a=i/3+1,b=i%3+1,c=j/3+1,d=j%3+1,t=!(a&c),s=!(b&d),k=3*((t?a|c:a&c)-1)+(s?b|d:b&d)-1;ld f=t?z:1;r.p[k]+=f*x.p[i]*y.p[j];r.q[k]+=f*(x.q[i]*y.p[j]+x.p[i]*y.q[j]+(s-t)*x.p[i]*y.p[j]);}return r;}
static DC jc(const DC&x,const DC&u,ld y){DC r;memset(&r,0,sizeof r);for(int i=0;i<3;i++)for(int j=0;j<3;j++){ld P=x.p[i]*u.p[j],Q=x.q[i]*u.p[j]+x.p[i]*u.q[j];if(!i||!j){r.p[i+j]+=P;r.q[i+j]+=Q;}else{int c=!(i==1&&j==1),k=(i==2&&j==2)?2:1;P/=y;Q=Q/y+c*P;r.p[0]+=P;r.q[0]+=Q;r.p[k]+=P;r.q[k]+=Q;}}return r;}
template<class X> static ld norm(X&x){ld s=0;for(ld v:x.p)s+=v;for(ld&v:x.p)v/=s;for(ld&v:x.q)v/=s;return s;}
static const int MX=400; static D2 c2[NK][MX+1]; static DC cc_[NK][MX+1];
static void init(){for(int k=0;k<NK;k++){ZT[k]=k==NK-1?1:solve(kz,KAP[k]);YT[k]=solve(ky,KAP[k]);ld z=ZT[k],y=YT[k];D2 a;memset(&a,0,sizeof a);a.p[0]=a.p[4]=1;DC b;memset(&b,0,sizeof b);b.p[0]=b.p[1]=y;c2[k][1]=a;cc_[k][1]=b;for(int m=2;m<=MX;m++){c2[k][m]=j2(c2[k][m-1],a,z);cc_[k][m]=jc(cc_[k][m-1],b,y);if(m>20){norm(c2[k][m]);norm(cc_[k][m]);}}}}
struct Pre{vector<array<int,6>> two; vector<vector<int>> part;}; 
static void local2(const Tr&A,const Tr&B,const vector<int>&sz,D2*o2,DC*oc){ int b=A.b,x[32],w[64];for(int k=0;k<NK;k++){memset(&o2[k],0,sizeof(D2));memset(&oc[k],0,sizeof(DC));}
  int N=1;for(int i=0;i<b;i++)N*=3;for(int q=0;q<N;q++){int y=q;bool ok=1;for(int i=0;i<b;i++){x[i]=y%3+1;y/=3;if(x[i]==3&&sz[i]==1)ok=0;}if(!ok)continue;int t,s,a=fit(A,x,w,t),c=fit(B,x,w,s),e=3*(a-1)+c-1;for(int k=0;k<NK;k++){ld f=powl(ZT[k],t);for(int i=0;i<b;i++)f*=c2[k][sz[i]].p[4*(x[i]-1)];o2[k].p[e]+=f;o2[k].q[e]+=(s-t)*f;}}
  vector<int> c(b),n(b);function<void(int,int)> g=[&](int i,int q){if(i==b){fill(n.begin(),n.end(),0);for(int u:c)n[u]++;for(int u=0;u<b;u++)x[u]=1<<c[u];int t,s,a=fit(A,x,w,t);if(t!=q-1)return;int e=fit(B,x,w,s);
      for(int k=0;k<NK;k++){ld base=powl(YT[k],-(b-q));for(int u=0;u<b;u++)base*=cc_[k][sz[u]].p[n[c[u]]>1];oc[k].p[0]+=base;oc[k].q[0]+=(s-t)*base;
        for(int o=0;o<q;o++)if(a>>o&1){ld f=base;if(n[o]==1){int u=0;while(c[u]!=o)u++;f*=cc_[k][sz[u]].p[1]/cc_[k][sz[u]].p[0];}int st=(e>>o&1)?1:2;oc[k].p[st]+=f;oc[k].q[st]+=(s-t)*f;}}return;}
    for(c[i]=0;c[i]<=q;c[i]++)g(i+1,max(q,c[i]+1));};g(0,0);}
// value[k] = E_z[w]/E_y[w]; at z = 1 the numerator is replaced by Var(w) = -d/dlog z of ... (two-colour variance from limit.cpp)
static void vals(const Tr&A,const Tr&B,const vector<int>&sz,int L,ld*v,ld&om){D2 a[NK];DC c[NK];local2(A,B,sz,a,c);S z=whole(A,B,sz,0,L);om=omega(z);
  for(int k=0;k<NK;k++){for(int i=0;i<L;i++){a[k]=j2(a[k],a[k],ZT[k]);norm(a[k]);c[k]=jc(c[k],c[k],YT[k]);norm(c[k]);}ld w=0,p=0;for(int i=0;i<9;i++){p+=a[k].p[i];w+=a[k].q[i];}ld e=k==NK-1?varw(z)*z.n:w/p;v[k]=c[k].p[0]>0&&c[k].q[0]>0?e/(c[k].q[0]/c[k].p[0]):9e9;}}
static ld NN[NK];
static void nni(bool pr){Tr A=fromList(4,{{0,1},{2,3},{4,5}}),B=fromList(4,{{0,2},{1,3},{4,5}});for(ld&x:NN)x=9e9;vector<int> bst[NK];for(int a:{1,2,3,4,5,8,MX})for(int b:{1,2,3,4,5,8,MX})for(int c:{1,2,3,4,5,8,MX})if(a<=b&&b<=c){vector<int> s={a,b,c,MX};ld v[NK],o;vals(A,B,s,0,v,o);for(int k=0;k<NK;k++)if(v[k]<NN[k]){NN[k]=v[k];bst[k]=s;}}if(pr)for(int k=0;k<NK;k++)printf("neighbour at k/n=%.3Lf: %.5Lf sizes %s\n",KAP[k],NN[k],ds(bst[k]).c_str());}
static ld all(const Tr&A,const Tr&B,const vector<int>&sz,int L,ld*v,ld&om,int*wh=nullptr){vals(A,B,sz,L,v,om);ld m=9e9;for(int k=0;k<NK;k++){if(v[k]<1e9)v[k]/=NN[k];if(k==NK-1)v[k]*=om/(2.L/9);if(v[k]<m){m=v[k];if(wh)*wh=k;}}return m;}
#ifndef NOMAIN
int main(int c,char**v){init();string m=v[1];nni(m=="one");ld x[NK],om;
  if(m=="one"){Tr A=parse(v[2]),B=parse(v[3]);string s=v[4];vector<int> sz(A.b,1);if(s!="1"){sz.clear();stringstream ss(s);string t;while(getline(ss,t,','))sz.push_back(stoi(t));}for(int i=5;i<c;i++){all(A,B,sz,atoi(v[i]),x,om);printf("levels %s:",v[i]);for(int k=0;k<NK;k++)printf(" %.4Lf",x[k]);printf("   (last = edge) omega %.4Lf\n",om);}return 0;}
  double secs=atof(v[2]);int seed=atoi(v[3]),b=atoi(v[4]),L=atoi(v[5]),mode=atoi(v[6]);ld gb=9e9,gx[NK],go=0;string gs;long cnt=0;
  #pragma omp parallel
  {G g(seed*1000+omp_get_thread_num());auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};ld y[NK],o;
   while(el()<secs){Tr A=rnd(b,g,g()%2),B=rnd(b,g,g()%2);vector<int> sz(b,1);if(mode)for(int&q:sz)q=1+g()%4;ld s=all(A,B,sz,L,y,o),T=.05;int st=0;
    while(st<300&&el()<secs){Tr A2=A,B2=B;auto z=sz;int h=g()%4,i=g()%b,j=g()%b;if(h==0&&i!=j)A2=regraft(A,i,j);else if(h==1&&i!=j)B2=regraft(B,i,j);else if(h==2){for(auto&e:B2.c)for(int*q:{&e.first,&e.second}){if(*q==i)*q=j;else if(*q==j)*q=i;}}else if(mode){z[i]=g()%5?max(1,z[i]+(g()%2?1:-1)):(g()%4?1+g()%12:20+g()%200);}else if(i!=j){B2=regraft(B,i,j);int k=g()%b;if(k!=i)A2=regraft(A,i,k);}
      ld q=all(A2,B2,z,L,y,o);
      #pragma omp atomic
      cnt++;
      if(q<s||exp((double)((s-q)/T))>(g()>>11)*0x1p-53){if(q<s-1e-9)st=0;else st++;A=A2;B=B2;sz=z;s=q;}else st++;T=max((ld)1e-4,T*.99L);
      if(q<gb)
      #pragma omp critical
      if(q<gb){gb=q;gs=str(A2)+" "+str(B2)+" "+ds(z);memcpy(gx,y,sizeof gx);go=o;}}}}
  printf("bridge limit climb b=%d levels=%d evals=%ld smallest %.5Lf  %s |",b,L,cnt,gb,gs.c_str());for(ld q:gx)printf(" %.4Lf",q);printf(" omega %.4Lf\n",go);}
#endif
