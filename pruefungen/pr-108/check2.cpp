// Exact verification on the full cube with one- and two-leaf deletions. Labels in the file only select weights; every weight is >= 0 and
// multiplies an inequality that is true for real trees. Variables: z[x][j]=[s(x)>=j], mu[i][x'][j]=[min over leaf i >= j], nu = min over two leaves.
#include "tree.hpp"
typedef __int128 LL;int bad(const char*s){puts(s);exit(1);}
int main(int c,char**v){string p=v[1];ifstream f(v[2],ios::binary);auto rd=[&](auto&a){f.read((char*)a.data(),a.size()*sizeof(a[0]));if(!f)bad("bad file");};
 vector<ll>h(7);rd(h);const int n=h[0],k=h[1],K=h[2];const ll m=h[3],ne=h[4],nf=h[5],nq=h[6];const int N=1<<n,H=N/2,Q=N/4,W=K+1;const ll S=1ll<<44;
 if(count(p.begin(),p.end(),'l')!=n||count(p.begin(),p.end(),'+')!=n-1||K!=n/2)bad("header");int np=n*(n-1)/2;
 vector<ll>L0(K),eta(1),L1(n*K),L2(nf?np*K:0);rd(L0);rd(eta);rd(L1);rd(L2);vector<int>o(N),el((ll)n*H),fl(nf?(ll)np*Q:0);rd(o);rd(el);rd(fl);
 vector<int>q(4*nq);vector<ll>wq(nq),wm(m*(K-1));rd(q);rd(wq);rd(wm);vector<int>ee(2*ne);vector<ll>P(2*ne*K),QQ(2*ne*K),R(ne*K);rd(ee);rd(P);rd(QQ);rd(R);
 vector<int>fe(4*nf);vector<ll>p2(4*nf*K),q2(4*nf*K),r2(2*nf*K);if(nf){rd(fe);rd(p2);rd(q2);rd(r2);}if(f.peek()!=EOF)bad("tail");
 ll mx=0;for(auto*a:{&eta,&wq,&wm,&P,&QQ,&R,&p2,&q2,&r2})for(ll x:*a){if(x<0)bad("negative");mx=max(mx,x);}for(auto*a:{&L0,&L1,&L2})for(ll x:*a)mx=max(mx,llabs(x));
 auto t=lens(p,n);auto cum=[&](int a){string s="ll+";for(int i=2;i<a;i++)s+="l+";auto u=lens(s,a);vector<ll>M(K+2);for(u8 x:u)for(int j=0;j<=min<int>(x,K+1);j++)M[j]++;return M;};
 vector<ll>M0(K+2),M1=cum(n-1),M2=cum(n-2);for(u8 x:t)for(int j=0;j<=x;j++)M0[j]++;if(M0!=cum(n))bad("Steel");
 vector<LL>r((ll)N*W),g((ll)n*H*W);LL B=0;ll Nk=0,t2=0;
 for(int x=0;x<N;x++){Nk+=t[x]==k;t2+=t[x]*t[x];for(int j=1;j<=K;j++)r[(ll)x*W+j]=(t[x]==k?S:0)-L0[j-1]+eta[0]*t[x];}
 B-=(LL)k*Nk*S;B+=(LL)eta[0]*(2-t2);for(int j=1;j<=K;j++)B+=(LL)L0[j-1]*M0[j];
 unordered_map<ll,ll>MQ;auto key=[&](ll a,ll b,ll c,ll d){if(a>b)swap(a,b);if(c>d)swap(c,d);return ((a*m+b)*m+c)*m+d;};for(ll i=0;i<nq;i++)MQ[key(q[4*i],q[4*i+1],q[4*i+2],q[4*i+3])]=wq[i];
 for(int i=0;i<n;i++)for(int l=0;l<i;l++){int I=1<<i,L=1<<l;for(int x=0;x<N;x++)if(!(x&(I|L))){auto it=MQ.find(key(o[x],o[x|I|L],o[x|I],o[x|L]));if(it==MQ.end()||!it->second)continue;ll w=it->second;
  for(int j=1;j<=K;j++){r[(ll)x*W+j]+=w;r[(ll)(x|I|L)*W+j]+=w;r[(ll)(x|I)*W+j]-=w;r[(ll)(x|L)*W+j]-=w;}}}
 for(int x=0;x<N;x++)for(int j=1;j<K;j++){ll w=wm[o[x]*(ll)(K-1)+j-1];r[(ll)x*W+j]-=w;r[(ll)x*W+j+1]+=w;}
 auto ins=[](int b,int i){return ((b>>i)<<(i+1))|(b&((1<<i)-1));};auto rem=[](int x,int i){return ((x>>(i+1))<<i)|(x&((1<<i)-1));};
 for(int i=0;i<n;i++){for(int j=1;j<=K;j++)B+=(LL)L1[i*K+j-1]*M1[j];
  for(int b=0;b<H;b++){ll e=el[(ll)i*H+b];if(e<0||e>=ne)bad("label");LL*G=&g[((ll)i*H+b)*W];int x=ins(b,i),xs[2]={x,x|1<<i};for(int j=1;j<=K;j++)G[j]-=L1[i*K+j-1];
   for(int a:xs){int s=ee[2*e]==o[a]?0:ee[2*e+1]==o[a]?1:-1;if(s<0)continue;for(int j=1;j<=K;j++){ll w=P[(2*e+s)*K+j-1];r[(ll)a*W+j]-=w;G[j]+=w;if(j<K){w=QQ[(2*e+s)*K+j-1];G[j]-=w;r[(ll)a*W+j+1]+=w;}}}   // z_a>=mu ; mu_j>=z_a,j+1
   for(int j=1;j<=K;j++){ll w=R[e*K+j-1];B-=w;G[j]-=w;for(int a:xs)r[(ll)a*W+j]+=w;}}}                                                   // mu - z - z' >= -1
 if(nf){int pr=0;for(int l=0;l<n;l++)for(int i=l+1;i<n;i++,pr++){for(int j=1;j<=K;j++)B+=(LL)L2[pr*K+j-1]*M2[j];
  for(int b=0;b<Q;b++){ll F=fl[(ll)pr*Q+b];if(F<0||F>=nf)bad("label");int x=ins(ins(b,l),i);ll E[4]={(ll)i*H+rem(x,i),(ll)i*H+rem(x|1<<l,i),(ll)l*H+rem(x,l),(ll)l*H+rem(x|1<<i,l)};LL U[32]={0};for(int j=1;j<=K;j++)U[j]=-L2[pr*K+j-1];
   for(ll y:E){int s=-1;for(int d=0;d<4;d++)if(fe[4*F+d]==el[y]){s=d;break;}if(s<0)continue;for(int j=1;j<=K;j++){ll w=p2[(4*F+s)*K+j-1];g[y*W+j]-=w;U[j]+=w;if(j<K){w=q2[(4*F+s)*K+j-1];U[j]-=w;g[y*W+j+1]+=w;}}}
   for(int d=0;d<2;d++){int a=el[E[2*d]],e=el[E[2*d+1]];/* which of the two stored opposite pairs has these labels */bool m0=(a==fe[4*F]&&e==fe[4*F+1])||(e==fe[4*F]&&a==fe[4*F+1]),m1=(a==fe[4*F+2]&&e==fe[4*F+3])||(e==fe[4*F+2]&&a==fe[4*F+3]);
    for(int j=1;j<=K;j++){ll w=m0&&m1?(r2[2*F*K+j-1]+r2[(2*F+1)*K+j-1])/2:m0?r2[2*F*K+j-1]:m1?r2[(2*F+1)*K+j-1]:0;B-=w;U[j]-=w;g[E[2*d]*W+j]+=w;g[E[2*d+1]*W+j]+=w;}}
   for(int j=1;j<=K;j++)B+=min<LL>(0,U[j]);}}}
 for(ll e=0;e<(ll)n*H;e++)for(int j=1;j<=K;j++)B+=min<LL>(0,g[e*W+j]);
 if(c>3){ifstream e(v[3],ios::binary|ios::ate);ll z=(ll)e.tellg()/16;e.seekg(0);vector<ll>a(z),w(z);e.read((char*)a.data(),8*z);e.read((char*)w.data(),8*z);unordered_map<ll,ll>M;for(ll i=0;i<z;i++){if(w[i]<0)bad("negative");M[a[i]]=w[i];}
  for(ll q=0;q<1ll<<(2*n-2);q++){int b0=0,b1=0;for(int i=0;i<n-1;i++){b0|=(q>>2*i&1)<<i;b1|=(q>>(2*i+1)&1)<<i;}int A=(N-1)&~(b0|b1),X=b0&~b1,C=b1&~b0,D=b0&b1;if(!X||!C||!D)continue;
   ll y[7]={o[A],o[X],o[C],o[D],o[A|X],o[A|C],o[A|D]};sort(y,y+4);sort(y+4,y+7);ll K7=0;for(ll d:y)K7=K7*m+d;auto it=M.find(K7);if(it==M.end())continue;for(int j=1;j<=K;j++){for(int d:{A,X,C,D})r[(ll)d*W+j]+=it->second;for(int d:{A|X,A|C,A|D})r[(ll)d*W+j]-=it->second;}}}
 for(int x=1;x<H;x++)for(int j=1;j<=K;j++){r[(ll)x*W+j]+=r[(ll)(N-1-x)*W+j];r[(ll)(N-1-x)*W+j]=0;}   // s(x)=s(complement)
 for(int x=1;x<H;x++){int pc=__builtin_popcount(x),u=min(pc,n-pc);B+=r[(ll)x*W+1];for(int j=2;j<=u;j++)B+=min<LL>(0,r[(ll)x*W+j]);}
 printf("exact bound %.6f %s\n",(double)B/(double)S,B>0?"BEATS all S":"no");}
