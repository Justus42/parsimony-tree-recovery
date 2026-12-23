// Many copies in the limit: exact moments (long double) instead of full counts, so that r can be 2^20 and more.
// omega = mean position of the profile h minus (n-5)/3 = 17/18 + E[w^2 (t + w/3)]_centred / E[w^2],  w = s - t.
// omega > 0 is statement M.  For large n: BV and Fischer at the edge need omega >= 0, BV+ needs omega >= 1/9, a neighbour (2,2,2,m) has 2/9.
//   limit one "A" "B" sizes|1 kind levels        kind 0 balanced (r = 2^levels), 1 caterpillar (r = levels), 2 nested (A[A[..]] / B[B[..]])
//   limit climb seconds seed b kind levels sizes(0/1)
#include "blocks.h"
#include <omp.h>
// moments per state: 1, t, w, tw, ww, wwt, www  (t centred at `m`)
struct S{ld a[9][7]; ld m,n;}; 
static void addm(ld*r,const ld*x,const ld*y,ld c,ld d){ // t = tx+ty+c, w = wx+wy+d
  ld P=x[0]*y[0],T=x[1]*y[0]+x[0]*y[1],W=x[2]*y[0]+x[0]*y[2],TW=x[3]*y[0]+x[1]*y[2]+x[2]*y[1]+x[0]*y[3],WW=x[4]*y[0]+2*x[2]*y[2]+x[0]*y[4];
  ld WWT=x[5]*y[0]+x[4]*y[1]+2*x[3]*y[2]+2*x[2]*y[3]+x[1]*y[4]+x[0]*y[5],WWW=x[6]*y[0]+3*x[4]*y[2]+3*x[2]*y[4]+x[0]*y[6];
  // shift w by d
  if(d!=0){WWW+=3*d*WW+3*d*d*W+d*d*d*P;WWT+=2*d*TW+d*d*T;WW+=2*d*W+d*d*P;TW+=d*T;W+=d*P;}
  if(c!=0){WWT+=c*WW;TW+=c*W;T+=c*P;}
  r[0]+=P;r[1]+=T;r[2]+=W;r[3]+=TW;r[4]+=WW;r[5]+=WWT;r[6]+=WWW;}
static void centre(S&r){ld m=0;for(auto&x:r.a)m+=x[1];for(auto&x:r.a){x[1]-=m*x[0];x[3]-=m*x[2];x[5]-=m*x[4];}r.m+=m;}
static S join(const S&x,const S&y){S r;memset(&r,0,sizeof r);r.n=x.n+y.n;r.m=x.m+y.m;for(int i=0;i<9;i++)if(x.a[i][0]>0)for(int j=0;j<9;j++)if(y.a[j][0]>0){int a=i/3+1,b=i%3+1,c=j/3+1,d=j%3+1,t=!(a&c),s=!(b&d);addm(r.a[3*((t?a|c:a&c)-1)+(s?b|d:b&d)-1],x.a[i],y.a[j],t,s-t);}centre(r);return r;}
static const S& cl(int m){static thread_local vector<S> C;if(C.empty()){C.resize(2);memset(&C[1],0,sizeof(S));C[1].n=1;C[1].a[0][0]=C[1].a[4][0]=.5;}while((int)C.size()<=m)C.push_back(join(C.back(),C[1]));return C[m];}
static ld omega(const S&r){ld w=0,x=0;for(auto&a:r.a){w+=a[4];x+=a[5]+a[6]/3;}return w>1e-15?17.L/18+x/w:9e9;}
static ld varw(const S&r){ld w=0;for(auto&a:r.a)w+=a[4];return w/r.n;}
static S loc(const Tr&A,const Tr&B,const vector<const S*>&u){ // general: slots carry arbitrary messages (T state, S state)
  // for common clades only the diagonal states occur; nested blocks need all nine
  int b=A.b;S r;memset(&r,0,sizeof r);for(auto p:u){r.n+=p->n;r.m+=p->m;} int x[32],y[32],wk[64]; vector<array<ld,7>> st(b+1);st[0]={1,0,0,0,0,0,0};
  function<void(int)> g=[&](int i){if(i==b){int t,s,a=fit(A,x,wk,t),c=fit(B,y,wk,s);ld one[7]={1,0,0,0,0,0,0};addm(r.a[3*(a-1)+c-1],st[b].data(),one,t,s-t);return;}
    for(int k=0;k<9;k++)if(u[i]->a[k][0]>0){x[i]=k/3+1;y[i]=k%3+1;st[i+1].fill(0);addm(st[i+1].data(),st[i].data(),u[i]->a[k],0,0);g(i+1);}};g(0);centre(r);return r;}
static S whole(const Tr&A,const Tr&B,const vector<int>&sz,int kind,int L){vector<const S*> u;for(int s:sz)cl(s);for(int s:sz)u.push_back(&cl(s));S z=loc(A,B,u);if(kind==0){while(L--)z=join(z,z);return z;}if(kind==1){S y=z;for(int i=1;i<L;i++)y=join(y,z);return y;}
  for(int l=1;l<L;l++){S y=z;vector<const S*> v(A.b,&y);z=loc(A,B,v);}return z;}
static string ds(const vector<int>&s){string r;for(int x:s)r+=(r.empty()?"":",")+to_string(x);return r;}
int main(int c,char**v){string m=v[1];
  if(m=="one"){Tr A=parse(v[2]),B=parse(v[3]);string s=v[4];vector<int> sz(A.b,1);if(s!="1"){sz.clear();stringstream ss(s);string t;while(getline(ss,t,','))sz.push_back(stoi(t));}int kind=atoi(v[5]);
    for(int i=6;i<c;i++){S z=whole(A,B,sz,kind,atoi(v[i]));printf("levels %s n=%.0Lf omega %.6Lf  Var(w)/n %.6Lf\n",v[i],z.n,omega(z),varw(z));}return 0;}
  double secs=atof(v[2]);int seed=atoi(v[3]),b=atoi(v[4]),kind=atoi(v[5]),L=atoi(v[6]),mode=atoi(v[7]);ld gb=9e9;string gs;long cnt=0;
  #pragma omp parallel
  {G g(seed*1000+omp_get_thread_num());auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
   while(el()<secs){Tr A=rnd(b,g,g()%2),B=rnd(b,g,g()%2);vector<int> sz(b,1);if(mode)for(int&x:sz)x=1+g()%4;ld s=omega(whole(A,B,sz,kind,L)),T=.05;int st=0;
    while(st<400&&el()<secs){Tr A2=A,B2=B;auto z=sz;int h=g()%4,i=g()%b,j=g()%b;if(h==0&&i!=j)A2=regraft(A,i,j);else if(h==1&&i!=j)B2=regraft(B,i,j);else if(h==2){for(auto&e:B2.c)for(int*q:{&e.first,&e.second}){if(*q==i)*q=j;else if(*q==j)*q=i;}}else if(mode){z[i]=g()%5?max(1,z[i]+(g()%2?1:-1)):1+g()%12;}else if(i!=j){B2=regraft(B,i,j);int k=g()%b;if(k!=i)A2=regraft(A,i,k);}
      ld q=omega(whole(A2,B2,z,kind,L));
      #pragma omp atomic
      cnt++;
      if(q<s||exp((double)((s-q)/T))>(g()>>11)*0x1p-53){if(q<s-1e-9)st=0;else st++;A=A2;B=B2;sz=z;s=q;}else st++;T=max((ld)1e-4,T*.99L);
      if(q<gb)
      #pragma omp critical
      if(q<gb){gb=q;gs=str(A2)+" "+str(B2)+" "+ds(z);}}}}
  printf("limit climb b=%d kind=%d levels=%d sizes=%d evals=%ld smallest omega %.6Lf  %s\n",b,kind,L,mode,cnt,gb,gs.c_str()); return 0;}
