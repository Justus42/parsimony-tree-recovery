// Bridge ratio in the limit of many copies when the local change is nested: A[A[..]] against B[B[..]], innermost slots = clades of size m.
//   bridge_nested "A" "B" m depth
#define NOMAIN
#include "bridge_limit.cpp"
static D2 nest2(const Tr&A,const Tr&B,const D2&u,ld z){D2 r;memset(&r,0,sizeof r);int b=A.b,x[32],y[32],wk[64];
  function<void(int,ld,ld)> g=[&](int i,ld p,ld q){if(i==b){int t,s,a=fit(A,x,wk,t),c=fit(B,y,wk,s),e=3*(a-1)+c-1;ld f=powl(z,t);r.p[e]+=f*p;r.q[e]+=f*(q+(s-t)*p);return;}
    for(int k=0;k<9;k++)if(u.p[k]>0){x[i]=k/3+1;y[i]=k%3+1;g(i+1,p*u.p[k],q*u.p[k]+p*u.q[k]);}};g(0,1,0);norm(r);return r;}
static DC nestc(const Tr&A,const Tr&B,const DC&u,ld y){DC r;memset(&r,0,sizeof r);int b=A.b,w[64],x[32],xs[32];vector<int> c(b),n(b);
  // slot in a class of its own: state N (or open, if its colour leaves the cluster); slots sharing a colour are open, offered (1) or not (2) by S
  function<void(int,int)> g=[&](int i,int q){if(i==b){fill(n.begin(),n.end(),0);for(int v:c)n[v]++;for(int v=0;v<b;v++)x[v]=1<<c[v];int t,s,a=fit(A,x,w,t);if(t!=q-1)return;ld yy=powl(y,-(b-q));
      vector<int> sh;for(int v=0;v<b;v++)if(n[c[v]]>1)sh.push_back(v);
      for(int o=-1;o<q;o++){if(o>=0&&!(a>>o&1))continue;vector<int> op=sh;if(o>=0&&n[o]==1)for(int v=0;v<b;v++)if(c[v]==o)op.push_back(v);
        for(int m=0;m<(1<<op.size());m++){for(int v=0;v<b;v++)xs[v]=1<<c[v];ld p=yy,d=0;auto mul=[&](int st){d=d*u.p[st]+p*u.q[st];p*=u.p[st];};vector<char> is(b,0);
          for(size_t j=0;j<op.size();j++){is[op[j]]=1;bool off=m>>j&1;if(off)xs[op[j]]=1<<(b+op[j]);mul(off?2:1);}for(int v=0;v<b;v++)if(!is[v])mul(0);if(p==0&&d==0)continue;
          int e=fit(B,xs,w,s);int st=o<0?0:(e>>o&1)?1:2;r.p[st]+=p;r.q[st]+=d+(s-t)*p;}}return;}
    for(c[i]=0;c[i]<=q;c[i]++)g(i+1,max(q,c[i]+1));};g(0,0);norm(r);return r;}
int main(int c,char**v){init();nni(false);Tr A=parse(v[1]),B=parse(v[2]);int m=atoi(v[3]),L=atoi(v[4]);vector<int> ks={1,3,4,5,6};if(c>5)ks={4,5};
  vector<D2> a;vector<DC> d;for(int k:ks){a.push_back(c2[k][m]);d.push_back(cc_[k][m]);}
  printf("k/n:");for(int k:ks)printf(" %.2Lf",KAP[k]);puts("");
  for(int l=1;l<=L;l++){printf("depth %d:",l);
    #pragma omp parallel for schedule(dynamic)
    for(size_t i=0;i<2*ks.size();i++){int j=i/2;if(i&1)a[j]=nest2(A,B,a[j],ZT[ks[j]]);else d[j]=nestc(A,B,d[j],YT[ks[j]]);}
    for(size_t j=0;j<ks.size();j++){D2 x=a[j];DC y=d[j];for(int i=0;i<20;i++){x=j2(x,x,ZT[ks[j]]);norm(x);y=jc(y,y,YT[ks[j]]);norm(y);}ld w=0;for(ld q:x.q)w+=q;ld pp=0;for(ld q:x.p)pp+=q;printf(" %.4Lf",w/pp/(y.q[0]/y.p[0])/NN[ks[j]]);}puts("");fflush(stdout);}}
