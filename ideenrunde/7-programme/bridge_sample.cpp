// Bridge ratio at fixed k/n for LARGE tree pairs without any common block structure, by exact sampling (Monte Carlo, not exact):
// x is drawn from the tilted two-colour distribution resp. the tilted distribution of characters without homoplasy on T, then l(x,S) is computed.
//   bridge_sample slots cladesize samples seed      value = (E_z[w]/E_y[w]) / same for the neighbour pair (2,2,2,inf), mean +- standard error
#define NOMAIN
#include "bridge_limit.cpp"
struct T2{int n;vector<pair<int,int>> c;int root;}; // leaves 0..n-1, inner nodes in bottom-up order
static T2 expand(const Tr&t,int m){T2 r;r.n=t.b*m;vector<int> id(t.b+t.c.size());for(int i=0;i<t.b;i++){int x=i*m;for(int j=1;j<m;j++){r.c.push_back({x,i*m+j});x=r.n+r.c.size()-1;}id[i]=x;}for(size_t i=0;i<t.c.size();i++){r.c.push_back({id[t.c[i].first],id[t.c[i].second]});id[t.b+i]=r.n+r.c.size()-1;}r.root=r.n+r.c.size()-1;return r;}
struct Sam{const T2&t;ld z,y;vector<array<double,3>> p;vector<array<double,2>> q; Sam(const T2&T,ld Z_,ld Y_):t(T),z(Z_),y(Y_){int N=t.n+t.c.size();p.resize(N);q.resize(N);for(int i=0;i<t.n;i++){p[i]={.5,.5,0};q[i]={.5,.5};}
    for(size_t i=0;i<t.c.size();i++){auto&a=p[t.c[i].first];auto&b=p[t.c[i].second];auto&r=p[t.n+i];r={a[0]*b[0]+a[0]*b[2]+a[2]*b[0],a[1]*b[1]+a[1]*b[2]+a[2]*b[1],a[2]*b[2]+(double)z*(a[0]*b[1]+a[1]*b[0])};double s=r[0]+r[1]+r[2];for(double&v:r)v/=s;}
    // convex: scale so that a leaf has weights (y,y); keep products consistent by carrying the scale in log-free form
    vector<double> sc(N,1);for(int i=0;i<t.n;i++)q[i]={(double)y,(double)y};for(size_t i=0;i<t.c.size();i++){auto&a=q[t.c[i].first];auto&b=q[t.c[i].second];auto&r=q[t.n+i];double oo=a[1]*b[1]/(double)y;r={a[0]*b[0]+oo,a[0]*b[1]+a[1]*b[0]+oo};}}};
// q can overflow for large n, so ratios O/N are used instead
struct Con{const T2&t;double y;vector<double> h; Con(const T2&T,double Y_):t(T),y(Y_){h.assign(t.n+t.c.size(),1);for(size_t i=0;i<t.c.size();i++){double a=h[t.c[i].first],b=h[t.c[i].second];h[t.n+i]=(a+b+a*b/y)/(1+a*b/y);}}
  int draw(vector<int>&x,G&g){uniform_real_distribution<double> U(0,1);int N=t.n+t.c.size(),nc=0;vector<int> s(N,-1);for(int v=N-1;v>=t.n;v--){int l=t.c[v-t.n].first,r=t.c[v-t.n].second;double a=h[l],b=h[r],oo=a*b/y;if(s[v]<0){if(U(g)*(1+oo)<oo)s[l]=s[r]=nc++;}else{double u=U(g)*(a+b+oo);if(u<a)s[l]=s[v];else if(u<a+b)s[r]=s[v];else s[l]=s[r]=s[v];}}
    for(int i=0;i<t.n;i++)x[i]=s[i]<0?nc++:s[i];return nc;}};
static int fitchMany(const T2&t,const vector<int>&x){vector<vector<int>> s(t.n+t.c.size());int k=0;for(int i=0;i<t.n;i++)s[i]={x[i]};for(size_t i=0;i<t.c.size();i++){auto&a=s[t.c[i].first];auto&b=s[t.c[i].second];auto&r=s[t.n+i];set_intersection(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r));if(r.empty()){k++;set_union(a.begin(),a.end(),b.begin(),b.end(),back_inserter(r));}vector<int>().swap(a);vector<int>().swap(b);}return k;}
static int fitch2(const T2&t,const vector<int>&x){static thread_local vector<char> s;s.resize(t.n+t.c.size());int k=0;for(int i=0;i<t.n;i++)s[i]=x[i];for(size_t i=0;i<t.c.size();i++){int a=s[t.c[i].first],b=s[t.c[i].second];if(a&b)s[t.n+i]=a&b;else{s[t.n+i]=a|b;k++;}}return k;}
static void draw2(const T2&t,const vector<array<double,3>>&p,double z,vector<int>&x,G&g){uniform_real_distribution<double> U(0,1);int N=t.n+t.c.size();vector<char> s(N);auto pick=[&](const array<double,3>&q){double u=U(g)*(q[0]+q[1]+q[2]);return u<q[0]?1:u<q[0]+q[1]?2:3;};s[N-1]=pick(p[N-1]);
  for(int v=N-1;v>=t.n;v--){int l=t.c[v-t.n].first,r=t.c[v-t.n].second;auto&a=p[l];auto&b=p[r];int o=s[v];if(o<3){double u=U(g)*(a[o-1]*b[o-1]+a[o-1]*b[2]+a[2]*b[o-1]);if(u<a[o-1]*b[o-1])s[l]=s[r]=o;else if(u<a[o-1]*(b[o-1]+b[2])){s[l]=o;s[r]=3;}else{s[l]=3;s[r]=o;}}else{double e=a[2]*b[2],f=z*a[0]*b[1],h=z*a[1]*b[0],u=U(g)*(e+f+h);if(u<e)s[l]=s[r]=3;else if(u<e+f){s[l]=1;s[r]=2;}else{s[l]=2;s[r]=1;}}}
  for(int i=0;i<t.n;i++)x[i]=s[i];}
static Tr cat(const vector<int>&o){Tr t;t.b=o.size();int x=o[0];for(size_t i=1;i<o.size();i++){t.c.push_back({x,o[i]});x=t.b+i-1;}return t;}
static Tr bal(const vector<int>&o){Tr t;t.b=o.size();function<int(int,int)> f=[&](int a,int b)->int{if(b-a==1)return o[a];int m=(a+b)/2,l=f(a,m),r=f(m,b);t.c.push_back({l,r});return t.b+t.c.size()-1;};f(0,t.b);return t;}
int main(int c,char**v){init();nni(false);int b=atoi(v[1]),m=atoi(v[2]),M=atoi(v[3]);G g0(atoi(v[4]));vector<int> id(b);iota(id.begin(),id.end(),0);
  auto win=[&](int w){auto o=id;for(int i=0;i<b;i+=w)shuffle(o.begin()+i,o.begin()+min(b,i+w),g0);return o;};auto rev=id;reverse(rev.begin(),rev.end());auto half=id;rotate(half.begin(),half.begin()+b/2,half.end());vector<int> il;for(int i=0;i<b/2;i++){il.push_back(i);il.push_back(b-1-i);}
  vector<int> il2;for(int i=0;i<b/2;i++){il2.push_back(i);il2.push_back(i+b/2);}
  vector<tuple<string,Tr,Tr>> P={{"identical (control, must be 0/0)",cat(id),cat(id)},{"chain, random chain",cat(id),cat(win(b))},{"chain, shuffled in windows of 8",cat(id),cat(win(8))},{"chain, windows of 20",cat(id),cat(win(20))},{"chain, windows of 60",cat(id),cat(win(60))},{"chain, ends interleaved",cat(id),cat(il)},{"chain, halves interleaved",cat(id),cat(il2)},{"chain, balanced same order",cat(id),bal(id)},{"balanced, chain same order",bal(id),cat(id)},{"balanced, balanced random",bal(id),bal(win(b))},{"balanced, chain random",bal(id),cat(win(b))},{"random, random",rnd(b,g0),rnd(b,g0)},{"chain, random",cat(id),rnd(b,g0)}};
  if(c>5)P.push_back({"given",parse(v[5]),parse(v[6])});
  printf("n=%d, k/n = .02 .06 .10 .18 .22 .30; two-colour w/n, homoplasy-free w/n in brackets\n",b*m);
  for(auto&[nm,A,B]:P){T2 t=expand(A,m),s=expand(B,m);printf("%-34s",nm.c_str());for(int k:{0,1,2,4,5,7}){Sam sa(t,ZT[k],YT[k]);Con co(t,YT[k]);double w1=0,w2=0,q1=0,q2=0;
      #pragma omp parallel reduction(+:w1,w2,q1,q2)
      {G g(1000*k+omp_get_thread_num()+atoi(v[4])*77);vector<int> x(t.n);
        #pragma omp for
        for(int i=0;i<M;i++){draw2(t,sa.p,ZT[k],x,g);double d=fitch2(s,x)-fitch2(t,x);w1+=d;q1+=d*d;int nc=co.draw(x,g);d=fitchMany(s,x)-(nc-1);w2+=d;q2+=d*d;}}
      w1/=M;w2/=M;double e1=sqrt((q1/M-w1*w1)/M),e2=sqrt((q2/M-w2*w2)/M),r=w1/w2/(double)NN[k];printf(" | %.4f +-%.4f (%.4f, %.4f)",r,fabs(r)*(e1/fabs(w1)+e2/fabs(w2)),w1/t.n,w2/t.n);}puts("");fflush(stdout);}}
