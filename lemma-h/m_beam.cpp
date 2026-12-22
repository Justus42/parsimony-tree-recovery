// Beam search for pairs (T, S) with a small excess H'(1)/H(1) - (n-5)/3. Floating point: a hint, not a proof.
// Gadgets: all pairs of rooted trees on 3..M common blocks with at most 4, 3, 2 leaves (3, 4, 5 blocks). Each round joins any two of the
// kept clusters (same join in T and S) and keeps the K best, measured against large partners (at least NM leaves in total).
// build: g++ -O3 -march=native -fopenmp -o m_beam m_beam.cpp      usage: ./m_beam M K rounds      e.g. ./m_beam 4 300 14 (10 s)
// {T|S} is a gadget, letters are blocks followed by their number of leaves, [A B] is a join.
#include <bits/stdc++.h>
using namespace std; typedef double D;
struct V{D v[7];}; struct C{V s[3][3]; int n; string nm; D sc;};
void addsh(V&r,const V&p,const V&q,int i,int k){
 D a[7]={p.v[0]*q.v[0],p.v[1]*q.v[0]+p.v[0]*q.v[1],p.v[2]*q.v[0]+2*p.v[1]*q.v[1]+p.v[0]*q.v[2],p.v[3]*q.v[0]+3*p.v[2]*q.v[1]+3*p.v[1]*q.v[2]+p.v[0]*q.v[3],
 p.v[4]*q.v[0]+p.v[0]*q.v[4],p.v[5]*q.v[0]+p.v[1]*q.v[4]+p.v[4]*q.v[1]+p.v[0]*q.v[5],p.v[6]*q.v[0]+2*p.v[5]*q.v[1]+p.v[4]*q.v[2]+p.v[2]*q.v[4]+2*p.v[1]*q.v[5]+p.v[0]*q.v[6]};
 D t2=a[4]+i*a[0],wt=a[5]+i*a[1],w2t=a[6]+i*a[2];
 r.v[0]+=a[0];r.v[1]+=a[1]+k*a[0];r.v[2]+=a[2]+2*k*a[1]+k*k*a[0];r.v[3]+=a[3]+3*k*a[2]+3*k*k*a[1]+k*k*k*a[0];r.v[4]+=t2;r.v[5]+=wt+k*t2;r.v[6]+=w2t+2*k*wt+k*k*t2;}
int NM=30;
int sg(int x){return (x>0)-(x<0);}
C join(const C&A,const C&B){C R;memset(R.s,0,sizeof R.s);R.n=A.n+B.n;
 for(int a=-1;a<2;a++)for(int b=-1;b<2;b++){const V&p=A.s[a+1][b+1];if(p.v[0]==0)continue;for(int c=-1;c<2;c++)for(int d=-1;d<2;d++){const V&q=B.s[c+1][d+1];if(q.v[0]==0)continue;int i=a*c<0,j=b*d<0;addsh(R.s[sg(a+c)+1][sg(b+d)+1],p,q,i,j-i);}}return R;}
D W2;D fin(const C&A,const C&B){C R=join(A,B);D w2=0,w3=0,w2t=0,p=0;for(auto&x:R.s)for(auto&y:x){w2+=y.v[2];w3+=y.v[3];w2t+=y.v[6];p+=y.v[0];}W2=w2;if(w2<1e-9)return 9;return (w2t+w3/3)/w2-.5+5/3.;}
C leaf(int d){C R;memset(R.s,0,sizeof R.s);R.n=d;R.nm=to_string(d);D e=pow(-.5,d),p=2/3.*(1-e);auto ad=[](int d){D e=pow(-.5,d);return d/3.*(1-2*e)/(1-e)-4/9.-d/3.;};
 D k0=d==1?0:1+ad(d-1)-1/3.;for(int u=-1;u<2;u++){D q=u?p/2:1-p,k=u?ad(d):k0;R.s[u+1][u+1].v[0]=q;R.s[u+1][u+1].v[4]=q*k;}return R;}
// base clusters with differing trees on m blocks: enumerate rooted trees
struct Q{int x;shared_ptr<Q>l,r;}; typedef shared_ptr<Q> P;
P mk(int x){auto q=make_shared<Q>();q->x=x;return q;} P mk(P a,P b){auto q=make_shared<Q>();q->x=-1;q->l=a;q->r=b;return q;}
vector<P> ins(P t,int x){vector<P>o={mk(t,mk(x))};if(t->x<0){for(auto&q:ins(t->l,x))o.push_back(mk(q,t->r));for(auto&q:ins(t->r,x))o.push_back(mk(t->l,q));}return o;}
vector<P> all(int m){vector<P>c={mk(0)};for(int i=1;i<m;i++){vector<P>d;for(auto&t:c)for(auto&q:ins(t,i))d.push_back(q);c=d;}return c;}
pair<int,int> ev(P t,const int*u){if(t->x>=0)return{u[t->x],0};auto a=ev(t->l,u),b=ev(t->r,u);return{sg(a.first+b.first),a.second+b.second+(a.first*b.first<0)};}
string nm(P t,const vector<int>&z){if(t->x>=0)return string(1,'a'+t->x)+to_string(z[t->x]);return "("+nm(t->l,z)+nm(t->r,z)+")";}
C base(P T,P S,vector<int>&z,vector<C>&lf){int m=z.size();C R;memset(R.s,0,sizeof R.s);R.n=0;for(int x:z)R.n+=x;R.nm="{"+nm(T,z)+"|"+nm(S,z)+"}";int N=pow(3,m)+.5;
 for(int s=0;s<N;s++){int u[8],q=s;D p=1,k=0;for(int i=0;i<m;i++){u[i]=q%3-1;q/=3;auto&y=lf[z[i]].s[u[i]+1][u[i]+1];p*=y.v[0];if(y.v[0]>0)k+=y.v[4]/y.v[0];}if(p==0)continue;auto a=ev(T,u),b=ev(S,u);D w=b.second-a.second,t=k+a.second;auto&y=R.s[a.first+1][b.first+1];D f[7]={1,w,w*w,w*w*w,t,w*t,w*w*t};for(int i=0;i<7;i++)y.v[i]+=p*f[i];}return R;}
int main(int c,char**v){int M=atoi(v[1]),K=atoi(v[2]),it=atoi(v[3]);vector<C>lf(1);for(int d=1;d<=12;d++)lf.push_back(leaf(d));vector<C>L(lf.begin()+1,lf.begin()+7);
 for(int m=3;m<=M;m++){auto A=all(m);vector<P>shape;set<string>seen;for(auto&t:A){vector<int>z(m,0);string s=nm(t,z);for(char&ch:s)if(isalpha(ch))ch='x';if(seen.insert(s).second)shape.push_back(t);}
  int mx=m==3?4:m==4?3:2;int tot=pow(mx,m)+.5;for(auto&T:shape)for(auto&S:A)for(int q=0;q<tot;q++){vector<int>z(m);int r=q;for(int&x:z){x=1+r%mx;r/=mx;}C b=base(T,S,z,lf);D w=0;for(auto&x:b.s)for(auto&y:x)w+=y.v[2];if(w>1e-9)L.push_back(b);}}
 fprintf(stderr,"base %zu\n",L.size());
 auto prune=[&](vector<C>&L,vector<C>&ref){
  #pragma omp parallel for schedule(dynamic)
  for(size_t i=0;i<L.size();i++){D b=9;if(2*L[i].n>=NM)b=fin(L[i],L[i]);for(auto&r:ref)if(L[i].n+r.n>=NM)b=min(b,fin(L[i],r));L[i].sc=b;}
  sort(L.begin(),L.end(),[](const C&a,const C&b){return a.sc<b.sc;});vector<C>o;for(auto&x:L){if(!o.empty()&&fabs(o.back().sc-x.sc)<1e-13)continue;o.push_back(x);if((int)o.size()>=K)break;}L=o;};
 vector<C>ref(lf.begin()+1,lf.begin()+7);{vector<C>t=L;ref.push_back(leaf(40));prune(t,ref);C e;for(auto&x:t)if(x.n==6){e=x;break;} for(int d=0;d<6;d++){e=join(e,e);e.nm="E"+to_string(d);ref.push_back(e);}for(int i=0;i<60&&i<(int)t.size();i++)ref.push_back(t[i]);}
 prune(L,ref);
 for(int s=0;s<it;s++){vector<C>R;vector<C>U=L;for(int d=1;d<=6;d++)U.push_back(lf[d]);size_t n=U.size();R.resize(n*(n+1)/2);
  #pragma omp parallel for schedule(dynamic)
  for(size_t i=0;i<n;i++)for(size_t j=0;j<=i;j++){C r=join(U[i],U[j]);D sm=0;for(auto&x:r.s)for(auto&y:x)sm+=y.v[0];for(auto&x:r.s)for(auto&y:x)for(D&z:y.v)z/=sm;r.nm=U[i].nm.size()+U[j].nm.size()<700?"["+U[i].nm+" "+U[j].nm+"]":"..";R[i*(i+1)/2+j]=r;}
  vector<C>rf(ref);for(int i=0;i<40&&i<(int)L.size();i++)rf.push_back(L[i]);
  for(auto&x:L)R.push_back(x);prune(R,rf);L=R;printf("%d best %.6f n=%d %s\n",s,L[0].sc,L[0].n,L[0].nm.substr(0,420).c_str());fflush(stdout);}
}
