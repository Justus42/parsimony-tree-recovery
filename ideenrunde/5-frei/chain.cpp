// Claim Z on long chains, exact (128 bit), up to about 60 leaves.  T: small rooted tree A_T hung into the chain b_0..b_{L-1}
// at gap p, S: A_S (same blocks) hung in at gap q.  Merges: every ordered pair of blocks.
// usage: chain kmin kmax Lmax        systematic part, then: chain anneal|cherry k seconds seed
#include <bits/stdc++.h>
using namespace std;typedef __int128 I;typedef vector<I> P;typedef mt19937_64 G;
static int K;
struct W{vector<P>X,Y;void init(int n){X.assign(n+2,P(K+1,0));Y=X;X[1][0]=1;X[2][0]=1;for(int d=3;d<=n;d++)for(int i=0;i<=K;i++)X[d][i]=X[d-1][i]+(i?2*X[d-2][i-1]:0);for(int d=2;d<=n;d++)for(int i=1;i<=K;i++)Y[d][i]=2*X[d-1][i-1];}}w;
static void addmul(P&r,const P&a,const P&b,int sh,int f=1){for(int i=0;i+sh<=K;i++)if(a[i])for(int j=0;i+j+sh<=K;j++)r[i+j+sh]+=f*a[i]*b[j];}
static inline pair<int,int> join(int a,int b){if(a&&b)return a==b?make_pair(a,0):make_pair(0,1);return{a|b,0};}
// rooted small tree as postfix code: numbers = blocks of A, -1 = join
struct Pr{vector<int> at,as;vector<int> da,dc;int p,q;};
static int run(const vector<int>&c,const int*m,int&cost){int st[32],n=0;for(int x:c)if(x>=0)st[n++]=m[x];else{auto r=join(st[n-2],st[n-1]);cost+=r.second;st[n-2]=r.first;n--;}return st[0];}
static I gap(const Pr&z){int a=z.da.size(),L=z.dc.size();
  vector<P> A0(9,P(K+1,0)),A1=A0;{int N=1;for(int i=0;i<a;i++)N*=3;for(int c=0;c<N;c++){int m[16],y=c;P u(K+1,0);u[0]=1;bool ok=1;for(int i=0;i<a;i++){m[i]=y%3;y/=3;if(!m[i]&&z.da[i]==1){ok=0;break;}P v(K+1,0);addmul(v,u,m[i]?w.X[z.da[i]]:w.Y[z.da[i]],0);u=v;}if(!ok)continue;int ct=0,cs=0;int mt=run(z.at,m,ct),ms=run(z.as,m,cs);for(int i=0;i+ct<=K;i++){A0[mt*3+ms][i+ct]+=u[i];A1[mt*3+ms][i+ct]+=u[i]*(cs-ct);}}}
  // state: (msgT, msgS, pending A_S message 0..2, 3 = none); msg 3 = nothing yet
  auto id=[](int t,int s,int e){return (t*4+s)*4+e;};vector<P>S0(64),S1(64);auto zero=[&](vector<P>&v){for(auto&x:v)x.clear();};
  S0[id(3,3,3)]=P(K+1,0);S0[id(3,3,3)][0]=1;S1[id(3,3,3)]=P(K+1,0);
  auto acc=[&](vector<P>&N0,vector<P>&N1,int i){if(N0[i].empty()){N0[i]=P(K+1,0);N1[i]=P(K+1,0);}};
  auto J=[&](int a,int b){return a==3?make_pair(b,0):join(a,b);};
  auto insT=[&](){vector<P>N0(64),N1(64);for(int t=0;t<4;t++)for(int s=0;s<4;s++){int i=id(t,s,3);if(S0[i].empty())continue;for(int mt=0;mt<3;mt++)for(int ms=0;ms<3;ms++){auto r=J(t,mt);int o=id(r.first,s,ms);acc(N0,N1,o);addmul(N0[o],S0[i],A0[mt*3+ms],r.second);addmul(N1[o],S1[i],A0[mt*3+ms],r.second);addmul(N1[o],S0[i],A1[mt*3+ms],r.second);addmul(N1[o],S0[i],A0[mt*3+ms],r.second,-r.second);}}S0=N0;S1=N1;};
  auto insS=[&](){vector<P>N0(64),N1(64);for(int t=0;t<4;t++)for(int s=0;s<4;s++)for(int e=0;e<3;e++){int i=id(t,s,e);if(S0[i].empty())continue;auto r=J(s,e);int o=id(t,r.first,3);acc(N0,N1,o);for(int x=0;x<=K;x++){N0[o][x]+=S0[i][x];N1[o][x]+=S1[i][x]+S0[i][x]*r.second;}}S0=N0;S1=N1;};
  for(int c=0;c<=L;c++){if(c==z.p)insT();if(c==z.q)insS();if(c==L)break;int d=z.dc[c];vector<P>N0(64),N1(64);
    for(int t=0;t<4;t++)for(int s=0;s<4;s++)for(int e=0;e<4;e++){int i=id(t,s,e);if(S0[i].empty())continue;for(int m=(d>1?0:1);m<3;m++){auto a=J(t,m),b=J(s,m);int o=id(a.first,b.first,e);acc(N0,N1,o);const P&u=m?w.X[d]:w.Y[d];addmul(N0[o],S0[i],u,a.second);addmul(N1[o],S1[i],u,a.second);if(b.second-a.second)addmul(N1[o],S0[i],u,a.second,b.second-a.second);}}
    S0=N0;S1=N1;}
  I r=0;for(auto&x:S1)if(!x.empty())r+=x[K];return r/2;}
static vector<int> del(const vector<int>&c,int j){ // remove block j from postfix tree
  vector<vector<int>> st;for(int x:c)if(x>=0){st.push_back(x==j?vector<int>{}:vector<int>{x>j?x-1:x});}else{auto b=st.back();st.pop_back();auto&a=st.back();if(a.empty())a=b;else if(!b.empty()){a.insert(a.end(),b.begin(),b.end());a.push_back(-1);}}return st[0];}
static Pr remove(const Pr&z,int j){Pr r=z;int a=z.da.size();if(j<a){r.at=del(z.at,j);r.as=del(z.as,j);r.da.erase(r.da.begin()+j);}else{int c=j-a;r.dc.erase(r.dc.begin()+c);if(c<z.p)r.p--;if(c<z.q)r.q--;}return r;}
// split set for equality tests
static vector<vector<char>> spl(const Pr&z,bool S){int a=z.da.size(),L=z.dc.size(),m=a+L;vector<vector<char>>o;vector<vector<char>>st;auto one=[&](int i){vector<char>v(m,0);v[i]=1;return v;};auto un=[&](vector<char>x,const vector<char>&y){for(int i=0;i<m;i++)x[i]|=y[i];return x;};
  for(int x:(S?z.as:z.at))if(x>=0)st.push_back(one(x));else{auto b=st.back();st.pop_back();st.back()=un(st.back(),b);o.push_back(st.back());}
  vector<char>cur(m,0);bool any=0;auto add=[&](const vector<char>&v){cur=any?un(cur,v):v;any=1;o.push_back(cur);};int q=S?z.q:z.p;for(int c=0;c<=L;c++){if(c==q)add(st[0]);if(c<L)add(one(a+c));}
  for(auto&v:o)if(v[m-1])for(auto&x:v)x^=1;vector<vector<char>>r;for(auto&v:o){int s=0;for(char x:v)s+=x;if(s>1&&s<m-1)r.push_back(v);}sort(r.begin(),r.end());r.erase(unique(r.begin(),r.end()),r.end());return r;}
static bool same(const Pr&z){return spl(z,0)==spl(z,1);}
static string S(I x){string s;bool n=x<0;if(n)x=-x;do{s+=char('0'+(int)(x%10));x/=10;}while(x);if(n)s+='-';reverse(s.begin(),s.end());return s;}
static string show(const Pr&z){string s="A_T=";for(int x:z.at)s+=(x<0?"*":to_string(x))+" ";s+="A_S=";for(int x:z.as)s+=(x<0?"*":to_string(x))+" ";s+="d_A=";for(int x:z.da)s+=to_string(x)+" ";s+="chain=";for(int x:z.dc)s+=to_string(x)+" ";s+="p="+to_string(z.p)+" q="+to_string(z.q);return s;}
struct R{bool ok;double r;I D,B;};
static R ev(const Pr&z,double stop=-1){int a=z.da.size(),m=a+z.dc.size();if(same(z))return{false,0,0,0};vector<Pr>rm(m);for(int j=0;j<m;j++){rm[j]=remove(z,j);if(rm[j].da.empty()||same(rm[j]))return{false,0,0,0};}
  I D=gap(z),b=-1;for(int j=0;j<m;j++)for(int i=0;i<m;i++)if(i!=j){Pr y=rm[j];int e=j<a?z.da[j]:z.dc[j-a];int t=i>j?i-1:i;int a2=y.da.size();if(t<a2)y.da[t]+=e;else y.dc[t-a2]+=e;I q=gap(y);if(b<0||q<b)b=q;if((double)b/(double)D<stop)return{true,(double)b/(double)D,D,b};}
  return{true,(double)b/(double)D,D,b};}
// rule C: max over cherries {i,j} of T (blocks) of min(D(j to i), D(i to j)) / D
static R evC(const Pr&z){int a=z.da.size(),m=a+z.dc.size();if(same(z))return{false,0,0,0};vector<Pr>rm(m);for(int j=0;j<m;j++){rm[j]=remove(z,j);if(rm[j].da.empty()||same(rm[j]))return{false,0,0,0};}
  I D=gap(z);double worst=0;I wb=0;auto sp=spl(z,0);auto sS=spl(z,1);for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){vector<char>u(m,0);u[i]=u[j]=1;if(u[m-1])for(auto&x:u)x^=1;if(!binary_search(sp.begin(),sp.end(),u)||binary_search(sS.begin(),sS.end(),u))continue;
    I b=-1;for(int s=0;s<2;s++){int from=s?i:j,to=s?j:i;Pr y=rm[from];int e=from<a?z.da[from]:z.dc[from-a];int t=to>from?to-1:to,a2=y.da.size();if(t<a2)y.da[t]+=e;else y.dc[t-a2]+=e;I q=gap(y);if(b<0||q<b)b=q;}double r=(double)b/(double)D;if(r>worst){worst=r;wb=b;}}
  return{worst>0,worst,D,wb};}
static bool RULEC=false;static R EV(const Pr&z,double s=-1){return RULEC?evC(z):ev(z,s);}
int main(int c,char**v){if(string(v[1])=="cherry"){RULEC=true;v[1]=(char*)"anneal";}
  if(string(v[1])!="anneal"){int k0=atoi(v[1]),k1=atoi(v[2]),Lm=atoi(v[3]);for(K=k0;K<=k1;K++){int n=3*K+3;w.init(n);printf("k=%d n=%d:",K,n);for(int L=4;L<=min(Lm,n-4);L++){Pr z;z.at={0,1,3,2,-1,-1,-1};z.as={2,3,0,1,-1,-1,-1};z.da={1,1,1,1};z.dc.assign(L,1);z.dc[0]+=n-4-L;z.p=0;z.q=L;R r=ev(z);printf(" L%d %s (%.5f%s)",L,S(r.D).c_str(),r.r,r.B==r.D?" =":r.B>r.D?" VIOLATION":"");}puts("");fflush(stdout);}return 0;}
  K=atoi(v[2]);double secs=atof(v[3]);G g(atoi(v[4]));int n=3*K+3;w.init(n);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double gb=0;string gs;long cnt=0;
  auto rt=[&](int a){vector<vector<int>>s;for(int i=0;i<a;i++)s.push_back({i});while(s.size()>1){int i=g()%s.size();auto x=s[i];s.erase(s.begin()+i);auto&y=s[g()%s.size()];y.insert(y.end(),x.begin(),x.end());y.push_back(-1);}return s[0];};
  while(el()<secs){Pr z;R r;do{int a=1+g()%5,L=4+g()%(n-a-6);z.at=rt(a);z.as=rt(a);z.da.assign(a,1);z.dc.assign(L,1);for(int i=n-a-L;i>0;i--)if(g()%2)z.dc[g()%L]++;else z.da[g()%a]++;z.p=g()%(L+1);z.q=g()%(L+1);if(z.p>z.q)swap(z.p,z.q);r=EV(z);}while(!r.ok&&el()<secs);if(!r.ok)break;double cur=r.r,T=0.02;int stale=0;
    while(stale<150&&el()<secs){Pr y=z;int a=y.da.size(),L=y.dc.size();int h=g()%7;if(h==0)y.at=rt(a);else if(h==1)y.as=rt(a);else if(h==2){y.p=g()%(L+1);}else if(h==3){y.q=g()%(L+1);}else if(h<6){vector<int*>u;for(auto&x:y.da)u.push_back(&x);for(auto&x:y.dc)u.push_back(&x);int*i=u[g()%u.size()],*j=u[g()%u.size()];if(*i>1){(*i)--;(*j)++;}}
      else{int i=g()%L;if(y.dc[i]>1){y.dc[i]--;int o=g()%(L+1);y.dc.insert(y.dc.begin()+o,1);if(o<y.p)y.p++;if(o<y.q)y.q++;}}
      if(y.p>y.q){swap(y.p,y.q);swap(y.at,y.as);}R q=EV(y,cur-0.2);cnt++;if(!q.ok){stale++;continue;}if(q.r>cur||exp((q.r-cur)/T)>(g()>>11)*0x1p-53){if(q.r>cur+1e-9)stale=0;else stale++;z=y;cur=q.r;}else stale++;T*=0.98;if(q.r>gb){gb=q.r;gs=show(y)+" D/2="+S(q.D)+(q.B>q.D?(RULEC?" (above 1)":" VIOLATION"):"");}}}
  printf("anneal k=%d n=%d evals=%ld worst=%.6f %s\n",K,n,cnt,gb,gs.c_str());}
