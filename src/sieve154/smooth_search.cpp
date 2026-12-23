// Search for short admissible tuples with smooth differences, anchored at both ends.
#include <algorithm>
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <charconv>
using namespace std;
constexpr int H=5000;
using Set=bitset<H>;
constexpr int primes[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73};
int R,m,k,lo,hi,P[20],n,cn,vs[H],included[128],ban[16][50],occ[16],N,lim;
int bad[50001],best[80];
int seed=0;
int nextv(){seed=(seed*48271ll)%2147483647;return seed;}
long long visits,cap,total;
Set adj[H],rev[16][50],can;
int degree(int u,int v){return bad[abs(u-v)]==0;}
void output(int s){
 vector<int>w(included,included+s);sort(w.begin(),w.end());
 int d=w.back()*m;
 if(best[s]&&d>=best[s])return;
 best[s]=d;
 printf("%d %d %d",R,s,d);
 for(auto x:w) printf(" %d",x*m);
 puts("");fflush(stdout);
}
void go(Set v,int s){
 if(s>=k)output(s);
 if(s>=lim || ++visits>=cap)return;
 int want=k;while(want<=lim && best[want] && best[want]<=m*N)++want;
 if(want>lim)return;
 int need=max(want,k)-s;
 if(int(v.count())<need)return;
 int tot=0;
 // Colour by independent sets, then branch from the final colours.
 int order[H],col[H];int colors=0;
 for(Set todo=v;todo.any();){
   ++colors;
   Set c=todo;
   for(size_t i=c._Find_first();i<H;i=c._Find_next(i)){
    order[tot]=i;col[tot++]=colors;
    todo.reset(i);c&=~adj[i];
   }
 }
 for(int idx=tot-1;idx>=0;idx--){
    if(col[idx]<need||visits>=cap)return;
    int i=order[idx];
    Set q=v&adj[i];
    v.reset(i);
    if(int(q.count())+1<need)continue;
    int x=vs[i];
    included[s]=x;
    for(int j=0;j<n;j++){
       int r=x%P[j]; if(++ban[j][r]==1&&++occ[j]==P[j]-1)
         for(int a=0;a<P[j];a++)if(!ban[j][a])q &= ~rev[j][a];
    }
    go(q,s+1);
    for(int j=0;j<n;j++)
      if(--ban[j][x%P[j]]==0)--occ[j];
    if(best[lim]&&best[lim]<=m*N)return;
    while(s+need<=lim && best[s+need]&&best[s+need]<=m*N)++need;
    if(s+need>lim)return;
 }
}
// Search budgets affect discovery only. Validate any output independently.
template<class T> bool number(const char *s,T &x){
 const char *end=s+strlen(s);
 auto [p,ec]=from_chars(s,end,x);
 return ec==errc{} && p==end;
}
// Optionally branch first on missing residues of the smallest primes.
// With both endpoints divisible by 3, reflection exchanges omissions 1 and 2.
void seed_go(Set start, int t, int bound){
 if(static_cast<int>(start.count())+2<k)return;
 if(t>=n||P[t]>bound){
   visits=0;go(start,2);total+=visits;return;
 }
 int empty=0;
 for(int r=0;r<P[t];++r)
   if(!ban[t][r]&&(rev[t][r]&start).none()){empty=1;break;}
 if(empty){seed_go(start,t+1,bound);return;}
 for(int r=0;r<P[t];++r){
  if(ban[t][r])continue;
  if(t==0&&P[t]==3&&r==2&&N%3==0)continue;
  seed_go(start&~rev[t][r],t+1,bound);
 }
}
int main(int argc,char**argv){
 int first_pass=0;
 if((argc!=9 && argc!=10) ||
    (argc==10 && (!number(argv[9],first_pass)||first_pass<0||first_pass>11)) ||
    !number(argv[1],R) || !number(argv[2],m) || !number(argv[3],k)
    || !number(argv[4],lim) || !number(argv[5],lo) || !number(argv[6],hi)
    || !number(argv[7],cap) || !number(argv[8],seed)
    || R<31 || R>73 || m<2 || m>50000 || m%2 || k<3 || k>lim || lim>40
    || lo<0 || lo>hi || hi>50000 || cap<1 || cap>1000000000000LL || seed<0){
   fprintf(stderr,"usage: smooth_search cutoff scale min_k max_k low high visits seed [omit_through<=11]\n");
   return 1;
 }
 int h=m;
 for(int p:primes)if(p<=R)while(!(h%p))h/=p;
 if(h!=1){fprintf(stderr,"scale is not smooth\n");return 1;}
 for(int p:primes)if(p<=lim&&m%p)P[n++]=p;
 for(int i=1;i<=hi/m;i++){
   int w=i;for(int p:primes)if(p<=R)while(!(w%p))w/=p;
   bad[i]=w!=1;
 }
 vector<pair<double,int>> ends;
 for(int i=max(k-1,(lo+m-1)/m);i<=hi/m;i++)if(!bad[i]){
    int small=0,valid=0;
    for(int j=1;j<=i;j++)if(i%j==0)small++;
    for(int j=1;j<i;j++)if(!bad[j]&&!bad[i-j])valid++;
    if(valid>=k-2)ends.push_back({-small*(.9+.2*nextv()/2147483647.)/(1+i*.003),i});
 }
 sort(ends.begin(),ends.end());
 for(auto [_,e]:ends){
   if(best[lim]&&e*m>=best[lim])continue;
   N=e;visits=0;
   vector<pair<double,int>> r;
   for(int j=1;j<N;j++)if(!bad[j]&&!bad[N-j]) {
     double d=0;for(int u=1;u<N;u++)if(!bad[u]&&!bad[N-u]&&!bad[abs(j-u)])d++;
     r.push_back({-d*(.93+.14*nextv()/2147483647.),j});
   }
   sort(r.begin(),r.end());cn=r.size();
   if(cn>=H){fprintf(stderr,"too many\n");return 2;}
   can.reset();memset(occ,0,sizeof occ);memset(ban,0,sizeof ban);
   for(int j=0;j<n;j++)for(int a=0;a<P[j];a++)rev[j][a].reset();
   for(int i=0;i<cn;i++){vs[i]=r[i].second;can.set(i);adj[i].reset();
     for(int j=0;j<n;j++)rev[j][vs[i]%P[j]].set(i);
     for(int j=0;j<i;j++)if(degree(vs[i],vs[j])){adj[i].set(j);adj[j].set(i);}
   }
   included[0]=0;included[1]=N;
   for(int j=0;j<n;j++){
     ban[j][0]++;ban[j][N%P[j]]++;occ[j]=1+!!(N%P[j]);
     if(occ[j]==P[j]-1)for(int a=0;a<P[j];a++)if(!ban[j][a])can&=~rev[j][a];
   }
   seed_go(can,0,first_pass);
 }
 fprintf(stderr,"R%d m%d k%d %d ends %lld nodes\n",R,m,k,(int)ends.size(),total);
}
