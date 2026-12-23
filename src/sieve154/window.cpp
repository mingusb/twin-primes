// Evaluate all translates in a band. Diagnostics only, see README.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using R=long double;
using I=int64_t;
using U=uint8_t;

bool fermat(I x,I a) {
  if(a%x==0) return true;
  I r=1;
  for(I b=x-1;b;b>>=1,a=a*a%x) if(b&1) r=r*a%x;
  return r==1;
}
// Minimize sum(max(0,weight-cut*hits)) + cut*budget. The derivative
// changes sign at an observed weight/hits ratio (piecewise linear dual).
struct Lot { R w; int hits; };
R optimized(vector<Lot> &a,I budget) {
  R fixed_cost=0;
  auto first=partition(a.begin(),a.end(),[](const Lot &e){return e.hits==0;});
  for(auto it=a.begin();it!=first;++it) fixed_cost+=it->w;
  sort(first,a.end(),[](const Lot &p,const Lot &q){return p.w*q.hits>q.w*p.hits;});
  R answer=fixed_cost,cut=0;
  for(auto it=first;it!=a.end();++it) {
    if(budget<it->hits) {
      cut=it->w/it->hits;
      answer+=cut*budget;
      break;
    }
    answer+=it->w; budget-=it->hits;
  }
  return answer;
}
int main() {
  int x,l;
  if(!(cin>>x>>l) || x<10000000 || x>40000000 || l<1 || l>30030) return 2;
  array<int,34> h;
  for(int &j:h) cin>>j;
  assert(h[0]==0 && h[33]==156);
  auto get=[]() {
    int n;cin>>n;
    vector<int> v(n);
    for(int &z:v) cin>>z;
    return v;
  };
  vector<int> mods=get(),extra=get(),bases=get();
  vector<R> w(l),y(l),z(l);
  for(int i=0;i<l;i++) cin>>w[i]>>y[i]>>z[i];
  assert(cin);
  const int N=2*x+156;
  // Independent Eratosthenes reference. For stages on a certified prime the
  // remaining Fermat tests can be skipped by Fermat's little theorem.
  vector<U> prime(N+1,1),stop(x+157);
  prime[0]=prime[1]=0;
  for(int p=2;p*p<=N;++p)
    if(prime[p]) for(int n=p*p;n<=N;n+=p) prime[n]=0;
  for(int d:mods) {
    assert(d>1 && d<=x);
    for(int n=x-x%d+d;n<=N;n+=d) stop[n-x]=1;
  }
  for(I d:extra) {
    assert(d>1 && d<=x);
    I n=max(x-x%d+d,d*d*d);
    for(;n<=N;n+=d) if(!stop[n-x])stop[n-x]=2;
  }
  array<int,8> rejected={};
  for(int n=x+1;n<=N;++n) {
    U &r=stop[n-x];
    if(!r) {
      if(!fermat(n,2)) r=3;
      else if(!fermat(n,3)) r=4;
      else if(prime[n]) r=7;
      else {
        r=6;
        for(int b:bases) if(!fermat(n,b)) {r=5;break;}
      }
    }
    if(prime[n]) assert(r==7);
    ++rejected[r];
  }
  // A C-infinity bump of compact support in (1,2). Its normalization
  // and the progression normalization cancel in all ratios.
  array<R,8> empty{},both{};
  array<I,8> nempty{},nboth{};
  R norm=0,primeSum=0,signedSum=0,exactCost=0,scalarCost=0,exactCredit=0;
  I tw=0,nearc=0,consec=0,support=0;
  array<vector<Lot>,3> lots;
  array<int,3> seen{};
#ifdef TWIN_JOINT
  array<int,3> observed{},short155{},recordedPairs{};
  array<I,3> freeTrue{};
  array<R,3> falseBrun{};
  cerr<<setprecision(22);
#endif
  for(int i=N-154;i<=N;++i)
    for(int j=0;j<3;++j) seen[j]+=stop[i-x]>j+3;
  vector<Lot> amount;
  int next=N+1;
  for(int n=N;n>x;--n) {
    if(n<=2*x) for(int j=0;j<3;++j)
       seen[j]+=int(stop[n+1-x]>j+3)-int(stop[n+156-x]>j+3);
    if(n<=2*x) {
      const int i=n%l;
      const R u=(R(2)*n-R(3)*x)/(0.98L*x);
      R smooth=0;
      if(fabsl(u)<1) { ++support;smooth=expl(-1/(1-u*u)); }
      R W=smooth*w[i];
      norm+=W;
      int e=0,rc=0;
      for(int j:h) {
        e=max<int>(e,stop[n+j-x]);
        rc+=prime[n+j];
      }
      int a=min(stop[n-x],stop[n+156-x]);
#ifdef TWIN_JOINT
      for(int j=0;j<3;++j) {
        auto test=[&](int m){return stop[m-x]>j+3;};
        auto pair=[&](int m){return m<=2*x && test(m) && test(m+2);};
        if(pair(n)) {
           ++recordedPairs[j];
           if(!prime[n] || !prime[n+2]) falseBrun[j]+=1.L/n + 1.L/(n+2);
        }
        if(test(n) && seen[j]) ++short155[j];
        if(a<=j+3) continue;
        ++observed[j];
        int k=0,d=0;
        for(int m=n+1;m<n+156;++m) if(test(m)) {
          ++k; if(m>n+2 && !pair(m)) ++d;
        }
        assert(k==seen[j]);
        if(prime[n] && next==n+156) freeTrue[j]+=d;
        if(W>0) cerr<<"W "<<j<<" "<<n<<" "<<W<<" "<<k<<" "<<d<<"\n";
      }
#endif
      primeSum+=W*rc;
      signedSum+=smooth*(y[i]-z[i])*rc;
      both[a]+=W; empty[e]+=W;
      if(W>0) {
        for(int j=0;j<3 && a>j+3;++j) {
          assert(seen[j]>=0 && seen[j]<=155);
          lots[j].push_back({W,seen[j]});
        }
        if(prime[n]) amount.push_back({W,1});
      }
      ++nboth[a]; ++nempty[e];
      if(!rc)exactCredit+=W;
      if(prime[n]) {
        tw+=prime[n+2];
        nearc+=int(next<=n+156);
        if(next==n+156) {
          ++consec;
          exactCost+=W;
          scalarCost+=smooth*y[i];
        }
      }
    }
    if(prime[n]) next=n;
  }
  assert(norm>0 && consec<=nearc-tw);
  auto ppm=[norm](R value){return value/norm*1000000;};
  cout<<fixed<<setprecision(8);
  cout<<support<<" "<<tw<<" "<<nearc<<" "<<consec<<" "<<ppm(primeSum-norm)<<" "
      <<ppm(signedSum-norm)<<" "<<ppm(exactCost)<<" "<<ppm(scalarCost)<<" "
      <<ppm(exactCredit)<<" "<<ppm(primeSum-norm-exactCost+exactCredit)<<"\n";
#ifdef TWIN_JOINT
  for(int j=0;j<3;++j)
    cerr<<"S "<<j<<" "<<norm<<" "<<observed[j]<<" "<<short155[j]<<" "
        <<recordedPairs[j]<<" "<<freeTrue[j]<<" "<<falseBrun[j]<<"\n";
#endif
  auto countCap=optimized(amount,nearc-tw);
  assert(countCap+norm*1e-11L>=exactCost);
  cout<<ppm(countCap)<<"\n";
  for(int k=0;k<=5;k++) {
    R E=accumulate(empty.begin(),empty.begin()+k+1,R(0));
    R B=accumulate(both.begin()+k+1,both.end(),R(0));
    I err=accumulate(rejected.begin()+k+1,rejected.begin()+7,I(0));
    assert(exactCredit+norm*1e-11L>=E && B+norm*1e-11L>=exactCost);
    R isolate=k<3 ? B : optimized(lots[k-3],err);
    assert(isolate+norm*1e-11L>=exactCost && isolate<=B+norm*1e-11L);
    if(k==5 && err==0) assert(fabsl(isolate-exactCost)<norm*1e-11L);
    cout<<k<<" "<<err<<" "<<accumulate(nempty.begin(),nempty.begin()+k+1,I(0))
       <<" "<<accumulate(nboth.begin()+k+1,nboth.end(),I(0))<<" "<<ppm(E)<<" "
       <<ppm(B)<<" "<<ppm(B-E)<<" "<<ppm(isolate)<<" "<<ppm(isolate-E)<<"\n";
  }
}
