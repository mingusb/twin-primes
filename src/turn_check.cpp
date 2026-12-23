// Independent prime-list sweep. The Python check assigns contributions to
// whole ranges of X. Here we move the endpoints, rebuilding the active sum
// from scratch whenever the fourth-root cutoff changes.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <algorithm>
using namespace std;

int main() {
    constexpr int top=10'000'000, last=2*top+2;
    vector<int> fac(last+1), primes;
    vector<uint8_t> count(last+1);
    for (int a=2; a<=last; ++a) {
        if (!fac[a]) {fac[a]=a; primes.push_back(a);}
        count[a]=1+count[a/fac[a]];
        for (int q: primes) {
            if (q>fac[a] || q>last/a) break;
            fac[q*a]=q;
        }
    }
    array<int,3> n{};
    int missing=0, lastNonpos=0;
    int cut=1, pos=0, neg=0, zero=0;
    auto visit=[&](int p, int sign) {
        if (fac[p]!=p || fac[p+2]<=cut) return;
        int k=count[p+2];
        // The test below on departures uses the previous cutoff.
        if(k<1 || k>3) throw logic_error("out of range");
        n[k-1]+=sign;
    };
    cout << "X,twins,two,three,unit,scaled\n";
    for(int x=1;x<=top;++x) {
        long long q=cut+1;
        if (q*q*q*q<=2*x+2) {
            ++cut;
            n={};
            auto b=upper_bound(primes.begin(),primes.end(),x);
            for (; b!=primes.end() && *b<=2*x; ++b) visit(*b,1);
        } else {
            if(x>=2) visit(x,-1);
            if(x>1) visit(2*x-1,1);
            visit(2*x,1);
        }
        auto [a,b,c]=n;
        int score=a-c;
        const int64_t scaled=int64_t(x+1)*a-c;
        if ((scaled>0)!=(a>0)) throw logic_error("exact sign");
        if (a>0 && score<=0) ++missing;
        if (score<=0) lastNonpos=x;
        if(score>0) {++pos;}
        else if(!score) {++zero;}
        else ++neg;
        if(x<30 || (x&(x-1))==0 || x==top || score<=0)
            cout << x << ',' << a << ',' << b << ',' << c << ',' << score << ',' << scaled << '\n';
    }
    cout<<"# positive, zero, negative "<<pos<<" "<<zero<<" "<<neg<<"\n";
    cout<<"# last unit score <= 0, missed intervals "<<lastNonpos<<" "<<missing<<"\n";
}
