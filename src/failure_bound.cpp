// Count products q*r first. No lookup of primality of q*r-2 in this count.
// Compare with the separate census in two-base.csv afterwards.
#include <algorithm>
#include <array>
#include <string_view>
#include <cstdint>
#include <iostream>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
static bool fermat(u32 n, u32 a) {
    u64 x=1, y=a;
    for (u32 e=n-1; e; e/=2) {
        if (e%2) x=x*y%n;
        y=y*y%n;
    }
    return x==1;
}

struct Counts {
    u32 products{}, raw{}, ns{}, b2{}, b23{}, all23{};
};

int main(int argc, char** argv) {
    const bool refine = argc == 2 && std::string_view(argv[1]) == "--refine";
    if (argc != (refine ? 2 : 1)) return 2;
    constexpr std::array<u32,3> ends{10000000,20000000,40000000};
    constexpr u32 N=2*ends.back()+2;
    // The larger prime r in q*r is at most N/2.
    std::vector<bool> primes(N/2+1,true), sieve(N+1,true), square(N+1,false);
    primes[0]=primes[1]=false;
    for (u32 q=2;q*q<=N/2;++q)
        if (primes[q]) for (u32 n=q*q;n<=N/2;n+=q) primes[n]=false;
    // Reject p if p has a prime divisor d with d^3 <= p.
    for (u32 d=2;u64(d)*d*d<=N;++d)
        if (primes[d]) for (u32 p=d*d*d;p<=N;p+=d) sieve[p]=false;
    for (u32 k=0;u64(k)*k<=N;++k) square[k*k]=true;
    std::vector<u32> parameters;
    for (u32 r=2;r<=N/2;++r) if (primes[r]) parameters.push_back(r);
    if (refine) std::cout<<"X,last_base,upper,products_upper\n";
    else std::cout<<"X,q,products,fail_cube,fail_cube_nonsquare,fail_cube_nonsquare_base2,fail_upper,all_products_upper\n";
    for (u32 X:ends) {
        const u32 top=2*X+2;
        std::size_t count=0;
        while (u64(parameters[count])*parameters[count]*parameters[count] < 2*X) ++count;
        std::vector<Counts> rows(count+1);
        for (u32 q:parameters) {
            if (q*q>top) break;
            Counts w;
            auto first=std::lower_bound(parameters.begin(),parameters.end(),std::max(q,(X+2)/q+1));
            for (auto it=first;it!=parameters.end() && *it<=top/q;++it) {
                const u32 n=q*(*it),p=n-2;
                ++w.products;
                if (!sieve[p]) continue;
                bool fail=(*it==q) || !fermat(n,2) || !fermat(n,3);
                w.raw+=fail;
                if (square[p]) continue;
                w.ns+=fail;
                if (!fermat(p,2)) continue;
                w.b2+=fail;
                if (!fermat(p,3)) continue;
                w.b23+=fail;
                ++w.all23;
                if (refine) for (std::size_t i=1; i<=count; ++i) {
                    if (i>1 && !fermat(p,parameters[i])) break;
                    rows[i].b23+=fail;
                    ++rows[i].all23;
                }
            }
            if (!refine) std::cout<<X<<','<<q<<','<<w.products<<','<<w.raw<<','<<w.ns<<','
                     <<w.b2<<','<<w.b23<<','<<w.all23<<'\n';
        }
        if (refine) for (std::size_t i=1; i<=count; ++i)
            std::cout<<X<<','<<parameters[i]<<','<<rows[i].b23<<','<<rows[i].all23<<'\n';
    }
}
