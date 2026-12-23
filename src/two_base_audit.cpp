// Exhaust the two fixed-base conditions without evaluating either
// asymptotic hypothesis from FactTwoBases as a finite proof.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;

static bool fermat(u32 n, u32 a) {
    u64 z = 1, b = a;
    for (u32 e=n-1; e; e>>=1) {
        if (e&1) z=z*b%n;
        b=b*b%n;
    }
    return z==1;
}

struct Totals {
    u32 eligible{}, base2{}, passed{}, twins{};
    void add(bool first, bool second, bool truth) {
        ++eligible;
        base2 += first;
        passed += second;
        twins += truth;
    }
};

int main(int argc, char **argv) {
    const bool factors=argc==2 && std::string(argv[1])=="--factors";
    if (argc>1 && !factors) return 2;
    constexpr u32 top=80'000'002;
    std::vector<std::uint16_t> factor(top+1);
    for (u32 q=2; u64(q)*q<=top; ++q) {
        if (!factor[q]) {
            for (u32 m=q*q; m<=top; m+=q)
                if (!factor[m]) factor[m]=q;
        }
    }
    auto prime=[&](u32 n) { return n>=2 && factor[n]==0; };
    constexpr std::array<u32,3> sizes={10'000'000,20'000'000,40'000'000};
    std::array<std::array<Totals,2>,3> counts{};
    std::array<u32,3> exceptions{};
    std::array<std::vector<Totals>,3> groups;
    for (auto &g:groups) g.resize(10000);
    for (u32 n=4;n<=top;++n) {
        const u32 p=n-2, q=factor[n];
        const bool twin=prime(n);
        // Skip nonsurvivors of the two-base test when counting the exceptional
        // set, but retain them in the initial eligible counts at prime shifts.
        const bool distinct=q && n/q!=q && prime(n/q);
        const bool candidate=prime(p) && p>sizes[0] && (twin || (q && prime(n/q)));
        if (!candidate && !distinct) continue;
        const bool first=(twin || distinct) && (n%2) && fermat(n,2);
        const bool second=first && n%3 && fermat(n,3);
        const bool cube=twin || u64(q)*q*q>n;
        for (std::size_t j=0;j<sizes.size();++j) {
            const u32 x=sizes[j];
            if (distinct && second && n<=2*x+2) ++exceptions[j];
            if (candidate && p>x && p<=2*x) {
                groups[j].at(q).add(first,second,twin);
                if (cube) counts[j][0].add(first,second,twin);
                counts[j][1].add(first,second,twin);
            }
        }
    }
    if (factors) {
        std::cout<<"X,q,eligible,failed,passed\n";
        for (std::size_t j=0;j<sizes.size();++j) {
            for (u32 q=0;q<groups[j].size();++q) {
                const auto &a=groups[j][q];
                if (a.eligible) std::cout<<sizes[j]<<','<<q<<','<<a.eligible<<','
                    <<a.eligible-a.passed<<','<<a.passed<<'\n';
            }
        }
        return 0;
    }
    std::cout<<"X,eligible_rule,pool,nonsquare_base2,passed_both,direct_twins,window_false_positives,all_exceptions_through_2X_plus_2,ceiling_X_two_thirds,certified_finite_lower_bound\n";
    for (std::size_t j=0;j<sizes.size();++j) {
        const u32 x=sizes[j];
        u32 target=0;
        while (u64(target)*target*target<u64(x)*x) ++target;
        for (int type=0;type<2;++type) {
            auto [pool,base2,both,twin]=counts[j][type];
            assert(twin<=both && both<=base2 && base2<=pool);
            assert(both-twin<=exceptions[j]);
            const u32 low=both>exceptions[j]?both-exceptions[j]:0;
            std::cout<<x<<','<<(type?"atMostTwo":"cubeCut")<<','<<pool<<','<<base2<<','<<both
                     <<','<<twin<<','<<both-twin<<','<<exceptions[j]<<','<<target<<','<<low<<'\n';
        }
    }
}
