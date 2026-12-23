// A lower sum on two disjoint corrections to the shifted-prime sieve.
// Reference: Ratliff, doi:10.5281/zenodo.24441524, (4.14) and (5.4).
// No downloaded cell lists or floating point inputs are used.
// See chen.md for the scope and the proof of the lower rounding.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cassert>
using std::min;
using std::max;
using I = std::int64_t;
using Wide = __int128_t;
constexpr I U=I(1)<<24, P=I(1)<<60;

// Return a downward estimate for P * integral_s^(s+h) g(x) dx.
// g = 2/x^2 on [1,3], 1/8 through 13/4, 1/16 through 7/2, then 0.
I drop(I s, I h) {
    const I end=s+h;
    I value=0;
    if(s<3*U){
        const I r=min(end,3*U);
        value=I((Wide(2)*U*P*(r-s))/(s*r));
        s=r;
    }
    if(s<13*U/4){
        const I r=min(end,13*U/4);
        value+=(P/(8*U))*(r-s);
        s=r;
    }
    if(s<7*U/2) value+=(P/(16*U))*(min(end,7*U/2)-s);
    return value;
}

// All increments below are in units 1/(8Q). The variables i,j,k
// are lower endpoints of grid cells in units 1/Q.
I first(I Q,I i,I j,I k){
    const auto gain=[Q](I lo,I hi){
        return min(4*(Q+lo),8*Q-12*hi)-32*Q/7;
    };
    // Selecting {1,2} or {1,2,3} leaves no missing earlier index.
    return max(gain(i+j,i+j+2),gain(i+j+k,i+j+k+3));
}
I quotient(I Q,I i,I j,I k){
    const I t=i+1,u=j+1,v=k+1;
    const auto plus=[Q,t](I lo,I hi){
        return min(4*lo,4*Q-16*t-12*hi);
    };
    // Five admissible branches of Appendix A.1, including both gates.
    I d=max(plus(j,u),plus(j+k,u+v));
    d=max(d,min(Q-4*t-3*v,4*(Q-t-4*u)));
    if(t+4*u+v<Q && 5*t+4*u+5*v<2*Q)
        d=max(d,plus(k,v));
    if(4*t+u+v<Q && 4*t+5*u+5*v<2*Q)
        d=max(d,min(4*(j+k-t),4*(Q-t-3*u-3*v)));
    return d;
}
struct Sum { I cells=0,units=0; };
template<bool initial>
Sum integrate(I Q){
    Sum ans;
    for(I i=initial?1:Q/7; i<(initial?Q/7:Q/4); ++i){
        const I bound=initial?i:(Q-i-1)/6;
        for(I j=1;j<bound;++j){
            for(I k=1;k<j;++k){
                const I e=initial?32*Q/7-8*(i+j+k):4*(Q-i)-8*(j+k);
                if(e>=28*k) continue;
                const I d=initial?first(Q,i,j,k):quotient(Q,i,j,k);
                if(d<=0) continue;
                const I s=(e*U+8*k-1)/(8*k), h=d*U/(8*(k+1));
                assert(s>=U);
                const I value=I((Wide(drop(s,h))*Q)/((i+1)*(j+1)*(k+1)*(k+1)));
                if(value>0){++ans.cells;ans.units+=value;}
            }
        }
    }
    return ans;
}
int main(){
    for(const I Q:{448,896,1792}){
        auto a=integrate<true>(Q),b=integrate<false>(Q);
        std::cout<<Q<<' '<<a.cells<<' '<<a.units<<' '<<b.cells<<' '<<b.units<<' '
                 <<a.units+b.units<<std::endl;
        if(Q==896 && (a.units!=29046954338414832LL || b.units!=66944313157426310LL))
            return 1;
    }
}
