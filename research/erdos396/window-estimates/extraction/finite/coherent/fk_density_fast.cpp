// Same 32-bit directed rounding as fk_density_bound.py; group equal coefficients.
// For M <= 2^26, prefixes fit in 58 bits and weighted sums in 90 bits.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using U = uint64_t;
using W = __uint128_t;
constexpr U S = U(1) << 32;
struct Run { int first, last; U weight; };
U power_bound(U value, int exponent, bool upper) {
    U result=S;
    for(int i=0;i<exponent;++i) {
        W product=W(result)*value;
        result=U((product+(upper ? S-1 : 0))/S);
    }
    return result;
}
void append(std::vector<Run>& runs, int i, U weight) {
    if (!runs.empty() && runs.back().weight == weight) runs.back().last=i;
    else runs.push_back({i,i,weight});
}
W dot(const std::vector<Run>& runs, const std::vector<U>& prefix, int j, int offset) {
    W result=0;
    for (const auto& r:runs) {
        if (r.first>j) break;
        auto last=std::min(r.last,j);
        result+=W(r.weight)*(prefix[j+offset-r.first+1]-prefix[j+offset-last]);
    }
    return result;
}
int main(int argc, char** argv) {
    if(argc!=2 && argc!=3) return 2;
    int m=std::stoi(argv[1]);
    int moment=argc==3 ? std::stoi(argv[2]) : 1;
    if(m<64 || m>(1<<26) || moment<1 || moment>64) return 2;
    auto start=std::chrono::steady_clock::now();
    std::vector<Run> lowR, highR;
    for(int i=1;i<=m;++i) {
        if(i>=2) append(lowR,i,power_bound(S-(U(1)<<std::max(0,33-m/i)),moment,false));
        int exp=i==1 ? 33 : m/(i-1)-1;
        append(highR,i,power_bound(S-(exp>=33 ? 0 : S>>exp),moment,true));
    }
    std::vector<U> low(m+2),high(m+2);
    low[1]=high[1]=S;
    U l=0,h=0,first_weight=power_bound(S-1,moment,false);
    for(int j=1;j<=m;++j) {
        U denom=U(j)*S;
        l=j==1 ? S-1 : U(dot(lowR,low,j,1)/(denom-first_weight));
        h=U((dot(highR,high,j,0)+denom-1)/denom);
        assert(l<=h && h<=S);
        low[j+1]=low[j]+l;high[j+1]=high[j]+h;
    }
    auto seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << m << " " << l << "/" << S << " " << h << "/" << S << " seconds=" << seconds << "\n";
}
