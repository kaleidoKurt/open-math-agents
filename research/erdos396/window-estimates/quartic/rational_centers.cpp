// Enumerate every positive reduced s=u/v with v<=V for which at least
// three of s^2-2*c*s+D are rational squares, c in {+/-1,+/-29,+/-41}.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using I = std::int64_t;
using Wide = __int128_t;
constexpr std::array<int, 6> signs{1, -1, 29, -29, 41, -41};
constexpr int modulus = 65520;
std::array<bool, modulus> residue{};

bool is_square(Wide n) {
    if (n < 0 || !residue[static_cast<int>(n % modulus)]) return false;
    I w = static_cast<I>(std::sqrt(static_cast<long double>(n)));
    while (static_cast<Wide>(w)*w > n) --w;
    while (static_cast<Wide>(w+1)*(w+1) <= n) ++w;
    return static_cast<Wide>(w)*w == n;
}

std::map<int,int> factors(int n, const std::vector<int>& spf) {
    std::map<int,int> result;
    while (n > 1) {
        ++result[spf[n]];
        n /= spf[n];
    }
    return result;
}

std::vector<I> admissible_divisors(int constant, int v, const std::vector<int>& spf) {
    auto exponents = factors(constant,spf);
    for (auto [p,k] : factors(v,spf)) exponents[p] += 2*k;
    std::vector<I> divisors{1};
    for (auto [p,k] : exponents) {
        const auto previous = divisors;
        I power = 1;
        for (int j=1; j<=k; ++j) {
            power *= p;
            // If an odd p|v divided both factors, it would divide 2(u-cv).
            if (p!=2 && v%p==0 && j<k) continue;
            for (I b : previous) divisors.push_back(b*power);
        }
    }
    return divisors;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const int limit = std::atoi(argv[1]);
    if (limit < 1 || limit > 1000000) return 2;
    const int bound = std::max(limit,2520);
    std::vector<int> spf(bound+1);
    for (int p=2; p<=bound; ++p) if (!spf[p])
        for (int k=p; k<=bound; k+=p) if (!spf[k]) spf[k]=p;
    for (I i=0; i<modulus; ++i) residue[(i*i)%modulus]=true;
    for (int D : {-839,2521}) {
        std::uint64_t tested=0, triples=0, larger=0;
        for (int v=1; v<=limit; ++v) {
            for (int j=0; j<4; ++j) {
                int c=signs[j], delta=D-c*c;
                I product=static_cast<I>(delta)*v*v;
                for (I abs_first : admissible_divisors(std::abs(delta),v,spf)) {
                    for (int sign : {-1,1}) {
                        I left=sign*abs_first, right=product/left;
                        if (left+right<0 || (right-left)%2!=0) continue;
                        I u=static_cast<I>(c)*v+(right-left)/2;
                        if (u<=0 || std::gcd(u,static_cast<I>(v))!=1) continue;
                        ++tested;
                        Wide base=static_cast<Wide>(u)*u+static_cast<Wide>(D)*v*v;
                        Wide twice=2*static_cast<Wide>(u)*v;
                        std::vector<int> split;
                        for (int other : signs)
                            if (is_square(base-other*twice)) split.push_back(other);
                        // The first four signs meet every three-sign subset.
                        if (split.size()<3 || split.front()!=c) continue;
                        ++triples;
                        if (split.size()>=4) ++larger;
                        std::cout<<D<<' '<<u<<' '<<v<<" :";
                        for (int x : split) std::cout<<' '<<x;
                        std::cout<<'\n';
                    }
                }
            }
        }
        std::cerr<<"D="<<D<<", denominators <= "<<limit<<", rooted candidates "
                 <<tested<<", >=3 splits "<<triples<<", >=4 splits "<<larger<<'\n';
    }
}
