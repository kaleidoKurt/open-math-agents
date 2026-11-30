// Enumerate primitive two-fiber charts through the height given on the command line.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using Integer = std::int64_t;
using Wide = __int128_t;

struct PairLevels {
    int first, second, denominator;
};
constexpr std::array<PairLevels, 4> levels = {{{2, 3, 1}, {-1, 2, 1},
                                              {1, 3, 2}, {1, 2, 3}}};

int residue(int a, int p) {
    int r = a % p;
    return r < 0 ? r + p : r;
}

class LocalTest {
    int prime;
    std::vector<int> quotients;
    std::vector<unsigned char> allowed;
public:
    explicit LocalTest(int p) : prime(p), quotients(p*p), allowed(p*p) {
        for (int h = 1; h < p; ++h)
            for (int i = 0; i < p; ++i)
                quotients[h*p + (i*h)%p] = i;
        for (int d = 0; d < p; ++d) {
            for (int e = 0; e < p; ++e) {
                int m = residue(e*e-d*d+3, p);
                int r = residue(m+2*d, p), s = residue(m-2*d, p);
                int c = residue(4*(4-r)*(4-s), p);
                std::vector<bool> image(p);
                for (int z = 0; z < p; ++z)
                    image[residue(z*(z-r)*(z-s),p)] = true;
                unsigned char mask = 0;
                for (std::size_t j = 0; j < levels.size(); ++j) {
                    const auto [a,b,den] = levels[j];
                    int unit = quotients[den*p+c];
                    if (image[residue(a*unit,p)] && image[residue(b*unit,p)])
                        mask |= 1 << j;
                }
                allowed[d*p+e] = mask;
            }
        }
    }
    int mask(int d, int e, int h) const {
        int u = h % prime;
        if (u == 0) return 15;
        int a = quotients[u*prime+d%prime], b = quotients[u*prime+e%prime];
        return allowed[a*prime+b];
    }
};

Integer sqrt_floor(Integer a) {
    Integer k = static_cast<Integer>(std::sqrt(static_cast<long double>(a)));
    while (Wide(k+1)*(k+1) <= a) ++k;
    while (Wide(k)*k > a) --k;
    return k;
}

std::set<Integer> integer_roots(Integer a, Wide b) {
    auto f = [a](Integer x) { return Wide(x)*(Wide(x)*x-a); };
    Integer bottom = sqrt_floor(a/3);
    if (f(bottom+1) < f(bottom)) ++bottom;
    Integer cap = 3*sqrt_floor(a)+6;
    while (f(cap) < std::max(b,-b)) cap *= 2;
    std::set<Integer> roots;
    for (int sign : {-1,1}) {
        Wide target = sign*b;
        for (int direction : {-1,1}) {
            Integer lo = direction < 0 ? 0 : bottom;
            Integer hi = direction < 0 ? bottom : cap;
            if (direction*(target-f(lo)) < 0 || direction*(f(hi)-target) < 0) continue;
            while (lo < hi) {
                Integer mid = lo+(hi-lo)/2;
                if (direction*(f(mid)-target) < 0) lo = mid+1;
                else hi = mid;
            }
            if (f(lo) == target) roots.insert(sign*lo);
        }
    }
    return roots;
}

int main(int argc, char** argv) {
    int bound = argc==2 ? std::atoi(argv[1]) : 550;
    if (bound < 1 || bound > 2000) return 1;
    std::vector<LocalTest> sieve;
    for (int p : {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97})
        sieve.emplace_back(p);
    Integer primitive = 0, tested = 0, pairs = 0;
    for (Integer h = 1; h <= bound; ++h) {
        for (Integer d = 0; d <= bound; ++d) {
            Integer common = std::gcd(d,h);
            for (Integer e = 0; e <= bound; ++e) {
                if (std::gcd(common,e) != 1) continue;
                ++primitive;
                int mask = 15;
                for (const auto& check : sieve) {
                    mask &= check.mask(d,e,h);
                    if (!mask) break;
                }
                if (!mask) continue;
                Integer H=4*h*h, M=e*e-d*d+3*h*h, R=M+2*d*h, S=M-2*d*h;
                Wide C=Wide(H)*(H-R)*(H-S);
                if (C==0) continue;
                ++tested;
                Integer A=3*(M*M+12*d*d*h*h);
                Wide B=2*Wide(M)*(Wide(M)*M-36*Wide(d)*d*h*h);
                for (std::size_t j=0; j<levels.size(); ++j) {
                    if (!(mask & (1<<j))) continue;
                    const auto [a,b,den] = levels[j];
                    Wide k=27*C;
                    if (k*a%den || k*b%den) continue;
                    auto left=integer_roots(A,k*a/den-B);
                    auto right=integer_roots(A,k*b/den-B);
                    if (left.empty() || right.empty()) continue;
                    ++pairs;
                    std::cout << "pair " << j << ' ' << d << ' ' << e << ' ' << h
                              << ' ' << *left.begin() << ' ' << *right.begin() << '\n';
                }
            }
        }
    }
    std::cout << "bound " << bound << ", primitive " << primitive << ", tested " << tested
              << ", charts " << pairs << '\n';
}
