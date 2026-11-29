#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Z = std::uint64_t;
using Wide = __int128_t;
constexpr std::array<Z, 8> mods{8,9,5,11,13,17,19,23};
constexpr Z mandatory = 31870410;
constexpr Z bound = 10000000000000ULL;

bool local(Z d, Z h, Z k, Z m) {
    for (Z s=0; s<m; ++s) for (Z t=0; t<m; ++t)
        if (s*t%m == h && (s*s+d*t*t)%m == k) return true;
    return false;
}
bool excluded_units(Z m) {
    for (Z h=1; h<m; ++h) if (std::gcd(h,m)==1)
        for (Z k=0; k<m; ++k) if (local(193,h,k,m)
            && local(73,h,(k+12*h)%m,m)
            && local(73,h,(k+m-(12*h)%m)%m,m)) return false;
    return true;
}
bool allowed_squareclass(Z h, Z prime, bool square) {
    h %= prime;
    if (!h) return true;
    for (Z s=1; s<prime; ++s) if (s*s%prime == h) return square;
    return !square;
}
void check_squareclass(Z prime, bool square) {
    for (Z h=1; h<prime; ++h) if (!allowed_squareclass(h,prime,square)) {
        std::vector<bool> old(prime), center(prime);
        for (Z s=1; s<prime; ++s) for (Z t=1; t<prime; ++t)
            if (s*t%prime==h) {
                old[(s*s+73*t*t)%prime]=true;
                center[(s*s+193*t*t)%prime]=true;
            }
        for (Z k=0; k<prime; ++k)
            assert(!(center[k] && old[(k+12*h)%prime] && old[(k+prime-(12*h)%prime)%prime]));
    }
}
std::vector<Z> prime_powers(Z k, const std::vector<Z>& spf) {
    std::vector<Z> powers;
    for (Z p : {2,3,5,11,13,17,19,23}) {
        Z q=p;
        while (k%p==0) { q*=p; k/=p; }
        powers.push_back(q);
    }
    while (k>1) {
        Z p=spf[k], q=1;
        while (k%p==0) { q*=p; k/=p; }
        powers.push_back(q);
    }
    return powers;
}
int main() {
    for (Z m: mods) assert(excluded_units(m));
    for (auto [p,b]: std::array<std::pair<Z,bool>,4>{{{41,true},{89,false},{97,true},{137,true}}})
        check_squareclass(p,b);
    const Z maxk=bound/mandatory;
    std::vector<Z> spf(maxk+1);
    for (Z p=2; p<=maxk; ++p) if (spf[p]==0)
        for (Z j=p; j<=maxk; j+=p) if (spf[j]==0) spf[j]=p;
    Z admitted=0, checked=0, hits=0;
    for (Z k=1; k<=maxk; ++k) {
        const Z h=mandatory*k;
        if (!(allowed_squareclass(h,41,true) && allowed_squareclass(h,89,false) &&
              allowed_squareclass(h,97,true) && allowed_squareclass(h,137,true))) continue;
        ++admitted;
        std::vector<Z> divisors{1};
        for (Z q: prime_powers(k,spf)) {
            const auto size=divisors.size();
            for (std::size_t j=0; j<size; ++j) divisors.push_back(divisors[j]*q);
        }
        std::vector<Wide> old;
        for (Z s: divisors) {
            Wide t=h/s;
            old.push_back(Wide(s)*s+73*t*t);
        }
        std::sort(old.begin(),old.end());
        for (Z s: divisors) {
            ++checked;
            Wide t=h/s;
            Wide center=Wide(s)*s+193*t*t;
            if (std::binary_search(old.begin(),old.end(),center-12*Wide(h)) &&
                std::binary_search(old.begin(),old.end(),center+12*Wide(h))) {
                std::cout << "candidate h=" << h << " center divisor=" << s << "\n";
                ++hits;
            }
        }
    }
    std::cout << "denominator bound=" << bound << " mandatory multiples=" << maxk
              << " surviving four local characters=" << admitted
              << " center factorizations=" << checked << " hits=" << hits << "\n";
    return hits!=0;
}
