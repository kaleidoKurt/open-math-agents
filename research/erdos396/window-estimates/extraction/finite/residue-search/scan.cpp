#define main earlier_search_entry
#include "search.cpp"
#undef main
#include <map>

// Input is a 63-bit endpoint n. Output is the first offset at which the
// descending prefix fails, together with one exact deficient prime.
int main() {
    std::vector<unsigned> small_primes;
    for (unsigned p = 2; p <= 401; ++p) if (prime(p)) small_primes.push_back(p);
    U n;
    while (std::cin >> n) {
        if (n < 19 || n >= (U(1)<<63)) return 2;
        std::vector<unsigned> used(small_primes.size(),0);
        U bad = 0;
        unsigned j = 0;
        for (; j < 19 && !bad; ++j) {
            U rest = n-j;
            for (size_t k=0; k<small_primes.size(); ++k) {
                U p = small_primes[k];
                if (rest%p) continue;
                do { ++used[k]; rest/=p; } while (rest%p == 0);
                if (used[k] > static_cast<unsigned>(supply(n,p))) { bad=p; break; }
            }
            if (bad || rest == 1) continue;
            std::vector<U> factors;
            factor(rest,factors);
            std::sort(factors.begin(),factors.end());
            for (size_t k=0; k<factors.size();) {
                size_t end=k+1;
                while (end<factors.size() && factors[end]==factors[k]) ++end;
                if (end-k > static_cast<size_t>(supply(n,factors[k]))) {
                    bad=factors[k]; break;
                }
                k=end;
            }
        }
        std::cout << n << ' ' << (bad ? j-1 : 19) << ' ' << bad << '\n';
    }
}
