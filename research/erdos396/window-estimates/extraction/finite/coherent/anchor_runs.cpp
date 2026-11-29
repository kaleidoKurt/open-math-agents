#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

// Segment in b. Factor m = 2b+1, and test every exact prime-power divisor.
int main(int argc, char** argv) {
    using I = std::int64_t;
    I limit = argc == 2 ? std::atoll(argv[1]) : 10'000'000;
    if (limit < 1 || limit > 1'000'000'000) return 2;
    I root = static_cast<I>(std::sqrt(2*limit+1));
    while ((root+1)*(root+1) <= 2*limit+1) ++root;
    std::vector<int> primes;
    for (int p=3; p<=root; p+=2) {
        bool prime = true;
        for (int d: primes) {
            if (I(d)*d > p) break;
            if (p%d == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(p);
    }
    I count = 0, run = 0, record = 0;
    for (I lo=1; lo<=limit; lo+=65536) {
        I hi = std::min(lo+65536, limit+1);
        std::vector<I> rest(hi-lo);
        std::vector<bool> good(hi-lo, true);
        for (I b=lo; b<hi; ++b) rest[b-lo] = 2*b+1;
        for (int p: primes) {
            if (I(p)*p > 2*(hi-1)+1) break;
            I first = lo+((p-1)/2-lo%p+p)%p;
            for (I b=first; b<hi; b+=p) {
                I t = 2*b+1;
                int e = 0;
                do { t/=p; rest[b-lo]/=p; ++e; } while (t%p == 0);
                if (!good[b-lo]) continue;
                for (t/=p; t>0 && e>0; t/=p) e -= int(t%2);
                if (e>0) good[b-lo]=false;
            }
        }
        for (I b=lo; b<hi; ++b) {
            // Any residual prime exceeds sqrt(2b+1), hence fails.
            if (rest[b-lo]>1 || !good[b-lo]) { run=0; continue; }
            ++count;
            if (++run > record) {
                record=run;
                std::cout << "width " << record << " first start " << b+1-record << '\n';
            }
        }
    }
    std::cout << "checked 1.." << limit << ", good " << count << '\n';
}
