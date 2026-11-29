#define main earlier_search_entry
#include "search.cpp"
#undef main
#include <set>

// Generate independently checkable Lucas certificates for all primes used,
// and exact factorizations needed to prove every earlier offset in each row.
constexpr U trial_limit = 1000000;
std::set<U> certified, factored;
std::vector<unsigned> trial;

std::vector<U> complete_factors(U n) {
    std::vector<U> f;
    for (U q:trial)
        while (n%q==0) { f.push_back(q); n/=q; }
    factor(n,f);
    std::sort(f.begin(),f.end());
    return f;
}

void proof(U p) {
    if (p<=trial_limit || !certified.insert(p).second) return;
    auto f=complete_factors(p-1);
    auto distinct=f;
    distinct.erase(std::unique(distinct.begin(),distinct.end()),distinct.end());
    for (auto q:distinct) proof(q);
    U a=2;
    for (; a<p; ++a) {
        if (modpow(a,p-1,p)!=1) continue;
        bool ok=true;
        for (auto q:distinct) {
            U y=modpow(a,(p-1)/q,p);
            if (std::gcd(y+p-1,p)!=1) { ok=false; break; }
        }
        if (ok) break;
    }
    if (a>=p) std::exit(3);
    std::cout<<"p "<<p<<' '<<a;
    for (auto q:f) std::cout<<' '<<q;
    std::cout<<'\n';
}

int main() {
    for (unsigned p=2;p<=401;++p) if (prime(p)) trial.push_back(p);
    U n,p; unsigned w;
    while (std::cin>>n>>w>>p) {
        if (p) proof(p);
        for (unsigned j=0;j<w;++j) {
            U m=n-j;
            if (!factored.insert(m).second) continue;
            auto f=complete_factors(m);
            for (auto q:f) proof(q);
            std::cout<<"f "<<m;
            for (auto q:f) std::cout<<' '<<q;
            std::cout<<'\n';
        }
    }
}
