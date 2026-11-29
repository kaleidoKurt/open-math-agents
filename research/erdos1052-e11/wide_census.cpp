// Wider supplier bound at scale 4 with the conservative two-base Lean filter.
// Exhaustive integer search for the two reduced exponent-eleven balances in PR #43647.
// Build with a C++17 compiler and GMP. Run with "present" or "absent", a partition,
// and an optional maximum number of states. A limit or an unresolved leaf is reported.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Integer = mpz_class;
using Partition = std::array<unsigned, 6>;
using Mask = std::uint32_t;
#ifndef CENSUS_MIN_EXPONENT
#define CENSUS_MIN_EXPONENT 262
#endif
static_assert(CENSUS_MIN_EXPONENT > 0, "The threshold exponent must be positive");
const Integer threshold = Integer(1) << CENSUS_MIN_EXPONENT;

struct State {
    std::vector<Integer> unsupplied;
    Partition remaining;
    Integer denominator;
    unsigned twos;
    Integer first_possible;
};

struct Candidate {
    Integer prime;
    Integer odd_part;
    unsigned twos;
    unsigned threes;
    Mask consumed;
};

struct Fraction {
    Integer numerator;
    Integer denominator;
    void include_path(const Integer& lower) {
        numerator *= lower + 1;
        denominator *= lower - 1;
    }
};

struct Totals {
    unsigned long long states = 0, expanded = 0, insufficient = 0, empty = 0, outside = 0;
    unsigned long long exact_terminals = 0, unresolved_windows = 0, socket_limit = 0;
    bool truncated = false;
    unsigned greatest_depth = 0;
    Integer greatest_prime = 0, greatest_horizon = 0;
};

Fraction mersenne_tail(const Integer& first) {
    const std::array<unsigned long, 9> known{
        3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951UL
    };
    if (first > known.back()) {
        const Integer next_power = Integer(1) << mpz_sizeinbase(first.get_mpz_t(), 2);
        return {next_power, next_power - 4};
    }
    const Integer base = Integer(1) << 60;
    Fraction result{base, base - 1};
    for (auto prime : known) if (prime >= first) result.include_path(Integer(prime));
    return result;
}

class Census {
public:
    Census(bool contains_37, unsigned long long limit)
        : state_limit(limit), fixed{5,7,11,17,19,43,67,83,257,331,661} {
        fixed.push_back(37);
        if (!contains_37) {
            fixed.push_back(23);
            fixed.push_back(31);
        }
        std::sort(fixed.begin(), fixed.end());
    }

    void visit(const State& state, unsigned depth = 0) {
        if (totals.states == state_limit) {
            totals.truncated = true;
            return;
        }
        ++totals.states;
        totals.greatest_depth = std::max(totals.greatest_depth, depth);
        const Integer last = state.first_possible - 1;
        if (last > totals.greatest_prime) totals.greatest_prime = last;

        unsigned recipients = 0;
        for (auto count : state.remaining) recipients += count;
        const Integer numerator = Integer(1) << state.twos;
        const Integer difference = 2 * state.denominator - numerator;
        if (difference <= 0) {
            ++totals.outside;
            return;
        }
        if (difference == 2 && recipients == 0) ++totals.exact_terminals;
        const Integer gap = threshold * difference - numerator;
        if (gap <= 0) {
            ++totals.unresolved_windows;
            return;
        }
        const unsigned long paths = state.unsupplied.size() + recipients;
        const Integer scaled = (2 * paths + 4) * 2 * threshold * state.denominator;
        const Integer horizon = (scaled + gap - 1) / gap + 1;
        if (horizon > totals.greatest_horizon) totals.greatest_horizon = horizon;
        const Integer weight_floor = numerator / difference + 1;
        const Integer lower = std::max(state.first_possible, weight_floor);
        if (lower > horizon) {
            ++totals.outside;
            return;
        }
        if (state.unsupplied.size() > 24) {
            ++totals.socket_limit;
            return;
        }
        const Integer scan = 4*horizon;
        if (scan+1 >= (Integer(1)<<128)) { ++totals.unresolved_windows; return; }
        const auto choices = candidates(state, lower, scan);
        if (choices.empty()) {
            ++totals.empty;
            return;
        }
        const Fraction cap = remaining_weight(state, choices, scan);
        if (numerator * cap.numerator * (threshold + 1) <
            state.denominator * cap.denominator * (2 * threshold)) {
            ++totals.insufficient;
            return;
        }

        ++totals.expanded;
        for (std::size_t index=0; index<choices.size(); ++index) {
            const auto& choice = choices[index];
            if (choice.prime>horizon) break;
            if (index) {
                const std::vector<Candidate> suffix(choices.begin()+index,choices.end());
                const Fraction rest = remaining_weight(state,suffix,scan);
                if (numerator*rest.numerator*(threshold+1) < state.denominator*rest.denominator*(2*threshold)) break;
            }
            State next{{}, state.remaining, 0, state.twos + choice.twos, choice.prime + 1};
            if (choice.threes > 0) --next.remaining[choice.threes];
            for (unsigned i = 0; i < state.unsupplied.size(); ++i) {
                if (!(choice.consumed & (Mask(1) << i))) next.unsupplied.push_back(state.unsupplied[i]);
            }
            next.unsupplied.push_back(choice.prime);
            mpz_divexact(next.denominator.get_mpz_t(), state.denominator.get_mpz_t(),
                         choice.odd_part.get_mpz_t());
            next.denominator *= choice.prime;
            visit(next, depth + 1);
            if (totals.truncated) return;
        }
    }

    Totals totals;

private:
    unsigned long long state_limit;
    std::vector<unsigned long> fixed;
    std::unordered_map<unsigned long, bool> primality;

    bool conservative(const Integer& p) {
        for (unsigned long d : {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53})
            if (d<p && mpz_divisible_ui_p(p.get_mpz_t(),d)) return false;
        const Integer exp=p-1;
        for (unsigned long d : {2,3}) {
            if (d>=p) continue;
            Integer rem, base=d;
            mpz_powm(rem.get_mpz_t(),base.get_mpz_t(),exp.get_mpz_t(),p.get_mpz_t());
            if (rem!=1) return false;
        }
        return true;
    }
    bool possible_prime(const Integer& p) {
        if (!p.fits_ulong_p()) return conservative(p);
        const auto k=p.get_ui();
        if (std::binary_search(fixed.begin(),fixed.end(),k)) return false;
        const auto hit=primality.find(k);
        if (hit!=primality.end()) return hit->second;
        return primality.emplace(k,conservative(p)).first->second;
    }
    std::vector<Candidate> candidates(const State& state, const Integer& lower,
                                      const Integer& horizon) {
        struct Product { Integer value; Mask used; };
        std::vector<Product> products{{1, 0}};
        const Integer ceiling = horizon + 1;
        for (unsigned i = 0; i < state.unsupplied.size(); ++i) {
            const auto prior = products.size();
            for (std::size_t j = 0; j < prior; ++j) {
                Integer value = products[j].value * state.unsupplied[i];
                if (2 * value <= ceiling) products.push_back({value, products[j].used | (Mask(1) << i)});
            }
        }
        std::vector<Candidate> result;
        for (const auto& product : products) {
            Integer odd = product.value;
            for (unsigned threes = 0; threes < state.remaining.size(); ++threes, odd *= 3) {
                if (2 * odd > ceiling) break;
                if (threes > 0 && state.remaining[threes] == 0) continue;
                const Integer base = 2 * odd;
                const Integer quotient = lower / base;
                unsigned shift = quotient == 0 ? 0 : mpz_sizeinbase(quotient.get_mpz_t(), 2);
                for (Integer term = base << shift; term <= ceiling; term *= 2, ++shift) {
                    const Integer prime = term - 1;
                    if (possible_prime(prime)) result.push_back({prime, odd, shift + 1, threes, product.used});
                }
            }
        }
        std::sort(result.begin(), result.end(), [](const Candidate& a, const Candidate& b) {
            return a.prime < b.prime;
        });
        return result;
    }

    Fraction remaining_weight(const State& state, const std::vector<Candidate>& choices,
                              const Integer& horizon) const {
        const Integer& first = choices.front().prime;
        Fraction result = mersenne_tail(first);
        for (unsigned i = 0; i < state.unsupplied.size(); ++i) {
            const auto& child = state.unsupplied[i];
            Integer supplier = 2 * child - 1;
            const Integer beyond = horizon + 1;
            supplier = std::max(supplier, beyond);
            for (const auto& choice : choices) {
                if (choice.consumed & (Mask(1) << i)) {
                    supplier = std::min(supplier, choice.prime);
                    break;
                }
            }
            const Integer additional_child = 2 * child * first - 1;
            result.include_path(std::min(supplier, additional_child));
        }
        Integer power_of_three = 1;
        for (unsigned j = 1; j < state.remaining.size(); ++j) {
            power_of_three *= 3;
            unsigned unused = state.remaining[j];
            for (const auto& choice : choices) {
                if (!unused) break;
                if (choice.consumed == 0 && choice.threes == j) {
                    result.include_path(choice.prime);
                    --unused;
                }
            }
            const Integer beyond = horizon + 1, minimum = 2 * power_of_three - 1;
            for (unsigned i = 0; i < unused; ++i) result.include_path(std::max(beyond, minimum));
        }
        return result;
    }
};

int main(int argc, char** argv) {
    if (argc < 3 || argc > 4) {
        std::cerr << "Usage: branch-census present|absent PARTITION [STATE-LIMIT]\n";
        return 2;
    }
    const std::string branch = argv[1], pattern = argv[2];
    if (branch != "present" && branch != "absent" && branch != "pair") return 2;
    const bool contains_37 = branch != "absent";
    Partition parts{};
    unsigned total = 0;
    for (char digit : pattern) {
        if (digit < '1' || digit > '5') return 2;
        const unsigned amount = digit - '0';
        ++parts[amount];
        total += amount;
    }
    if (total != (branch=="pair" ? 3U : contains_37 ? 5U : 4U)) return 2;
    unsigned long long limit = std::numeric_limits<unsigned long long>::max();
    if (argc == 4) {
        const std::string word = argv[3];
        if (word.empty() || word.find_first_not_of("0123456789") != std::string::npos) return 2;
        try { limit = std::stoull(word); } catch (const std::exception&) { return 2; }
    }
    Census search(contains_37, limit);
    State root = contains_37 ? State{{37}, parts, 2310687, 22, 4}
                             : State{{19,23,31}, parts, 282007899, 29, 4};
    if (branch=="pair") root=State{{37,23,47},parts,277539183,29,48};
    search.visit(root);
    const auto& x = search.totals;
    const bool exhausted = !(x.truncated || x.exact_terminals || x.unresolved_windows || x.socket_limit);
    std::cout << "branch=" << branch << " partition=" << pattern << " exhausted=" << exhausted
              << " states=" << x.states << " expanded=" << x.expanded << " bounded=" << x.insufficient
              << " empty=" << x.empty << " outside=" << x.outside
              << " truncated=" << x.truncated << " terminals=" << x.exact_terminals
              << " windows=" << x.unresolved_windows << " socket_limit=" << x.socket_limit
              << " max_depth=" << x.greatest_depth << " max_prime=" << x.greatest_prime
              << " max_horizon=" << x.greatest_horizon << '\n';
    return exhausted ? 0 : 1;
}
