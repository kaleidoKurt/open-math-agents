// Independent checker for the two maps p -> 2p-1 and p -> 32p-1.
// Run this program on a 64-bit machine with at least 6 GB available.
// It uses the reverse maps, includes the residue -1, changes the prime
// order and computes SCCs by two DFS passes (Kosaraju's algorithm).
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

using Edges = std::array<int, 2>;
using Integers = std::vector<int>;
constexpr int missing = -1;
constexpr uint8_t invalidResidue = 255;

struct Graph {
    std::vector<Edges> destination;
    std::vector<Edges> word;
};

// Entries 0,1,2 represent the empty word, jump 1 and jump 5.
class WordTable {
    std::vector<Edges> entries = {{0,0}, {0,0}, {0,0}};
    std::unordered_map<uint64_t,int> concatenations;

public:
    int concatenate(int first, int second) {
        if (first == 0) return second;
        if (second == 0) return first;
        const uint64_t key = (uint64_t(first) << 32) | uint32_t(second);
        auto result = concatenations.emplace(key, entries.size());
        if (result.second) entries.push_back({first, second});
        return result.first->second;
    }

    size_t size() const { return entries.size(); }

    // For every word and every nonzero residue x, read the word backwards
    // along a prime ray. A step u sends x to (x+1)/2^u in F_q.
    // Its entry is invalid if any intermediate residue becomes zero.
    std::vector<uint8_t> reverseActions(int q) const {
        const int width = q-1;
        std::vector<uint8_t> table(entries.size()*width, invalidResidue);
        const int half = (q+1)/2;
        int inverse32 = 1;
        for (int k=0; k<5; ++k) inverse32 = inverse32*half%q;
        for (int x=1; x<q; ++x) {
            table[x-1] = x-1;
            for (int j=0; j<2; ++j) {
                const int image = (x+1)*(j==0 ? half : inverse32)%q;
                if (image) table[size_t(j+1)*width+x-1] = image-1;
            }
        }
        for (size_t id=3; id<entries.size(); ++id) {
            const auto [first, second] = entries[id];
            const auto *f = table.data()+size_t(first)*width;
            const auto *g = table.data()+size_t(second)*width;
            auto *out = table.data()+id*width;
            for (int x=0; x<width; ++x)
                if (f[x]!=invalidResidue) out[x] = g[f[x]];
        }
        return table;
    }
};

std::vector<Edges> lift(const Graph &g, const WordTable &words, int q) {
    const auto actions = words.reverseActions(q);
    const int width = q-1;
    std::vector<Edges> result(g.destination.size()*width);
    for (int v=0; v<int(g.destination.size()); ++v) {
        for (int j=0; j<2; ++j) {
            const auto *f = actions.data()+size_t(g.word[v][j])*width;
            for (int x=0; x<width; ++x)
                result[v*width+x][j] = f[x] == invalidResidue
                    ? missing : g.destination[v][j]*width + f[x];
        }
    }
    return result;
}

struct TrimmedGraph {
    std::vector<Edges> edges;
    Integers original;
};

// A vertex on a directed cycle has both an incoming and an outgoing edge
// on that cycle. Each round therefore retains every directed cycle.
// Stopping before all transient vertices have been removed is harmless.
TrimmedGraph trim(std::vector<Edges> edges) {
    const int n = edges.size();
    std::vector<uint8_t> alive(n,1), incidence(n);
    int count = n;
    for (int round=0; round<80; ++round) {
        std::fill(incidence.begin(),incidence.end(),0);
        for (int u=0; u<n; ++u) if (alive[u]) {
            for (int v : edges[u]) if (v!=missing && alive[v]) {
                incidence[u] |= 1;
                incidence[v] |= 2;
            }
        }
        const int previous = count;
        count = 0;
        for (int u=0; u<n; ++u) {
            alive[u] = incidence[u] == 3;
            count += alive[u];
        }
        if (count==previous || (round>=18 && previous-count<count/300)) break;
    }
    incidence = {};
    Integers index(n,missing), original;
    original.reserve(count);
    for (int u=0; u<n; ++u) if (alive[u]) {
        index[u] = original.size();
        original.push_back(u);
    }
    for (int i=0; i<count; ++i) {
        const Edges old = edges[original[i]];
        for (int j=0; j<2; ++j)
            edges[i][j] = old[j]==missing ? missing : index[old[j]];
    }
    edges.resize(count);
    edges.shrink_to_fit();
    return {std::move(edges),std::move(original)};
}

Integers components(const std::vector<Edges> &edges) {
    const int n = edges.size();
    Integers finished, stack;
    finished.reserve(n);
    std::vector<bool> seen(n,false);
    for (int start=0; start<n; ++start) if (!seen[start]) {
        seen[start] = true;
        stack.push_back(3*start);
        while (!stack.empty()) {
            const int v = stack.back()/3, index = stack.back()%3;
            if (index==2) {
                stack.pop_back();
                finished.push_back(v);
            } else {
                ++stack.back();
                const int next = edges[v][index];
                if (next!=missing && !seen[next]) {
                    seen[next]=true;
                    stack.push_back(3*next);
                }
            }
        }
    }

    Integers offsets(n+1,0);
    for (const auto &out : edges) for (int v : out)
        if (v!=missing) ++offsets[v+1];
    std::partial_sum(offsets.begin(),offsets.end(),offsets.begin());
    Integers incoming(offsets.back());
    {
        auto cursor = offsets;
        for (int u=0; u<n; ++u) for (int v : edges[u])
            if (v!=missing) incoming[cursor[v]++] = u;
    }
    Integers component(n,missing);
    int id = 0;
    for (auto it=finished.rbegin(); it!=finished.rend(); ++it) {
        if (component[*it]!=missing) continue;
        component[*it] = id;
        stack.push_back(*it);
        while (!stack.empty()) {
            const int u=stack.back();
            stack.pop_back();
            for (int k=offsets[u]; k<offsets[u+1]; ++k) {
                const int v=incoming[k];
                if (component[v]==missing) {
                    component[v]=id;
                    stack.push_back(v);
                }
            }
        }
        ++id;
    }
    return component;
}

// Delete strict increases in component number. An edge inside an SCC
// can recur; a strict increase can be used only finitely often.
// Components with two choices are represented by their branching vertices.
// Each edge of the smaller graph stores its complete original word.
Graph contract(TrimmedGraph g, const Graph &previous, int q, WordTable &words) {
    const int n = g.edges.size();
    auto id = components(g.edges);
    Integers target(n,missing);
    int branches = 0;
    for (int u=0; u<n; ++u) {
        for (auto &v : g.edges[u]) if (v!=missing) {
            if (id[v]<id[u]) throw std::logic_error("invalid component ordering");
            if (id[v]!=id[u]) v=missing;
        }
        if (g.edges[u][0]!=missing && g.edges[u][1]!=missing) target[u]=branches++;
    }
    id = {};
    Graph out;
    out.destination.resize(branches);
    out.word.resize(branches);
    Integers suffix(n,0), path;
    auto edgeWord = [&](int u,int j) { return previous.word[g.original[u]/(q-1)][j]; };
    for (int u=0; u<n; ++u) {
        if (g.edges[u][0]==missing || g.edges[u][1]==missing) continue;
        for (int j=0; j<2; ++j) {
            const int first = g.edges[u][j];
            int v = first;
            while (target[v]==missing) {
                path.push_back(v);
                const auto &step = g.edges[v];
                v = std::max(step[0],step[1]);
                if (v==missing || path.size()>size_t(n))
                    throw std::logic_error("path from an SCC branch did not reach a branch");
            }
            const int dest = target[v];
            while (!path.empty()) {
                const int x = path.back();
                path.pop_back();
                const int letter = g.edges[x][0]==missing ? 1 : 0;
                suffix[x] = words.concatenate(edgeWord(x,letter),suffix[v]);
                target[x] = dest;
                v = x;
            }
            out.destination[target[u]][j] = dest;
            out.word[target[u]][j] = words.concatenate(edgeWord(u,j),suffix[first]);
        }
    }
    return out;
}

int main() {
    Graph g{{{0,0}},{{1,2}}};
    WordTable words;
    constexpr std::array<int,10> primes{7,13,17,11,19,29,23,31,37,41};
    for (const int q : primes) {
        const auto start=std::chrono::steady_clock::now();
        const size_t candidates = g.destination.size()*(q-1);
        auto core=trim(lift(g,words,q));
        const size_t coreSize=core.edges.size();
        g=contract(std::move(core),g,q,words);
        std::chrono::duration<double> elapsed=std::chrono::steady_clock::now()-start;
        std::cout << "q=" << q << " lifted=" << candidates << " after_trim=" << coreSize
                  << " recurrent_forks=" << g.destination.size() << " word_entries=" << words.size()
                  << " seconds=" << elapsed.count() << std::endl;
    }
    if (!g.destination.empty()) return EXIT_FAILURE;
    std::cout << "NO RECURRENT FORKS" << std::endl;
    return EXIT_SUCCESS;
}
