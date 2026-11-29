#include <algorithm>
#include <array>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>

constexpr int H=220;
using Bits=std::bitset<H+1>;
struct Choice {int p,h; Bits starts;};
std::array<std::vector<Choice>,H+1> choices;
std::array<bool,2*H+6> used{};
std::vector<std::pair<int,int>> path,best;
long long nodes;
int far;

bool prime(int p){for(int i=2;i*i<=p;++i)if(p%i==0)return false;return p>=2;}
int order(int n,int p){int v=0;while(n%p==0){n/=p;++v;}return v;}
int factorial(int n,int p){int v=0;while(n){n/=p;v+=n;}return v;}

void search(int available,int first,Bits mask){
    ++nodes;
    while(first<=H && mask[first]) ++first;
    if (first>H) {std::cerr<<"increase H\n";std::exit(2);}
    if (first>far){far=first;best=path;}
    if (!available) return;
    for (const auto &c: choices[first]) if (!used[c.p]){
        used[c.p]=true; path.emplace_back(c.p,c.h);
        search(available-1,first+1,mask|c.starts);
        path.pop_back(); used[c.p]=false;
    }
}

int main(int argc,char**argv){
    for(int p=3;p<=2*H+3;p+=2) if(prime(p)){
        for(int h=0;h<=H+1;++h){
            Bits mask;
            for(int s=h+1;s<=H+2;++s){
                int b=s-h-1;
                if (order(2*b+1,p)>factorial(2*b,p)-2*factorial(b,p))
                    for(int t=std::max(0,s-2);t<=std::min(s,H);++t) mask.set(t);
            }
            for(int t=0;t<=H;++t) if(mask[t])choices[t].push_back({p,h,mask});
        }
    }
    for(int r=1;r<argc;++r){
        nodes=0;far=0;best.clear();search(std::atoi(argv[r]),0,Bits{});
        std::cout<<argv[r]<<" first guaranteed triple start at most "<<far<<" nodes "<<nodes<<" choices";
        for(auto [p,h]:best) std::cout<<" ("<<p<<","<<h<<")";
        std::cout<<std::endl;
    }
}
