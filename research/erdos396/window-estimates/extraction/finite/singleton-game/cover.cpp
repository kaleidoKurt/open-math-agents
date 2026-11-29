#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

int carries(int n, int p) {
    int c=0, total=0;
    while (n) {
        c=(2*(n%p)+c >= p);
        total+=c;
        n/=p;
    }
    return total;
}

int ord(int n, int p) {
    int e=0;
    while (n%p==0) {n/=p; ++e;}
    return e;
}

int main(int argc, char** argv) {
    int N = argc>1 ? std::atoi(argv[1]) : 100000;
    if (N < 3 || N>100000000) return 1;
    std::vector<bool> take(2*N+5,true);
    for (int i=2;i<=2*N+3;++i) if(take[i] && 1LL*i*i<=2*N+3) {
        for(int j=i*i;j<=2*N+3;j+=i) take[j]=false;
    }
    std::vector<int> fail(N+3), prime{0}, anchor{0};
    int p=1, last=0;
    for(int t=0;t+2<=N;++t) {
        if(fail[t] || fail[t+1] || fail[t+2]) continue;
        do {p+=2;} while(!take[p]);
        int h=t+2-(p+1)/2;
        if(h<0) {
            std::cout<<"greedy stops at first triple beginning "<<t<<" next prime "<<p<<'\n';
            return 2;
        }
        ++last; prime.push_back(p); anchor.push_back(h);
        for(int s=t+2,m=0;s<=N;s+=p,++m) {
            if(carries(m,p) < 1+ord(2*m+1,p)) fail[s]=last;
        }
    }
    for(int t=0;t+2<=N;++t) assert(fail[t] || fail[t+1] || fail[t+2]);
    if(argc>2) {std::ofstream file(argv[2]); for(int i=1;i<=last;++i) file<<prime[i]<<" "<<anchor[i]<<'\n';}
    std::cout<<"N "<<N<<" primes "<<last<<" max prime "<<p<<" failed sites "
      <<std::count_if(fail.begin(),fail.end(),[](int x){return x!=0;})<<'\n';
}
