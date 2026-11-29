#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using U=uint64_t; using W=__uint128_t;
constexpr std::array<int,14> sh={-1,-11,-13,7,11,19,1,5,-5,-7,13,17,-17,-19};
constexpr std::array<int,7> roots={1,5,7,11,13,17,19};
constexpr U wheel=5*7*11*13*17*19;
U mul(U a,U b,U m){return W(a)*b%m;}
U modpow(U a,U b,U m){U v=1;for(;b;b>>=1,a=mul(a,a,m))if(b%2)v=mul(v,a,m);return v;}
bool prime(U n){
  if(n<2)return false;
  for(U p:{2,3,5,7,11,13,17,19,23,29,31,37})if(n%p==0)return n==p;
  U d=n-1;int s=0;while(d%2==0){d/=2;s++;}
  for(U a:{2,3,5,7,11,13,17,19,23,29,31,37}){
    if(a%n==0)continue;
    U x=modpow(a%n,d,n);if(x==1||x==n-1)continue;
    bool pass=false;for(int j=1;j<s;j++){x=mul(x,x,n);if(x==n-1){pass=true;break;}}
    if(!pass)return false;
  }
  return true;
}
U rho(U n){
  if(n%2==0)return 2;
  for(U c=1;;c++){
    auto step=[&](U x){return (mul(x,x,n)+c)%n;}; // n < 2^63
    U y=2,q=1,x=0,ys=0,g=1;
    for(U r=1;g==1&&r<(1ULL<<23);r*=2){
      x=y;for(U a=0;a<r;a++)y=step(y);
      for(U k=0;k<r&&g==1;k+=64){ys=y;for(U j=0;j<std::min<U>(64,r-k);j++){y=step(y);q=mul(q,x>y?x-y:y-x,n);}g=std::gcd(q,n);}
    }
    if(g==n){do{ys=step(ys);g=std::gcd(x>ys?x-ys:ys-x,n);}while(g==1);}
    if(g>1&&g<n)return g;
  }
}
void factor(U n,std::vector<U>& f){
  if(n==1)return;
  if(prime(n)){f.push_back(n);return;}
  U p=rho(n);factor(p,f);factor(n/p,f);
}
int supply(U n,U p){
  int ret=0;bool carry=false;
  while(n){U d=n%p;n/=p;carry=(2*d+carry>=p);ret+=carry;}
  return ret;
}
bool small(U n){
  for(U p:{2,3,5,7,11,13,17,19,23,29,31}){
    int d=0;for(U a=n,b=n-18;a;){a/=p;b/=p;d+=a-b;}
    if(d>supply(n,p))return false;
  }return true;
}
bool good(U q, const std::vector<int>& primes){
  U rem=q;
  for(auto p:primes){
    if(p>401)break;
    if(rem%p)continue;
    int e=0;do{rem/=p;e++;}while(rem%p==0);
    if(p>31&&supply(q,p)<e)return false;
  }
  std::vector<U> fac;
  factor(rem,fac);std::sort(fac.begin(),fac.end());
  for(size_t i=0,j;i<fac.size();i=j){for(j=i+1;j<fac.size()&&fac[i]==fac[j];j++){}
    if(supply(q,fac[i])<int(j-i))return false;}
  return true;
}
struct Prime{U p,inv;};
int main(int argc,char** argv){
  if(argc!=4)return 2;
  U low=std::stoull(argv[1]),high=std::stoull(argv[2]); // inclusive t range
  if(low<1||high>1230000000||low>high)return 2;
  const U stride=12*wheel,S=std::sqrt(12*high+30)+1;
  std::vector<char> is(S+1,1);std::vector<int> primes;std::vector<Prime> ps;
  for(U p=2;p<=S;p++)if(is[p]){for(U j=p*p;j<=S;j+=p)is[j]=0;primes.push_back(p);ps.push_back({p,stride%p?modpow(stride%p,p-2,p):0});}
  std::ifstream in(argv[3]);if(!in)return 2;U r=0,seen=0,surv=0,ns=0,nclass=0;int best=-1;
  std::array<U,19> hist{};std::array<U,15> stages{};
  while(in>>r){
    U t0=low+(r+wheel-low%wheel)%wheel;if(t0>high)continue;
    ++nclass;const U K=(high-t0)/wheel+1,x0=12*t0+11;
    std::vector<char> alive(K,1);std::vector<U> rem(K),base(K);
    for(U k=0;k<K;k++){U x=x0+stride*k;base[k]=(W(x)*x-1)/24;}
    seen+=K;stages[0]+=K;
    for(int h=0;h<int(sh.size());h++){
      U z=x0+sh[h];int j=std::abs(sh[h]);int i=(j*j-1)/24;
      for(U k=0;k<K;k++)rem[k]=z+stride*k;
      for(auto [p,inv]:ps){
        U start=0,step=1;
        if(inv){start=(p-z%p)%p*inv%p;step=p;}
        else if(z%p)continue;
        for(U k=start;k<K;k+=step){
          if(!alive[k])continue;
          int e=0;do{rem[k]/=p;e++;}while(rem[k]%p==0);
          if(p>31&&supply(base[k]-i,p)<e)alive[k]=0;
        }
      }
      U left=0;for(U k=0;k<K;k++)if(alive[k]){
        if(rem[k]>1&&supply(base[k]-i,rem[k])<1)alive[k]=0;
        else left++;
      }
      stages[h+1]+=left;if(left==0)break;
    }
    for(U k=0;k<K;k++)if(alive[k]){
      surv++; U t=t0+k*wheel,n=base[k];bool sm[3];int sums=0;
      for(int l=0;l<3;l++){sm[l]=small(n+l);sums+=sm[l];}ns+=sums;
      if(!sums)continue;
      bool mask[20]{};
      for(auto j:roots)mask[2+(j*j-1)/24]=true;
      for(int i=-2;i<=17;i++)if(!mask[i+2])mask[i+2]=good(n-i,primes);
      for(int l=0;l<3;l++)if(sm[l]){
        int cnt=0;for(int i=-l;i<=17-l;i++)cnt+=mask[i+2];hist[cnt]++;
        if(cnt>=best&&cnt>=13){
          std::cout<<"near "<<cnt<<" "<<t<<" "<<n+l<<" shift "<<l<<" missing";
          for(int i=-l;i<=17-l;i++)if(!mask[i+2])std::cout<<" "<<i+l;
          std::cout<<std::endl;best=cnt;
        }
      }
    }
  }
  std::cout<<"classes "<<nclass<<" t "<<seen<<" split_surv "<<surv<<" small_endpoints "<<ns<<"\nstages";
  for(auto a:stages)std::cout<<" "<<a;
  std::cout<<"\nhist";for(auto a:hist)std::cout<<" "<<a;std::cout<<"\n";
  return 0;
}
