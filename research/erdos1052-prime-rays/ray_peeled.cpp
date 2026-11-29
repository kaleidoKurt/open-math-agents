#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <unordered_map>
#include <vector>
using Vec=std::vector<int>;
using Pair=std::array<int,2>;
struct Words{
 std::vector<Pair> node={{0,0},{0,0},{0,0}};
 std::unordered_map<uint64_t,int> dict;
 int join(int x,int y){
   if(!y)return x;
   uint64_t k=(uint64_t(uint32_t(x))<<32)|uint32_t(y);
   auto it=dict.find(k);if(it!=dict.end())return it->second;
   int id=node.size();dict[k]=id;node.push_back({x,y});return id;
 }
 std::vector<uint8_t> trans(int q){
   int t=q-2;std::vector<uint8_t> tr(node.size()*t,255);
   for(int x=0;x<t;x++){
     tr[x]=x;
     for(int i=1;i<=2;i++){int v=(((i==1?2:32)*(x+1)-1)%q)-1;
       if(v>=0&&v<t)tr[i*t+x]=v;
     }
   }
   for(size_t i=3;i<node.size();i++)
     for(int x=0;x<t;x++){auto s=tr[size_t(node[i][0])*t+x];if(s!=255)tr[i*t+x]=tr[size_t(node[i][1])*t+s];}
   return tr;
 }
};
struct Graph {std::vector<Pair> to,word;};
Graph lift(const Graph&g,int q,Words&w){
 const int t=q-2; int n=int(g.to.size())*t;
 auto tr=w.trans(q);std::vector<Pair> edges(n);
 for(int i=0;i<int(g.to.size());i++)for(int j=0;j<2;j++){
   int dest=g.to[i][j],wid=g.word[i][j];
   for(int x=0;x<t;x++){auto y=tr[size_t(wid)*t+x];edges[i*t+x][j]=(dest<0||y==255)?-1:dest*t+y;}
 }
 tr.clear();tr.shrink_to_fit();
 Vec origin;
 if(n>=1000000){
   std::vector<uint8_t> live(n,1),flag(n,0);
   int cnt=n;
   for(int k=0;k<65;k++){
     std::fill(flag.begin(),flag.end(),0);
     for(int i=0;i<n;i++)if(live[i])for(int j=0;j<2;j++){
       int v=edges[i][j];if(v>=0&&live[v]){flag[i]|=1;flag[v]|=2;}
     }
     int was=cnt;cnt=0;
     for(int i=0;i<n;i++){live[i]=flag[i]==3;cnt+=live[i];}
     if(cnt==was || (k>=15 && was-cnt<cnt/250))break;
   }
   if(cnt*5LL<n*4LL){
     flag.clear();flag.shrink_to_fit();
     Vec map(n,-1);origin.reserve(cnt);
     for(int i=0;i<n;i++)if(live[i]){map[i]=origin.size();origin.push_back(i);}
     int out=0;
     for(int i:origin){
       int x=edges[i][0],y=edges[i][1];
       edges[out++]={x<0?-1:map[x],y<0?-1:map[y]};
     }
     n=cnt;edges.resize(n);edges.shrink_to_fit();
   }
 }
 auto project=[&](int i){return (origin.empty()?i:origin[i])/t;};
 std::printf("core=%d ",n);std::fflush(stdout);
 Vec comp(n,-1);
 int ncomp=0;
 {
 Vec ix(n,-1),low(n),active,dfs;
 int tick=0;
 for(int root=0;root<n;root++){
  if(ix[root]>=0)continue;
  if(edges[root][0]<0&&edges[root][1]<0){ix[root]=tick++;comp[root]=ncomp++;continue;}
  ix[root]=low[root]=tick++;active.push_back(root);dfs.push_back(4*root);
  while(!dfs.empty()){
   int u=dfs.back()/4,phase=dfs.back()%4;
   if(phase<2){
    ++dfs.back();int v=edges[u][phase];if(v<0)continue;
    if(ix[v]<0){ix[v]=low[v]=tick++;active.push_back(v);dfs.push_back(4*v);}
    else if(comp[v]<0)low[u]=std::min(low[u],ix[v]);
   }else{
    if(ix[u]==low[u]){
      while(true){int v=active.back();active.pop_back();comp[v]=ncomp;if(u==v)break;}++ncomp;
    }
    dfs.pop_back();if(!dfs.empty()){int parent=dfs.back()/4;low[parent]=std::min(low[parent],low[u]);}
   }
  }
 }
 }
 Vec ref(n,-1);int forks=0;
 for(int i=0;i<n;i++){
  for(int j=0;j<2;j++){int v=edges[i][j];if(v>=0 && comp[v]>comp[i])std::abort(); if(v>=0&&comp[i]!=comp[v])edges[i][j]=-1;}
  if(edges[i][0]>=0&&edges[i][1]>=0)ref[i]=forks++;
 }
 comp.clear();comp.shrink_to_fit();
 Graph out;out.to.resize(forks);out.word.resize(forks);
 Vec full(n,0),path;
 for(int i=0;i<n;i++)if(edges[i][0]>=0&&edges[i][1]>=0){
   for(int j=0;j<2;j++){
     int v=edges[i][j];while(ref[v]<0){path.push_back(v);int nx=edges[v][0]>=0?edges[v][0]:edges[v][1];if(nx<0)std::abort();v=nx;}
     while(!path.empty()){int u=path.back();path.pop_back();int ix=edges[u][0]<0;full[u]=w.join(g.word[project(u)][ix],full[v]);ref[u]=ref[v];v=u;}
     out.to[ref[i]][j]=ref[v];out.word[ref[i]][j]=w.join(g.word[project(i)][j],full[v]);
   }
 }
 return out;
}
int main(int ac,char**av){
 if(ac<4)return 1;
 int r=atoi(av[1]);long long cap=atoll(av[2]);Graph g;Words w;
 if(r<=0){g.to.push_back({0,0});g.word.push_back({1,2});}
 else for(int j=0;j<=r;j++){g.to.push_back({j==r?-1:j+1,0});g.word.push_back({1,2});}
 for(int k=3;k<ac;k++){
  int p=atoi(av[k]);long long states=(long long)g.to.size()*(p-2);
  if(states>cap){printf("r=%d p=%d cap states=%lld\n",r,p,states);break;}
  auto start=std::chrono::steady_clock::now();g=lift(g,p,w);
  printf("r=%d p=%d lifted=%lld forks=%zu words=%zu %.2fs\n",r,p,states,g.to.size(),w.node.size(),std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());fflush(stdout);
  if(g.to.empty())break;
 }
}
