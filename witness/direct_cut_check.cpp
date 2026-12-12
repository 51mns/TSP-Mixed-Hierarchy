#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <vector>
int main() {
  int n,m; std::cin>>n>>m; assert(n==22 && m==33);
  std::vector<std::tuple<int,int,int>> es;
  int total=0;
  for(int j=0;j<m;j++){int u,v,w;std::cin>>u>>v>>w;assert(0<=u&&u<v&&v<n);es.emplace_back(u,v,w);total+=w;}
  assert(total==44);
  int low=100;
  std::vector<uint32_t> tight;
  const uint32_t limit=1u<<(n-1);
  for(uint32_t s=1;s<limit;++s){
    int c=0;
    for(auto [u,v,w]:es)c+=(((s>>u)^(s>>v))&1u)*w;
    low=std::min(low,c);
    if(c==4)tight.push_back(s);
  }
  assert(low==4 && tight.size()==35);
  std::cout<<"CUTS "<<limit-1<<" MIN "<<low<<" TIGHT "<<tight.size()<<"\n";
  for(auto s:tight)std::cout<<s<<"\n";
}
