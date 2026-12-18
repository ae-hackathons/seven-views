// Independent enumerator: fill levels directly and propagate all compatible
// signs. Sign comparisons are checked by total angular variation.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <cstdint>
#include <vector>
#include <string>
using namespace std;
using U=uint64_t;
using Bits=array<U,3>;
int h, edge[14];
struct Row {
  string s;
  Bits pos{},neg{},tied{};
  Row(string z):s(z) {
    int k=0;
    for(int i=0;i<18;i++)for(int j=0;j<i;j++,k++)
      (s[i]<s[j]?neg:s[i]>s[j]?pos:tied)[k/64]|=U(1)<<(k%64);
  }
};
using Selection=array<vector<int>,7>;
vector<Selection> bySign(1<<18);
vector<Row> options[7];
int d;
string labels(18,'?');
int blocks[9];

void signs(int k,int coloring,int row){
  if(k<0) {
    if(coloring&1)bySign[coloring][d].push_back(row);
    return;
  }
  int set=blocks[k];
  for(int part=set;part;part=(part-1)&set){
    if(k==0 && !(part&1) && (set&1))continue;
    if(__builtin_popcount(part)*2==__builtin_popcount(set))
      signs(k-1,coloring|part,row);
  }
}

// Each occupied level takes zero or one vertex from each increasing
// chain plus any subset of the remaining extras.
void build(int a,int b,int remaining,int k){
  if(k>=9)return;
  for(int x=0;x<=1;x++)for(int y=0;y<=1;y++){
    if(k==0&&!(x&&y))continue;
    if((a==1&&x)!=(b==1&&y))continue;
    int left=a-x,right=b-y;
    if(max(left,right)>8-k)continue;
    for(int subset=remaining;;subset=(subset-1)&remaining){
      int n=x+y+__builtin_popcount(subset);
      if(n>0 && n%2==0 && abs(left-right)<=__builtin_popcount(remaining^subset)){
        int mask=subset;
        if(x)mask|=1<<((edge[d+7]-a+1)%h);
        if(y)mask|=1<<((edge[d+7]+b)%h);
        blocks[k]=mask;
        for(int m=mask;m;m&=m-1)labels[__builtin_ctz(m)]='0'+k;
        if(left==0){
          if(subset==remaining&&(d||is_sorted(labels.begin()+h,labels.end()))){
            int index=options[d].size();
            options[d].emplace_back(labels);
            signs(k,0,index);
          }
        }else build(left,right,remaining^subset,k+1);
      }
      if(!subset)break;
    }
  }
}
const Row* path[7];
void extend(int i,const Selection& sel,const Bits& old,int cost){
  if(i==7){
    for(auto r:path)cout<<r->s<<' ';
    cout<<'\n';
    return;
  }
  const auto& p=*path[i-1]; const auto& start=*path[0];
  for(int j:sel[i]){
    auto& c=options[i][j];
    Bits z;
    if((old[0]&c.tied[0])|(old[1]&c.tied[1])|(old[2]&c.tied[2]))continue;
    int v=cost,back=0;
    for(int b=0;b<3;b++){
       z[b]=old[b]|c.tied[b];
       v+=__builtin_popcountll(p.pos[b]^c.pos[b])+__builtin_popcountll(p.neg[b]^c.neg[b]);
       back+=__builtin_popcountll(start.neg[b]^c.pos[b])+__builtin_popcountll(start.pos[b]^c.neg[b]);
    }
    if(v+back!=306)continue;
    path[i]=&c;
    extend(i+1,sel,z,v);
  }
}
int main(int argc,char** argv){
 h=stoi(argv[1]);
 // Largest binary edge word, modulo all rotations and reversals.
 for(int word=0;word<(1<<h);word++){
   if(__builtin_popcount(word)!=14)continue;
   bool maximal=true;
   for(int s:{1,-1})for(int start=0;start<h;start++){
     int t=0;
     for(int i=0;i<h;i++)t=t*2+((word>>((start+s*i+h)%h))&1);
     if(t>word)maximal=false;
   }
   if(!maximal)continue;
   int n=0;
   for(int j=0;j<h;j++)if(word&(1<<(h-j-1)))edge[n++]=j;
   for(auto& selection:bySign)for(auto& v:selection)v.clear();
   for(d=0;d<7;d++){
     options[d].clear();
     int a=edge[d+7]-edge[d];
     build(a,h-a,(1<<18)-(1<<h),0);
     if(options[d].empty())break;
   }
   if(d<7)continue;
   for(auto& sel:bySign){
     if(any_of(sel.begin(),sel.end(),[](auto& s){return s.empty();}))continue;
     for(int i:sel[0]){
        path[0]=&options[0][i];
        extend(1,sel,path[0]->tied,0);
     }
   }
 }
}
