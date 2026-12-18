#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <array>
#include <cassert>
using namespace std;
using Mask=unsigned;
using Count=uint64_t;
int h, q[14];
struct Row{
 string r;
 Mask eq[9]={},lt[18]={},gt[18]={};
 int m=0;
 Row(string s):r(s){
    for(int i=0;i<18;i++){
       int a=s[i]-'0';
       m=max(m,a+1);
       eq[a]|=1u<<i;
       for(int j=0;j<18;j++){
           if(s[i]<s[j])lt[i]|=1u<<j;
           if(s[i]>s[j])gt[i]|=1u<<j;
       }
    }
 }
 bool fits(Mask color) const{
    for(int i=0;i<m;i++)if(2*__builtin_popcount(eq[i]&color)!=__builtin_popcount(eq[i]))return false;
    return true;
 }
};
bool compatible(const Row& a,const Row& b,const Row& c){
 for(int i=0;i<18;i++){
    if((a.lt[i]&~b.lt[i]&~c.gt[i]) | (a.gt[i]&~b.gt[i]&~c.lt[i]))return false;
    Mask z=a.eq[a.r[i]-'0']^(1u<<i);
    if(z&((b.gt[i]&~c.gt[i])|(b.lt[i]&~c.lt[i])|c.eq[c.r[i]-'0']))return false;
 }
 return true;
}
vector<Row> all[7];
vector<const Row*> opts[7];
Count stats[8], colorcount;
const Row* path[7];
void dfs(int i){
 if(i==7){
    for(auto r:path) cout<<r->r<<" ";
    cout<<"\n";
    return;
 }
 for(auto c:opts[i]){
    if(!compatible(*path[0],*path[i-1],*c))continue;
    path[i]=c;
    ++stats[i+1];
    dfs(i+1);
 }
}
void run(){
 for(unsigned color=1;color<1<<18;color+=2){
    if(__builtin_popcount(color)!=9)continue;
    int bad[2]={};
    for(auto i:q){
        int a=(color>>i)&1,b=(color>>((i+1)%h))&1;
        if(a==b)++bad[1-a];
    }
    int e=__builtin_popcount(color>>h);
    if(2*bad[1]>e*(e-1)||2*bad[0]>(18-h-e)*(17-h-e))continue;
    bool ok=true;
    for(int i=0;i<7;i++){
       opts[i].clear();
       for(auto &r:all[i]){
          if(!i&&!is_sorted(r.r.begin()+h,r.r.end()))continue;
          if(r.fits(color))opts[i].push_back(&r);
       }
       if(opts[i].empty()){ok=false;break;}
    }
    if(!ok)continue;
    ++colorcount;
    for(auto a:opts[0]){
       path[0]=a;
       ++stats[1];dfs(1);
    }
 }
}
int main(int argc,char**argv){
 h=atoi(argv[1]);
 while(cin>>q[0]){
    for(int i=1;i<14;i++)cin>>q[i];
    for(auto &v:all){
        int n;cin>>n; v.clear();
        while(n--){string s;cin>>s;v.emplace_back(s);}
    }
    fill_n(stats,8,0);colorcount=0;
    run();
    cerr<<h<<" pattern ";for(int x:q)cerr<<x<<",";
    cerr<<" colorings "<<colorcount<<" prefix counts";for(int j=1;j<=7;j++)cerr<<" "<<stats[j];cerr<<endl;
 }
}
