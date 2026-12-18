#include <iostream>
#include <string>
using namespace std;
unsigned adj[7][18];
bool triple(){
 for(int a=0;a<5;a++)for(int b=a+1;b<6;b++)for(int c=b+1;c<7;c++){
     unsigned seen=1,todo=1;
     while(todo&&seen!=262143){
        int i=__builtin_ctz(todo);
        unsigned add=(adj[a][i]|adj[b][i]|adj[c][i])&~seen;
        todo=(todo&(todo-1))|add;
        seen|=add;
     }
     if(seen!=262143)return true;
 }
 return false;
}
int main(){
 string r[7];
 while(cin>>r[0]){
    for(int i=1;i<7;i++)cin>>r[i];
    for(int i=0;i<7;i++){
        unsigned g[9]={};
        for(int j=0;j<18;j++)g[r[i][j]-'0']|=1u<<j;
        for(int j=0;j<18;j++)adj[i][j]=g[r[i][j]-'0'];
    }
    if(triple()){for(auto &s:r)cout<<s<<" ";cout<<"\n";}
 }
}
