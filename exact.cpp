// Discovery only for the 229-vertex graph. Acceptance is by check229.py.
// The six colour-set bits U,A,B,b,C,S have weights 1,2,4,8,16,64.
// Bob action 32 records S, using t on the first tree and g thereafter.
// Failed pruning branches are inconclusive. Only successful policies are exported.
// Compile exact.cpp with -DCOLORS=k, k in {3,4,5}. Run with 7 1 exactk.txt 12.
#include <cstdio>
#include <cstdint>
#include <algorithm>
#include <unordered_map>
#include <cstdlib>
#include <vector>
using namespace std;
using Key=uint64_t;
#ifndef COLORS
#define COLORS 5
#endif
constexpr int K=COLORS;
int N=10,D=2,limit=0;
struct State {
 int u=4,a=3,d=3,b=1,t=0,g=0;
 unsigned char C[K]={};
 Key key() const{
   Key v=(((u*4+a)*4+d)*2+b)*16+t;
   v=v*8+g;
   for(auto x:C)v=(v<<7)|x;
   return v;
 }
 State add(int j,int i,bool bob)const{
   State s=*this;
   s.u-=j==1;s.a-=j==2;s.d-=j==4;s.b-=j==8;
   s.t+=j==16||j==64||!j;if(j==32){ if(!s.t) s.t++; else s.g++; }
   if(j){
     s.C[i]|=j==32?64:j;
     while(i<K-1 && s.C[i]>s.C[i+1]){swap(s.C[i],s.C[i+1]);++i;}
   }
   return s;
 }
 void print(FILE* f,int code)const{
   fprintf(f,"%d %d %d %d %d %d",u,a,d,b,t,g);
   for(auto x:C)fprintf(f," %d",x);
   fprintf(f," %d %d\n",code/8,code%8);
 }
};
unordered_map<Key,uint16_t> memo;
FILE *out;
constexpr int END=1024;
int status(const State& s,bool bob){
 int U=0,A=0,F=0,freeU=0,avB=0,avb=0,V=0;
 for(auto x:s.C){
   U+=bool(x&1);A+=bool(x&2);F+=bool(x&12);freeU+=!(x&108);
   avB+=!(x&17);avb+=!(x&19);V+=!(x&15);
 }
 if((s.u&&!freeU)||(s.d&&!avB)||(s.b&&!avb))return END;
 if(bob && s.t<N && F>=K-1)return END;
 if(bob && s.t<N)for(auto z:s.C)if(!(z&12) && ((s.b && avb==1 && !(z&19)) || (s.d && avB==1 && !(z&17))))return END;
 if(U>2||!V||s.t>=N||avB<D||F+s.d+s.b<D)return 0;

 if(bob && !s.b && F>=D){
   for(auto x:s.C)if(!(x&15)){
     bool lock=s.a && !(x&64) || s.u && !(x&96);
     if(s.u && freeU-(!(x&96))>2)continue;
     if(s.d){
        int safe=0;
        bool ok=x&16;
        for(auto z:s.C){
          safe+=bool(z&17);
          if(s.u&&!(z&108)&&!(z&17))ok=false;
        }
        if(!ok||safe<min(3,K-F))continue;
     }

     if(lock && s.t+s.g>=4*max(1,s.t))continue; if(s.t+(lock?(s.t?1:2):0)<N)return END;
   }
 }
 return -1;
}
template<class Visit> bool gen(const State& s,bool bob,Visit visit){
 if(!bob && visit(0,0))return true;
 for(int j:{1,8,4,2,32,16,64}){
   if((j==1&&!s.u)||(j==8&&!s.b)||(j==4&&!s.d)||(j==2&&!s.a))continue;
   if(j==32&&(!bob||s.g+s.t>=4*max(1,s.t)||s.g>=7))continue;
   if(bob && j==64)continue;
   if(bob && j==16 && (!s.d || s.g>=7 || s.g+s.t>=limit))continue;
   if(!bob && j==64 && s.u<4)continue;
   if(bob && j==1 && s.u==4)continue;
   for(int i=0;i<K;++i){
     int x=s.C[i];
     if(i&&s.C[i-1]==x)continue;
     if((j==1&&(x&108))||(j==8&&(x&19))||(j==4&&(x&17))||
       (j==2&&(x&72))||(j==32&&(x&67))||(j==16&&(x&28))||(j==64&&(x&67)))continue;
     if(bob&&((j==1&&!(x&1))||(j==2&&!(x&3)&&s.u<4)))continue;
     if(visit(j,i))return true;
   }
 }
 return false;
}
bool dfs(const State& s,bool bob){
 int r=status(s,bob);if(r>=0)return r;
 auto key=s.key();auto it=memo.find(key);if(it!=memo.end())return it->second;
 int ans=bob?0:1;
 gen(s,bob,[&](int j,int i){
    if(dfs(s.add(j,i,bob),!bob)==bob){ans=bob?j*8+i:0;return true;}return false;});
 memo[key]=ans;
 return ans;
}
int countRows=0;
void emit(const State& s,bool bob){
 if(status(s,bob)>=0)return;
 auto &code=memo.at(s.key());
 if(code==END)return;
 int c=code; code=END;
 if(bob){s.print(out,c);++countRows;emit(s.add(c/8,c%8,true),false);}
 else gen(s,bob,[&](int j,int i){emit(s.add(j,i,false),true);return false;});
}
int main(int argc,char**argv){
 if(argc>1)N=atoi(argv[1]);if(argc>2)D=atoi(argv[2]);
 State s; if(argc>4)limit=atoi(argv[4]);
 bool ok=true;
 gen(s,false,[&](int j,int i){
    bool w=dfs(s.add(j,i,false),true);ok&=w;
    printf("first=%d bob=%d states=%zu\n",j,w,memo.size());fflush(stdout);
    return false;
 });
 if(ok&&argc>3){
  out=fopen(argv[3],"w");dfs(s,false);emit(s,false);
  fclose(out);printf("rows %d\n",countRows);
 }
}
