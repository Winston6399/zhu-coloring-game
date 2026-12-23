// Independent search for the finite policies in q3, q4 and q6.
// Only the exported rows are used by the proof. Lean checks every reply.
#if __has_include(<cstdio>) && __has_include(<cstdlib>)
#include <cstdio>
#include <cstdlib>
using std::calloc;
using std::printf;
using std::exit;
#else
// The minimal compiler bundled with Lean also works without C++ headers.
extern "C" {int printf(const char*,...);void *calloc(__SIZE_TYPE__,__SIZE_TYPE__);void exit(int);}
#endif
using Key=unsigned long long;
int N=7,A=1,E=1,D=2,U=4;
#ifndef PALETTE
#define PALETTE 6
#endif
constexpr int K=PALETTE;
static_assert(K==3 || K==4 || K==6);
// Here sn counts S and M together. The output separates them.
// Bits 8 and 9 record a second and a third occurrence on a cycle.
// Bits 11 and 12 carry the number of steps left for an earlier S move.
struct S{
 int u=U,a=A,e=E,d=D,h=1,t=0,o=0,sn=0;
 int cs[K]={};
 bool hasH()const{for(int z:cs)if(z&1024)return true;return false;}
 Key key() const{
  Key v=((((u*2+a)*2+e)*4+d)*2+h)*64+t*(t+1)+sn*2+o;
  for(int i=0;i<K;i++)v=v*256+(cs[i]&255);
  return v+1;
 }
 S move(int code,bool bob=false)const{
  S s=*this; int j=code/8,i=code%8;
  s.u-=j==1;s.a-=j==2;s.e-=j==4;s.d-=j==8;s.h-=j==16;
  s.t+=!j||j>=32;
  if(j==128&&bob)s.o=1;s.sn+=j==64||j==1024;
  if(s.t-s.sn>t-sn)for(int& x:s.cs){
    if(x&4096)x-=2048;else if(x&2048)x-=2048;
  }
  if(j){
   // In the exceptional position Bob plays a root, encoded as action 16384.
   if(j==64&&bob&&s.a==0&&(s.cs[i]&4)&&(s.cs[i]&32)&&!(s.cs[i]&256)&&!sn&&t==3&&!o){
     bool used=false;for(int z:s.cs)if(z&16384)used=true;
     for(int z:s.cs)if(!used&&(z&256)&&!(z&512)&&!(z&31)){s.t--;s.sn--;s.cs[i]|=16384;j=0;break;}
   }
   if(j==32&&(s.cs[i]&256))s.cs[i]|=512; if(j==32&&(s.cs[i]&32))s.cs[i]|=256; s.cs[i]|=j==1024?1216:j==64&&bob?((t-sn-o<=1&&sn==int(hasH()))?6208:4160):j;
  }
  for(i=1;i<K;i++){int j=i;while(j&&s.cs[j]<s.cs[j-1]){int x=s.cs[j];s.cs[j]=s.cs[j-1];s.cs[--j]=x;}}
  return s;
 }
 void print() const{
  printf("%d %d %d %d %d %d",u,a,e,d,h,t);
  printf(" %d %d %d",o,sn-int(hasH()),int(hasH()));for(int i=0;i<K;i++)printf(" %d",cs[i]);
 }
};
constexpr int LOG=24,SIZE=1<<LOG,END=9000;
Key* keys;short* val;
int states=0;
Key extra[SIZE]; int slot(Key k,const S& s){ Key tag=0;for(int c:s.cs)tag=tag*128+(c>>8);
 Key v=(k+tag)*0x9e3779b97f4a7c15ull;v=(v^(v>>32))*0xd6e8feb86659fd93ull;
 int i=(v>>32)&(SIZE-1);
 while(keys[i]&&(keys[i]!=k||extra[i]!=tag))i=(i+1)&(SIZE-1);
 if(!keys[i]){keys[i]=k;extra[i]=tag;states++;if(states>SIZE*85/100){printf("table full\n");exit(2);}}return i;
}

int cost(const S&s){return s.t-s.sn-s.o;}
int hy(const S&s){for(int x:s.cs)if(x&1024)return 1;return 0;}
int poison(int x){return x&256?2:x&32?1:0;}
int stock[7][3]={{9,9,9},{6,5,5},{5,2,2},{3,1,1},{1,1,0},{0,0,0},{0,0,0}};
int comb[7][3]={{9,9,9},{9,6,6},{9,5,2},{5,3,1},{5,1,0},{2,0,0},{0,0,0}};
bool first(const S&s,int x,bool extra=false){
 int m=cost(s),h=hy(s),a=s.sn-h-(!!(x&64)&&!(x&17408));
 if(extra&&!h&&m==4&&a==0&&!(x&512))return true;
 return ((extra&&!h)?comb:stock)[m][poison(x)]>a;
}
bool prev(const S&s,int x){return x&6144;}
int terminal(const S& s,bool bob){
 int nU=0,nD=0,freeU=0,avB=0,avb=0;
 for(int i=0;i<K;i++){int z=s.cs[i];nU+=!!(z&1);nD+=!!(z&24);freeU+=!(z&16600);avB+=!(z&33);avb+=!(z&39);}
 int actU=0;for(int z:s.cs)actU+=!(z&216);if((s.u&&!actU)||(s.d&&!avB)||(s.h&&!avb))return END;
 if(s.t>=N)return 0;
 if(bob&&nD>=K-1)return END;
 if(bob&&(s.h||s.d))for(int i=0;i<K;i++){int z=s.cs[i];if(!(z&24)&&((s.h&&avb==1&&!(z&39))||(s.d&&avB==1&&!(z&33))))return END;}
 if(!bob)return -1;
 if(K<6){
   if(!s.u&&K-nD<=3)for(int i=0;i<K;i++)if(!(s.cs[i]&5))for(int j=0;j<K;j++)if(!(s.cs[j]&1)){
     int n=0;for(int a=0;a<K;a++)n+=!(s.cs[a]&24)&&a!=i&&a!=j;
     if(n<=1)return END;
   }
   for(int x:s.cs){
     if((x&31)||((s.h||s.d)&&!(x&32))||(s.e&&!(x&128))||!first(s,x,true))continue;
     for(int y:s.cs)if((x!=y||!s.u)&&!(y&1)&&(!s.u||(y&216))&&(!(y&24)||K-nD<=3))return END;
   }
   return -1;
 }
 if(bob&&nD==3&&!s.u&&nU==1)return END;
 if(bob&&nD==2&&!s.u&&nU==1){
   int m=cost(s),n=0,seen=0,opts=0;
   for(int x:s.cs)if(!(x&27)){
      n++;seen+=!!(x&32);opts+=!(x&4);
      if(prev(s,x)||first(s,x))return END;
   }
   if(m<=4&&s.sn+m<=4+hy(s)&&n>=2)return END;
   if(!hy(s)&&s.sn+m<=5&&opts==3&&(seen==3||(!s.d&&!s.h)))return END;
 }
 if(nU>2)return 0;
 if(K==6&&bob&&nD>=2){
  for(int x:s.cs){
    if((x&31)||((s.d||s.h)&&!(x&32)))continue;

    if((!s.u||nU<=1||freeU-(!(x&16576))<=2)&&
       (prev(s,x)||(!hy(s)&&!(x&32)&&cost(s)<=2)))return END;
    if(s.u&&freeU-(!(x&16576))>2)continue;
    if(s.e&&!(x&128))continue;
    if(first(s,x,true))return END;
  }
 }
 return -1;
}
template<class F> void gen(const S&s,bool bob,F fn){
 if(!bob&&fn(0))return;
 bool wide=false;for(int z:s.cs)wide|=!!(z&1024);int roles[]={1,16,8,2,4,1024,64,128,32};
 for(int j:roles){
  if(bob&&s.t>=6&&j>=32)continue;
  if(bob&&j==128&&s.o&&cost(s)>=6)continue;
  if(j==1024&&(wide||bob))continue;
  if((j==1&&!s.u)||(j==2&&!s.a)||(j==4&&!s.e)||(j==8&&!s.d)||(j==16&&!s.h))continue;
  for(int i=0;i<K;i++){
   int x=s.cs[i];if(i&&s.cs[i-1]==x)continue;
   if((j==1&&(x&16600))||(j==16&&(x&39))||(j==8&&(x&33))||(j==2&&(x&80))||
     (j==4&&(x&144))||(j==32&&(x&(bob?56:24)))||(j==64&&(x&(bob?67:3)))||(j==1024&&(x&(bob?39:7)))||
     (j==128&&(x&(bob?133:5))))continue;
   if(bob&&j==64&&(K<6||!first(s,x)||s.t>=5))continue;if(bob&&j==1&&!(x&1))continue;
   if(fn(j*8+i))return;
  }
 }
}
bool dfs(const S&s,bool b){
 int r=terminal(s,b);if(r>=0)return r;
 int i=slot(s.key()*2+b,s);if(val[i])return val[i]>0;
 int ans=b?-1:1;
 gen(s,b,[&](int j){if(dfs(s.move(j,b),!b)==b){ans=b?j:-1-j;return true;}return false;});
 val[i]=ans;return ans>0;
}
void emit(const S&s,bool b){
 if(terminal(s,b)>=0)return;
 int p=slot(s.key()*2+b,s),j=val[p];
 if(j==END)return;
 if(j<=0)exit(3);
 val[p]=END;
 if(b){s.print();int role=j/8;S z=s.move(j,true);if(role==64&&z.t==s.t)role=16384;printf(" %d %d\n",role,j%8);emit(s.move(j,true),0);}
 else gen(s,b,[&](int m){emit(s.move(m),!b);return false;});
}
int main(){
 keys=(Key*)calloc(SIZE,sizeof(Key));val=(short*)calloc(SIZE,sizeof(short));
 if(!keys || !val)return 2;
 S s;
 if(!dfs(s,false))return 1;
 emit(s,false);
 return 0;
}
