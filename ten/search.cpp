// two kinds of satellites; Alice may affect no mask and spend a turn.
#if __has_include(<cstdio>)
#include <cstdio>
#include <cstdlib>
#else
extern "C" {int printf(const char*,...);void *calloc(unsigned long long,unsigned long long);void exit(int);}
#endif
using Key=unsigned long long;
int N=7,A=1,E=1,D=2,U=4;
#ifndef PALETTE
#define PALETTE 6
#endif
#ifndef EXTRA
#define EXTRA 0
#endif
constexpr int K=PALETTE;
static_assert(K==3 || K==4 || K==6);
static_assert(!EXTRA || K==6);
// Bit 256 records a second occurrence on cycles until the colour is assigned.
// Bit 512 records use among the four added clique vertices.
struct S{
 int u=U,a=A,e=E,d=D,h=1,t=0,w=4*EXTRA;
 int cs[K]={};
 Key key() const{
  Key v=((((u*4+a)*4+e)*4+d)*2+h)*32+t;
  for(int i=0;i<K;i++)v=v*256+(cs[i]&255);
  return v+1;
 }
 S move(int code)const{
  S s=*this; int j=code/8,i=code%8;
  s.w-=j==512;s.u-=j==1;s.a-=j==2;s.e-=j==4;s.d-=j==8;s.h-=j==16;
  s.t+=!j||(j>=32&&j<512);
  if(j){
   if(j==32&&(s.cs[i]&32))s.cs[i]|=256;
   s.cs[i]|=j;if(s.cs[i]&31)s.cs[i]&=~256;
   while(i&&s.cs[i]<s.cs[i-1]){int x=s.cs[i];s.cs[i]=s.cs[i-1];s.cs[--i]=x;}
   while(i<K-1&&s.cs[i]>s.cs[i+1]){int x=s.cs[i];s.cs[i]=s.cs[i+1];s.cs[++i]=x;}
  }return s;
 }
 void print() const{
  printf("%d %d %d %d %d %d",u,a,e,d,h,t);
  if(EXTRA)printf(" %d",w);
  for(int i=0;i<K;i++)printf(" %d",cs[i]);
 }
};
constexpr int LOG=24,SIZE=1<<LOG,END=9000;
Key* keys;short* val;
int states=0;
unsigned short extra[SIZE]; int slot(Key k,const S& s){ int tag=s.w;for(int c:s.cs)tag=tag*4+(c>>8);
 Key v=(k+tag)*0x9e3779b97f4a7c15ull;v=(v^(v>>32))*0xd6e8feb86659fd93ull;
 int i=(v>>32)&(SIZE-1);
 while(keys[i]&&(keys[i]!=k||extra[i]!=tag))i=(i+1)&(SIZE-1);
 if(!keys[i]){keys[i]=k;extra[i]=tag;states++;if(states>SIZE*85/100){printf("table full\n");exit(2);}}return i;
}
int terminal(const S& s,bool bob){
 int nU=0,nD=0,freeU=0,avB=0,avb=0;
 for(int i=0;i<K;i++){int z=s.cs[i];nU+=!!(z&1);nD+=!!(z&24);freeU+=!(z&216);avB+=!(z&33);avb+=!(z&39);}
 if((s.u&&!freeU)||(s.d&&!avB)||(s.h&&!avb))return END;
 if(s.t>=N)return 0;
 if(bob&&nD>=K-1)return END;
 if(bob&&(s.h||s.d))for(int i=0;i<K;i++){int z=s.cs[i];if(!(z&24)&&((s.h&&avb==1&&!(z&39))||(s.d&&avB==1&&!(z&33))))return END;}
 // Enough room for a T satellite and a root to leave at most one edge colour.
 if(bob&&!s.u&&nU==1&&((K==6&&nD==3)||(K==4&&nD>=1)))return END;
 if(nU>2)return 0;
 if(K>=4&&bob&&!s.h){
  for(int i=0;i<K;i++){int z=s.cs[i];
    if((z&31)||(s.d&&!(z&32))||(s.e&&!(z&128)))continue;
    if(s.u&&freeU-(!(z&192))>2)continue;
    if(nD>=(K==6?2:1)&&(s.t<6||!(z&256)))return END;
  }
 }
 return -1;
}
template<class F> void gen(const S&s,bool bob,F fn){
 if(!bob&&fn(0))return; // root, with colour forgotten
 int roles[]={1,16,8,2,4,64,128,32,512};
 for(int j:roles){if(bob&&s.t==6&&j>=32)continue;
  if((j==1&&!s.u)||(j==512&&(bob||!s.w))||(j==2&&!s.a)||(j==4&&!s.e)||(j==8&&!s.d)||(j==16&&!s.h))continue;
  for(int i=0;i<K;i++){
   int x=s.cs[i];if(i&&s.cs[i-1]==x)continue;
   if((j==512&&(x&512))||(j==1&&((x&216)||(bob&&(x&512))))||(j==16&&(x&39))||(j==8&&(x&33))||(j==2&&(x&80))||
     (j==4&&(x&144))||(j==32&&(x&(bob?56:24)))||(j==64&&(x&(bob?67:3)))||
     (j==128&&(x&(bob?133:5))))continue;
   if(bob&&j==1&&!(x&1))continue;
   if(fn(j*8+i))return;
  }
 }
}
// Opponent moves are universal. Bob needs one certified move.
bool dfs(const S&s,bool b){
 int r=terminal(s,b);if(r>=0)return r;
 int i=slot(s.key()*2+b,s);if(val[i])return val[i]>0;
 int ans=b?-1:1;
 gen(s,b,[&](int j){if(dfs(s.move(j),!b)==b){ans=b?j:-1;return true;}return false;});
 val[i]=ans;return ans>0;
}
void emit(const S&s,bool b){
 if(terminal(s,b)>=0)return;
 int p=slot(s.key()*2+b,s),j=val[p];
 if(j==END)return;
 if(j<=0)exit(3);
 val[p]=END;
 if(b){s.print();printf(" %d %d\n",j/8,j%8);emit(s.move(j),0);}
 else gen(s,b,[&](int m){emit(s.move(m),!b);return false;});
}
int main(){
 keys=(Key*)calloc(SIZE,8);val=(short*)calloc(SIZE,2);
 S s;
 if(!dfs(s,false)){printf("miss %d\n",states);return 1;}
 emit(s,false);
}
