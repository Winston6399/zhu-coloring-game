// two kinds of satellites; Alice may affect no mask and spend a turn.
extern "C" {int printf(const char*,...);void *calloc(unsigned long long,unsigned long long);void exit(int);}
using Key=unsigned long long;
int N=7,A=1,E=1,D=2,U=4;
#ifndef EXTRA
#define EXTRA 0
#endif
#ifndef PALETTE
#define PALETTE 6
#endif
constexpr int K=PALETTE;
struct S{
 int u=U,a=A,e=E,d=D,h=1,t=0,w=EXTRA,o=0,sn=0;
 int age=0;int cs[K]={};
 bool hasH()const{for(int z:cs)if(z&1024)return true;return false;}
 Key key() const{
  Key v=((((u*2+a)*2+e)*4+d)*2+h)*64+t*(t+1)+sn*2+o;
  for(int i=0;i<K;i++)v=v*256+(cs[i]&255);
  return v+1;
 }
 S move(int code,bool bob=false)const{
  S s=*this; int j=code/8,i=code%8;
  s.w-=j==512;s.u-=j==1;s.a-=j==2;s.e-=j==4;s.d-=j==8;s.h-=j==16;
  s.t+=!j||(j>=32&&j!=512);
  if(j==128&&bob)s.o=1;s.sn+=j==1024;
  if(j==64&&bob)s.age=2;else if(s.t>t&&s.age)--s.age;
  if(j){
    s.cs[i]|=j==1024?1216:j==64&&bob?320:j;
  }
  for(i=1;i<K;i++){int j=i;while(j&&s.cs[j]<s.cs[j-1]){int x=s.cs[j];s.cs[j]=s.cs[j-1];s.cs[--j]=x;}}
  return s;
 }
 void print() const{
  printf("%d %d %d %d %d %d",u,a,e,d,h,t);
  printf(" %d %d %d %d",o,sn,age,w);for(int i=0;i<K;i++)printf(" %d",cs[i]);
 }
};
constexpr int LOG=24,SIZE=1<<LOG,END=9000;
Key* keys;short* val;
int states=0;
unsigned int extra[SIZE]; int slot(Key k,const S& s){ unsigned tag=s.w*3+s.age;for(int c:s.cs)tag=tag*8+(c>>8);
 Key v=(k+tag)*0x9e3779b97f4a7c15ull;v=(v^(v>>32))*0xd6e8feb86659fd93ull;
 int i=(v>>32)&(SIZE-1);
 while(keys[i]&&(keys[i]!=k||extra[i]!=tag))i=(i+1)&(SIZE-1);
 if(!keys[i]){keys[i]=k;extra[i]=tag;states++;if(states>SIZE*85/100){printf("table full\n");exit(2);}}return i;
}
int cost(const S&s){return s.t-s.sn-s.o;}
bool prev(const S&s,int x){return s.age&&(x&256);}
int terminal(const S& s,bool bob){
 int nU=0,nD=0,freeU=0,avB=0,avb=0,v=0,safe=0;
 for(int i=0;i<K;i++){int z=s.cs[i];nU+=!!(z&1);nD+=!!(z&24);freeU+=!(z&216);avB+=!(z&33);avb+=!(z&39);v+=!(z&31);safe+=!!(z&33);}
 if((s.u&&!freeU)||(s.d&&!avB)||(s.h&&!avb))return END;
 if(s.t>=N)return 0;
 if(bob&&nD>=K-1)return END;
 if(bob&&(s.h||s.d))for(int i=0;i<K;i++){int z=s.cs[i];if(!(z&24)&&((s.h&&avb==1&&!(z&39))||(s.d&&avB==1&&!(z&33))))return END;}
 if(!bob)return -1;
 int m=cost(s);
 if(K<6){
   if(!s.u&&K-nD<=3)for(int i=0;i<K;i++)if(!(s.cs[i]&5))for(int j=0;j<K;j++)if(!(s.cs[j]&1)){
     int n=0;for(int a=0;a<K;a++)n+=!(s.cs[a]&24)&&a!=i&&a!=j;
     if(n<=1)return END;
   }
   if(!s.h&&m<=4)for(int i=0;i<K;i++){int z=s.cs[i];
     if((z&31)||(s.d&&!(z&32))||(s.e&&!(z&128)))continue;
     for(int j=0;j<K;j++)if(i!=j&&!(s.cs[j]&1)&&(!s.u||(s.cs[j]&216)))return END;
   }
   return -1;
 }
 if(nD==3&&!s.u&&nU==1)return END;
 if(nD==2&&!s.u&&nU==1)for(int x:s.cs)if(!(x&27)&&(m<=4||prev(s,x)))return END;
 if(nU>2)return 0;
 if(!s.h&&nD>=2)for(int x:s.cs){
    if((x&31)||(s.d&&!(x&32)))continue;
    bool fixed=!s.u||freeU-(!(x&192))<=2;
    bool hybrid=!s.sn&&!(x&32);
    if((fixed||nU<=1)&&(prev(s,x)||(hybrid&&m<=2)))return END;
    if(fixed&&(!s.e||(x&128))&&(m<=4||(hybrid&&m<=5)))return END;
 }
 return -1;
}
template<class F> void gen(const S&s,bool bob,F fn){
 if(!bob&&fn(0))return;
 bool wide=false;for(int z:s.cs)wide|=!!(z&1024);int roles[]={1,16,8,2,4,1024,64,128,32,512};
 for(int j:roles){
  if(bob&&s.t>=6&&j>=32)continue;
  if(bob&&j==128&&s.o&&cost(s)>=6)continue;
  if(j==1024&&(wide||bob))continue;
  if((j==1&&!s.u)||(j==512&&(bob||!s.w))||(j==2&&!s.a)||(j==4&&!s.e)||(j==8&&!s.d)||(j==16&&!s.h))continue;
  for(int i=0;i<K;i++){
   int x=s.cs[i];if(i&&s.cs[i-1]==x)continue;
   if((j==512&&(x&512))||(j==1&&((x&216)||(bob&&(x&512))))||(j==16&&(x&39))||(j==8&&(x&33))||(j==2&&(x&80))||
     (j==4&&(x&144))||(j==32&&(x&(bob?56:24)))||(j==64&&(x&(bob?67:3)))||(j==1024&&(x&(bob?39:7)))||
     (j==128&&(x&(bob?133:5))))continue;
   if(bob&&j==64){bool found=false;for(int z:s.cs)if((z&256))found=true;if(found)continue;}
   if(bob&&j==64&&(K<6||s.t>=5))continue;if(bob&&j==1&&!(x&1))continue;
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
 if(b){s.print();printf(" %d %d\n",j/8,j%8);emit(s.move(j,true),0);}
 else gen(s,b,[&](int m){emit(s.move(m),!b);return false;});
}
int main(){
 keys=(Key*)calloc(SIZE,8);val=(short*)calloc(SIZE,2);
 S s;
 if(!dfs(s,false)){printf("miss %d\n",states);return 1;}
 emit(s,false);
}
