// Control policy search for the 93-vertex construction. Compile with C++17.
// Invoke as discover K (K = 3, 4, 5, 7). The table is independently verified.
// Masks U=1 A=2 B=4 b=8 cycle=16 satellite=64 repeated cycle=128
// Bob's wide satellite=256 in addition to 64. t counts non-control moves
// except this one, c counts Alice's wide satellites, g=1 aligned, g=2 other.
extern "C" {int printf(const char*,...);int atoi(const char*);void *calloc(unsigned long long,unsigned long long);void exit(int);}
using Key=unsigned long long;
int K=7;
struct S{
 int c=0;int u=4,a=3,d=3,h=1,t=0,g=0;
 int cs[8]={};
 Key key() const{
  Key v=(((u*4+a)*4+d)*2+h)*8+t;
  v=(v*3+g)*4+c;for(int i=0;i<K;i++){int x=cs[i];v=v*128+((x&256)?64:0)+(x&3)+((x&64)?32:0)+((x&16)?16+(x&128)/32:(x&12));};
  return v+1;
 }
 S move(int code,int bob)const{
  S s=*this; int j=code/8,i=code%8;
  if(j==128){s.g=(s.c==0&&s.t>=1)?1:2;j=320;}
  if(j==256){s.t++;s.c++;j=64;}s.u-=j==1;s.a-=j==2;s.d-=j==4;s.h-=j==8;
  if(code/8<128)s.t+=!j||j>=16;
  if(j){
   if(j==16&&(cs[i]&16))s.cs[i]|=128;
   s.cs[i]|=j;
   while(i<K-1&&s.cs[i]>s.cs[i+1]){int x=s.cs[i];s.cs[i]=s.cs[i+1];s.cs[++i]=x;}
  }return s;
 }
 void print() const{
  printf("%d %d %d %d %d %d %d",u,a,d,h,t,g,c);
  for(int i=0;i<K;i++)printf(" %d",cs[i]);
 }
};
constexpr int LOG=24,SIZE=1<<LOG,END=2000;
Key* keys;short* val;
int states=0;
int slot(Key k){
 Key v=k*0x9e3779b97f4a7c15ull;v=(v^(v>>32))*0xd6e8feb86659fd93ull;
 int i=(v>>32)&(SIZE-1);
 while(keys[i]&&keys[i]!=k)i=(i+1)&(SIZE-1);
 if(!keys[i]){keys[i]=k;states++;if(states>SIZE*85/100){printf("table full\n");exit(2);}}return i;
}
int terminal(const S& s,bool bob){
 int nU=0,nD=0,freeU=0,avB=0,avb=0,v=0,safe=0;
 for(int i=0;i<K;i++){int z=s.cs[i];nU+=!!(z&1);nD+=!!(z&12);freeU+=!(z&108);avB+=!(z&17);avb+=!(z&19);v+=!(z&15);safe+=!!(z&17);}
 if((s.u&&!freeU)||(s.d&&!avB)||(s.h&&!avb))return END;
 if(s.t>=7)return 0;
 if(bob&&nD>=K-1)return END;
 if(bob&&(s.h||s.d))for(int i=0;i<K;i++){int z=s.cs[i];if(!(z&12)&&((s.h&&avb==1&&!(z&19))||(s.d&&avB==1&&!(z&17))))return END;}
 if(nU>2||!v||nD+s.d+s.h<K-5)return 0;
 if(!bob||s.h)return -1;
 for(int i=0;i<K;i++){
    int z=s.cs[i];
    if((z&15)||(s.d&&!(z&16)))continue;
    if(nD>=K-4&&(!s.u||freeU-(!(z&64))<=2)) return END;
    if(nD==K-5&&s.g&&s.t-s.c<=(s.g==1?4:3)){
      for(int j=0;j<K;j++)if(j!=i&&(s.cs[j]&256)&&!(s.cs[j]&15)&&
        (!s.u||freeU-(!(z&64))<=2))return END;
    }
 }
 return -1;
}

template<class Func> void gen(const S&s,bool bob,Func fn){
 if(!bob&&fn(0))return;
 int roles[]={1,8,4,2,64};
 for(int j:roles){
  if((j==1&&!s.u)||(j==2&&!s.a)||(j==4&&!s.d)||(j==8&&!s.h))continue;
  if(j==64&&bob&&s.t>=6)continue;
  for(int i=0;i<K;i++){
   int x=s.cs[i];if(i&&s.cs[i-1]==x)continue;
   if((j==1&&(x&76))||(j==8&&(x&19))||(j==4&&(x&17))||(j==2&&(x&72))||
      (j==64&&(x&3)))continue;
   if(bob&&j==1&&!(x&1))continue;
   if(j==64&&s.c+!!s.g<3){
    if(bob&&!s.g&&(!(x&16)||(!(x&128)&&!s.c))&&fn(1024+i))return;
    if(!bob&&fn(2048+i))return;
   }
   if(fn(j*8+i))return;
  }
 }
 if(!bob||(K<7&&s.t<7))for(int i=0;i<K;i++)if(!(s.cs[i]&(bob?28:12))&&fn(128+i))return;
}
bool dfs(const S&s,bool b){
 int r=terminal(s,b);if(r>=0)return r;
 int i=slot(s.key()*2+b);if(val[i])return val[i]>0;
 int ans=b?-1:1;
 gen(s,b,[&](int j){if(dfs(s.move(j,b),!b)==b){ans=b?j:-j-1;return true;}return false;});
 val[i]=ans;return ans>0;
}
void emit(const S&s,bool b){
 if(terminal(s,b)>=0)return;
 int p=slot(s.key()*2+b),j=val[p];
 if(j==END)return;
 if(j<=0)exit(3);
 val[p]=END;
 if(b){s.print();printf(" %d %d\n",j/8==64?32:j/8,j%8);emit(s.move(j,1),0);}
 else gen(s,b,[&](int m){emit(s.move(m,b),!b);return false;});
}
int main(int argc,char** argv){
 if(argc!=2)return 2;
 K=atoi(argv[1]); if(K!=3&&K!=4&&K!=5&&K!=7)return 2;
 keys=(Key*)calloc(SIZE,8);val=(short*)calloc(SIZE,2);
 S s;if(!dfs(s,0)){printf("miss %d\n",states);return 1;}
 emit(s,0);
}
