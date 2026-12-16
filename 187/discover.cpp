// Policy discovery only. Usage: discover K, K in {3,4,5,7}.
// Sorted mask weights: U=1, A=2, B=4, b=8, ring=16, satellite=64.
// Action 32 selects a private satellite. Untracked Alice moves use 0.
// Failure gives no conclusion. Successful output is checked separately.
extern "C" {int printf(const char*,...);int atoi(const char*);void *calloc(unsigned long long,unsigned long long);void exit(int);}
using Key=unsigned long long;
int K=7,N=6,H=2,mode=0,T=6,A=3,B=3,U=4;
int max2(int a,int b){return a>b?a:b;}
struct S{
 int u=U,a=A,d=B,h=1,t=0,g=0;
 int cs[8]={};
 Key key() const{
  Key v=(((u*4+a)*4+d)*2+h)*12+t;
  v=v*12+g;for(int i=0;i<K;i++)v=v*128+cs[i];
  return v+1;
 }
 S move(int code,int bob)const{
  S s=*this; int j=code/8,i=code%8;
  s.u-=j==1;s.a-=j==2;s.d-=j==4;s.h-=j==8;
  if(j==64&&bob&&t&&(K!=5||t+g<3*t))s.g++;
  else s.t+=!j||j>=16;
  if(j){
   s.cs[i]|=j;
   while(i<K-1&&s.cs[i]>s.cs[i+1]){int x=s.cs[i];s.cs[i]=s.cs[i+1];s.cs[++i]=x;}
  }return s;
 }
 void print() const{
  printf("%d %d %d %d %d %d",u,a,d,h,t,g);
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
 if(s.t>=N)return 0;
 if(bob&&nD>=K-1)return END;
 if(bob&&(s.h||s.d))for(int i=0;i<K;i++){int z=s.cs[i];if(!(z&12)&&((s.h&&avb==1&&!(z&19))||(s.d&&avB==1&&!(z&17))))return END;}
 int need=K-3-H;
 if(nU>2||!v||avB<need||nD+s.d+s.h<need)return 0;
 if(K!=5&&!bob&&s.u&&nU==2&&freeU>2)return 0;
 if(bob&&!s.h&&nD>=need){
  for(int i=0;i<K;i++){int z=s.cs[i];if(z&15)continue;
    bool lock=(s.a||s.u)&&!(z&64);
    if(s.u&&freeU-(!(z&96))>2)continue;
    if(s.d){
     if(!(z&16)||safe<(K==5&&K-nD<3?K-nD:3))continue;
     bool ok=true;for(int j=0;j<K;j++)if(j!=i&&s.u&&!(s.cs[j]&(108|17)))ok=false;
     if(!ok)continue;
    }
    if(lock&&s.t+s.g>=3*max2(1,s.t))continue;
    int worst=s.t+(lock?(s.t?1:2):0);
    if(worst>=N)continue;
    if(nD>need||K==5)return END;
    int spare=0;for(int j=0;j<K;j++)if(j!=i){
      int x=s.cs[j];if((x&15)||((s.a||s.u)&&!(x&64)))continue;
      if(s.d&&!(x&16))continue;
      spare++;
    }
    if(spare&&(!s.d||safe>=4))return END;
  }
 }
 return -1;
}
template<class F> void gen(const S&s,bool bob,F fn){
 if(!bob&&fn(0))return;
 int roles[]={1,8,4,2,64,16,32};
 for(int j:roles){
  if((j==1&&!s.u)||(j==2&&!s.a)||(j==4&&!s.d)||(j==8&&!s.h))continue;
  if(j==64&&(bob?((K!=5&&s.t+s.g>=3*max2(1,s.t))||s.g>=10):(!(mode&2)&&s.u<U)))continue;
  if(j==32&&(bob||!(mode&1)||(!(mode&2)&&s.u<U)))continue;
  if(j==16&&bob&&!(mode&4))continue;
  for(int i=0;i<K;i++){
   int x=s.cs[i];if(i&&s.cs[i-1]==x)continue;
   if((j==1&&(x&108))||(j==8&&(x&19))||(j==4&&(x&17))||(j==2&&(x&72))||
     (j==16&&(x&28))||(j==64&&(x&67))||(j==32&&(x&33)))continue;
   if(bob&&j==1&&!(x&1)&&!((mode&1)&&(s.u==U||(mode&2))))continue;
   if(bob&&j==2&&!(x&3)&&s.u<U&&!(mode&2))continue;
   if(fn(j*8+i))return;
  }
 }
}
bool dfs(const S&s,bool b){
 int r=terminal(s,b);if(r>=0)return r;
 int i=slot(s.key());if(val[i])return val[i]>0;
 int ans=b?-1:1;
 gen(s,b,[&](int j){if(dfs(s.move(j,b),!b)==b){ans=b?j:-1;return true;}return false;});
 val[i]=ans;return ans>0;
}
void emit(const S&s,bool b){
 if(terminal(s,b)>=0)return;
 int p=slot(s.key()),j=val[p];
 if(j==END)return;
 if(j<=0)exit(3);
 val[p]=END;
 if(b){s.print();printf(" %d %d\n",j/8==64?32:j/8,j%8);emit(s.move(j,1),0);}
 else gen(s,b,[&](int m){emit(s.move(m,b),!b);return false;});
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 K=atoi(argv[1]);
 if(K!=3&&K!=4&&K!=5&&K!=7)return 1;
 N=7;H=K==5?1:2;mode=K==7?0:4;
 keys=(Key*)calloc(SIZE,8);val=(short*)calloc(SIZE,2);
 S s;
 if(!dfs(s,0)){printf("miss\n");return 1;}
 emit(s,0);return 0;
}
