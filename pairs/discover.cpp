// Discover a five-colour policy. The independent checkers quantify over every Alice reply.
// Bits 1,2,4,8,16,64 mark the kinds U,A,B,b,ring,satellite, respectively.
extern "C" {int printf(const char*,...);int atoi(const char*);void *calloc(unsigned long long,unsigned long long);void exit(int);}
using Key=unsigned long long;
constexpr int K=5,N=7,H=2,A=0,B=0,U=1;
struct S{
 int u=U,a=A,d=B,h=1,t=0,g=0;
 int cs[8]={};
 Key key() const{
  Key v=(((u*8+a)*8+d)*2+h)*12+t;
  v=v*12+g;for(int i=0;i<K;i++)v=v*128+cs[i];
  return v+1;
 }
 S move(int code,int bob)const{
  S s=*this; int j=code/8,i=code%8;
  s.h-=j==8;
  if(j==64&&bob&&g<H)s.g++;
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
constexpr int LOG=21,SIZE=1<<LOG,END=2000;
Key* keys;short* val;
int states=0;
int slot(Key k){
 Key v=k*0x9e3779b97f4a7c15ull;v=(v^(v>>32))*0xd6e8feb86659fd93ull;
 int i=(v>>32)&(SIZE-1);
 while(keys[i]&&keys[i]!=k)i=(i+1)&(SIZE-1);
 if(!keys[i]){keys[i]=k;states++;if(states>SIZE*85/100){printf("table full\n");exit(2);}}return i;
}
int terminal(const S& s,bool bob){
 int nD=0,avb=0;
 for(int i=0;i<K;i++){int z=s.cs[i];nD+=!!(z&12);avb+=!(z&19);}
 if(s.h&&!avb)return END;
 if(s.t>=N)return 0;
 if(bob&&nD>=4)return END;
 if (bob&&!s.h) {
  for(int i=0;i<K;i++)if((s.cs[i]&80)==80)
   for(int j=0;j<K;j++)if((s.cs[j]&72)&&i!=j){
    int size=0;for(int a=0;a<K;a++)size+=!(s.cs[a]&12)&&a!=i&&a!=j;
    if(size<=2)return END;
   }
 }
 return -1;
}
template<class F> void gen(const S&s,bool bob,F fn){
 if(!bob&&fn(0))return;
 int roles[]={1,8,4,2,64,16};
 for(int j:roles){
  if(j==8&&!s.h)continue;
  if(bob&&(j==1||j==2||j==4))continue;
  for(int i=0;i<K;i++){
   int x=s.cs[i];if(i&&s.cs[i-1]==x)continue;
   if((j==1&&(x&72))||(j==8&&(x&19))||(j==4&&(x&16))||(j==2&&(x&72))||
     (j==16&&(x&28))||(j==64&&(x&67)))continue;
   if(fn(j*8+i))return;
  }
 }
}
bool dfs(const S&s,bool b){
 int r=terminal(s,b);if(r>=0)return r;
 int i=slot(s.key()*2+b);if(val[i])return val[i]>0;
 int ans=b?-1:1;
 gen(s,b,[&](int j){if(dfs(s.move(j,b),!b)==b){ans=b?j:-1;return true;}return false;});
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
int main(){
 keys=(Key*)calloc(SIZE,8);val=(short*)calloc(SIZE,2);
 S s;
 if(!dfs(s,0)){printf("miss\n");return 1;}
 emit(s,0);return 0;
}
