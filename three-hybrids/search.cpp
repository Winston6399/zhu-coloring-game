// Optional C++17 policy finder. Its search pruning and caching are untrusted.
// Only the exported Bob actions matter to the two independent checkers.
extern "C" {
int printf(const char*,...);
void* calloc(unsigned long long,unsigned long long);
void exit(int);
}
using L=unsigned long long;
constexpr int K=5,N=1<<20;
struct S{
 int u=4,a=1,e=1,d=2,h=1,t=0;int c[5]={};
 S step(int j,int i)const{
  S r=*this;
  r.u-=j==1;r.a-=j==2;r.e-=j==4;r.d-=j==8;r.h-=j==16;r.t+=j==0||!!(j&32)||j==4096;
  r.c[i]|=j;
  while(i<K-1&&r.c[i]>r.c[i+1]){int x=r.c[i];r.c[i]=r.c[i+1];r.c[i+1]=x;i++;}
  return r;
 }
 void print()const{
  printf("%d %d %d %d %d %d",u,a,e,d,h,t);for(int x:c)printf(" %d",x);
 }
};
// Full cache key: five 13-bit columns (top bit saved separately) and counters.
struct cell{L a;unsigned b;int k;};
cell*mem;int num;
int slot(const S&s,bool b){
 L k=0;for(int z:s.c)k=k*8192+z;
 unsigned e=(((((s.u*2+s.a)*2+s.e)*4+s.d)*2+s.h)*8+s.t)*2+1+b;
 L v=k*0x9e3779b97f4a7c15ull+e;v=(v^(v>>31))*0xd6e8feb86659fd93ull;
 e+=((s.c[0]>>12)<<20);int p=(v>>32)&(N-1);
 while(mem[p].b&&(mem[p].a!=k||mem[p].b!=e))p=(p+1)&(N-1);
 if(!mem[p].b){mem[p].a=k;mem[p].b=e;if(++num>N*85/100){printf("overflow %d\n",num);exit(2);}}
 return p;
}

int check(const S&s,bool bob){
 int u=0,d=0,q=0,h=0,f=0,r=0;
 bool active=false,durable=false;
 for(int x:s.c){
  u+=!!(x&1); d+=!!(x&24); q+=!(x&33); h+=!(x&39);
  f+=!(x&4568); r+=!(x&25);
  int hits=!!(x&64)+!!(x&128)+!!(x&256);
  if(!(x&24)&&hits&&s.t<(hits>1?6:4)){
   active=true;
   durable|=!!(x&32);
  }
 }
 if((s.d&&!q)||(s.h&&!h)||(s.u&&!f))return 1;
 if(s.t>5||d>=4)return -1;
 if(!bob)return 0;
 for(int x:s.c)if(!(x&24)&&((s.d&&q==1&&!(x&33))||(s.h&&h==1&&!(x&39))))return 1;
 if(u>2)return -1;
 return (d==3&&r)||(d==2&&active)||(d==1&&durable&&r>=2);
}
template<class F>void gen(const S&s,bool bob,F fn){
 int used=0;for(int x:s.c)used|=x;
 int jobs[]={64,128,256,8,16,32,4096,1,2,4,0};
 if(bob){jobs[0]=8;jobs[3]=64;}
 for(int j:jobs){
  if(j==4096&&!bob)continue;
  if((j==1&&!s.u)||(j==2&&!s.a)||(j==4&&!s.e)||(j==8&&!s.d)||(j==16&&!s.h)||(j>32&&(j&used)))continue;
  if(bob&&(j==0||j==1||j==2||j==4||j==16))continue;
  if(j==0){if(fn(j,0))return;continue;}
  int mask=j==1?4568:j==2?464:j==4?464:j==8?33:j==16?39:j==32?24:j==4096?4097:7|(bob?j*8:0);
  for(int i=0;i<K;i++){
   int x=s.c[i];
   if((i&&x==s.c[i-1])||(x&mask)||(bob&&j==32&&(x&32)))continue;
   if(!bob&&j==32){
      if(!(x&32)){for(int a=1;a<=4;a*=2)if(fn(j|((7-a)<<9),i))return;}
      else if(fn(3616,i))return;
   }else if(fn(j,i))return;
  }
 }
}
int dfs(const S&s,bool b){
 int t=check(s,b);if(t)return t>0;
 int k=slot(s,b);
 if(mem[k].k)return mem[k].k>0;
 int a=b?-1:1;
 gen(s,b,[&](int j,int i){if(dfs(s.step(j,i),!b)==b){a=(b?1:-1)*(1+j*8+i);return true;}return false;});
 mem[k].k=a;return a>0;
}

void emit(const S&s,bool b){
 int t=check(s,b);if(t>0)return;
 if(t<0)exit(4);
 int k=slot(s,b),j=mem[k].k;
 if(j==99000)return;if(j<=0)exit(5);mem[k].k=99000;j--;
 if(b){{s.print();printf(" %d %d\n",j/8,j%8);}emit(s.step(j/8,j%8),0);}
 else gen(s,b,[&](int j,int i){emit(s.step(j,i),1);return false;});
}

int main(){
 mem=(cell*)calloc(N,sizeof(cell));
 if(!mem||!dfs(S{},false))return 1;
 emit(S{},false);
}
