// Optional C++17 finder. The proof checks the two exported tables independently.
extern "C" {int printf(const char*,...);void *calloc(unsigned long long,unsigned long long);void exit(int);}
using L=unsigned long long;constexpr int K=5,N=1<<22;
bool armed; constexpr int Dirty=8192,Sat=16384;
struct S{
 int tagged=0;int u=4,a=1,e=1,d=2,h=1,t=0;int c[5]={};
 S step(int j,int i)const{
  S r=*this;
  r.u-=j==1;r.a-=j==2;r.e-=j==4;r.d-=j==8;r.h-=j==16;r.t+=j==0||!!(j&32)||j==4096||j==Sat;
  r.c[i]|=j;r.tagged|=j==3616;
  while(i<4&&r.c[i]>r.c[i+1]){int x=r.c[i];r.c[i]=r.c[i+1];r.c[i+1]=x;i++;}
  return r;
 }
 void print()const{
  printf("%d %d %d %d %d %d %d",u,a,e,d,h,t,armed+tagged);for(int x:c)printf(" %d",x);
 }
};
struct cell{L a;unsigned b;int k;};
cell*mem;int num;
int slot(const S&s,bool b){
 L k=0;for(int z:s.c)k=k*32768+z;
 unsigned e=(((((s.u*2+s.a)*2+s.e)*4+s.d)*2+s.h)*8+s.t)*2+1+b;
 L v=k*0x9e3779b97f4a7c15ull+e;v=(v^(v>>31))*0xd6e8feb86659fd93ull;
 e+=((s.c[0]>>4)<<18)+s.tagged*65536;int p=(v>>32)&(N-1);
 while(mem[p].b&&(mem[p].a!=k||mem[p].b!=e))p=(p+1)&(N-1);
 if(!mem[p].b){mem[p].a=k;mem[p].b=e;if(++num>N*85/100){printf("overflow %d\n",num);exit(2);}}
 return p;
}
constexpr int M=448; // 64,128,256. Additional bits 512..2048 denote forbidden by cycle.
int check(const S&s,bool b){
 int aw=4, dw=4;int u=0,d=0,q=0,h=0,f=0,r=0,act=0,dur=0;
 for(int x:s.c){
  u+=!!(x&1);d+=!!(x&24);q+=!(x&33);h+=!(x&39);f+=!(x&(24|M|4096));r+=!(x&25);
  if(!(x&24)&&(x&M)){act++;int nw=(x&64)&&(x&384)?6:4;if(aw<nw)aw=nw;if((x&32)&&dw<nw)dw=nw;dur+=!!(x&32);}
 }
 int ds=0,avail=0;
 for(int x:s.c){
   ds+=!!(x&(24|Sat));
   avail+=!(x&(25|Sat));
 }
 if(ds>=4&&s.t<7)return 7;
 if(b&&ds==3&&avail&&s.t<7)return 7;
 if((s.d&&!q)||(s.h&&!h)||(s.u&&!f))return 1;
 if(s.t>5)return -1;
 if(!b)return 0;
 for(int x:s.c)if(!(x&24)&&((s.d&&q==1&&!(x&33))||(s.h&&h==1&&!(x&39))))return 3;
 if(u>2)return -1;
 if(d==3&&r)return 4;
 if(d==2&&act&&s.t<aw)return 5;
 if(s.t<=4+s.tagged)for(int x:s.c)if((x&Sat)&&!(x&29)&&(x&32)){
   if(d==2)return 8;
   if(d==1)for(int y:s.c)if(y!=x&&!(y&25)&&(y&(448|Sat|4096)))return 8;
 }
 if(d==1&&dur&&s.t<dw&&r>=2)return 6;
 return 0;
}
int chT(const S&s){int c=0;for(int x:s.c)c+=!!(x&Sat);return c;}
template<class F>void gen(const S&s,bool b,F fn){
 int used=0;for(int x:s.c)used|=x;
 int jobs[]={64,128,256,8,16,32,4096,1,2,4,Sat,0}; if(b){jobs[0]=8;jobs[3]=64;}if(b){jobs[10]=jobs[1];jobs[1]=Sat;}
 for(int j:jobs){
  if(j==1&&b)continue;
  if(j==Sat){
    if(armed&&b&&s.tagged&&s.t<4&&chT(s)<2)for(int i=0;i<K;i++){
     int x=s.c[i];if((x&(Dirty|Sat|3|24)))continue;
     if(i&&x==s.c[i-1])continue;
     if(fn(Sat,i))return;
    }
    continue;
  }
  if(j==4096&&!b)continue;
  if((j==1&&!s.u)||(j==2&&!s.a)||(j==4&&!s.e)||(j==8&&!s.d)||(j==16&&!s.h)||(j>32&&(j&used)))continue;
  if(b&&(j==0||j==2||j==4||j==16))continue;
  if(j==0){if(fn(j,0))return;continue;}
  int mask=j==1?(4568|Sat):j==2?(464|Sat):j==4?464:j==8?33:j==16?39:j==32?24:j==4096?4097:7|(b?j*8:0);
  for(int i=0;i<K;i++){
   int x=s.c[i];
   if((i&&x==s.c[i-1])||(x&mask)||(b&&j==1&&!(x&1))||(b&&j==32&&(x&32)))continue;
   if(!b&&j==32){
      if(armed&&!(x&32)&&fn(3616,i))return;
      if(!(x&32)){for(int a=1;a<=4;a*=2)if(fn(j|((7-a)<<9)|Dirty,i))return;}
      else if(fn(3616|Dirty,i))return;
   }else if(fn(j==32?j|Dirty:j,i))return;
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
int exits[12]={},rows=0;
void emit(const S&s,bool b){
 int t=check(s,b);if(t>0){exits[t]++;return;}
 if(t<0)exit(4);
 int k=slot(s,b),j=mem[k].k;
 if(j==99000)return;if(j<=0)exit(5);mem[k].k=99000;j--;
 if(b){rows++;{s.print();printf(" %d %d\n",j/8,j%8);}emit(s.step(j/8,j%8),0);}
 else gen(s,b,[&](int j,int i){emit(s.step(j,i),1);return false;});
}
// No argument for the plain book. Pass "armed" to enable the extra vertices.
int main(int argc,char**){
 armed=argc>1;
 mem=(cell*)calloc(N,sizeof(cell));
 if(!mem||!dfs(S{},false))return 1;
 emit(S{},false);
}
