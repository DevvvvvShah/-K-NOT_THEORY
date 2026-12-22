// for each closed word: least number of corner flips after which a curtain is free (shorter polygon) or (psiZ,psiY) is smaller
#include <bits/stdc++.h>
using namespace std; typedef vector<signed char> W;
const int DX[6]={1,-1,0,0,0,0},DY[6]={0,0,1,-1,0,0},DZ[6]={0,0,0,0,1,-1};
static int id(int x,int y,int z){return (x+64)|((y+64)<<7)|((z+64)<<14);}
struct P{vector<array<int,3>>v;unordered_set<int>s;};
static P pos(const W&w){P p;int x=0,y=0,z=0;for(char d:w){p.v.push_back({x,y,z});p.s.insert(id(x,y,z));x+=DX[d];y+=DY[d];z+=DZ[d];}return p;}
static bool shorter(const W&w,const P&p){int n=w.size();for(int i=0;i<n;i++){int d=w[i];bool fr=true;for(int k=1;k+2<=n;k++){int e=w[(i+k)%n];if(e/2==d/2)break; if(k>=2){auto&q=p.v[(i+k)%n]; if(p.s.count(id(q[0]-DX[d],q[1]-DY[d],q[2]-DZ[d]))){fr=false;break;}}
   if(w[(i+k+1)%n]==(d^1)) {return true;} }}return false;}
static pair<int,int> psi(const P&p){int mz=99,my=99,sz=0,sy=0;for(auto&q:p.v){mz=min(mz,q[2]);my=min(my,q[1]);sz+=q[2];sy+=q[1];}int n=p.v.size();return {sz-n*mz,sy-n*my};}
static string canon(const W&w){string s(w.begin(),w.end());return s;} // flips keep the start index
int main(int c,char**a){int maxd=atoi(a[1]);size_t cap=atoi(a[2]);string l;map<int,int>H1,H2;int tot=0,over=0;map<char,int>m{{'e',0},{'w',1},{'n',2},{'s',3},{'u',4},{'d',5}};
 while(getline(cin,l)){ {istringstream is(l);string t;string b;while(is>>t)if(t.size()>b.size())b=t;l=b;} if(l.size()<8)continue;W w;bool ok=true;for(char ch:l){if(!m.count(ch)){ok=false;break;}w.push_back(m[ch]);}if(!ok)continue;tot++;
  int n=w.size();P p0=pos(w);auto ps0=psi(p0);int fs=-1,fp=-1;unordered_set<string>seen{canon(w)};vector<W>cur{w};bool ov=false;
  for(int dep=0;dep<=maxd&&!cur.empty()&&fs<0;dep++){vector<W>nx;for(auto&u:cur){P p=pos(u);if(fs<0&&shorter(u,p)){fs=dep;break;}if(fp<0&&dep&&psi(p)<ps0)fp=dep;
     if(seen.size()<cap){for(int i=0;i<n;i++){int j=(i+1)%n;if(u[i]/2==u[j]/2)continue;auto&q=p.v[i];if(p.s.count(id(q[0]+DX[u[j]],q[1]+DY[u[j]],q[2]+DZ[u[j]])))continue;W v=u;swap(v[i],v[j]);
        // keep translation: start vertex changes only if j==0
        if(seen.insert(canon(v)).second)nx.push_back(v);}}else ov=true;}cur.swap(nx);}
  if(ov&&fs<0)over++;H1[fs]++; int best=fs<0?fp:(fp<0?fs:min(fs,fp));H2[best]++;}
 printf("words %d cap-hit %d\n shorter after k flips:",tot,over);for(auto&x:H1)printf(" %d:%d",x.first,x.second);printf("\n shorter or lower psi:");for(auto&x:H2)printf(" %d:%d",x.first,x.second);puts("");}
