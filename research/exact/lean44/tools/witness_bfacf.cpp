// BFACF annealing: shrink a lattice polygon keeping its knot type (made the words of L42/WitnessData.lean).
// usage: witness_bfacf NAME WORD TARGET_LENGTH SECONDS [SEED]  ->  "NAME LEN WORD"
#include <bits/stdc++.h>
using namespace std;
static const char* L="ewnsud";
struct P{int x,y,z;};
static const P V[6]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
static inline long long key(P p){return ((long long)(p.x+1000)<<40)|((long long)(p.y+1000)<<20)|(p.z+1000);}
int main(int argc,char**argv){
  string name=argv[1], w0=argv[2]; int target=atoi(argv[3]); double seconds=atof(argv[4]);
  string best=w0;
  for(int restart=0;;restart++){
    mt19937_64 g(restart*7919+1+(argc>5?atoll(argv[5])*1000003LL:0)); vector<int> w; for(char c:w0) w.push_back(strchr(L,c)-L);
    unordered_set<long long> occ; vector<P> pos; P p{0,0,0}; for(int d:w){pos.push_back(p);occ.insert(key(p));p={p.x+V[d].x,p.y+V[d].y,p.z+V[d].z};}
    auto t0=chrono::steady_clock::now();
    auto add=[](P a,int d){return P{a.x+V[d].x,a.y+V[d].y,a.z+V[d].z};};
    double z=0.20; // fugacity of +2 moves, cycled below
    for(long long it=0;;it++){
      if((it&0xfffff)==0){
        double el=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
        if(el>seconds/8) break;
      }
      if((it&0x3ffff)==0){ static const double Z[]={0.205,0.17,0.13,0.09,0.05,0.12,0.18}; z=Z[((it>>18)+restart)%7]; }
      int n=w.size(); int i=g()%n; int a=w[i]; int b=g()%6; if(b/2==a/2) continue;
      int pr=(i+n-1)%n, nx=(i+1)%n;
      bool pm=w[pr]==b, nm=w[nx]==(b^1);
      // push edge i in direction b
      if(pm&&nm){ // remove two edges
        P q=pos[i]; occ.erase(key(q)); occ.erase(key(pos[nx]));
        P nv=add(pos[pr],a); occ.insert(key(nv));
        // new word: replace (b, a, -b) by a
        vector<int> nw; vector<P> np; for(int k=0;k<n;k++){ if(k==pr){nw.push_back(a); np.push_back(pos[pr]);} else if(k==i||k==nx) continue; else {nw.push_back(w[k]); np.push_back(pos[k]);} }
        w.swap(nw); pos.swap(np);
        if((int)w.size()<(int)best.size()){ best.clear(); for(int d:w) best+=L[d]; if((int)best.size()<=target) goto done; }
      } else if(pm){ // (b, a) -> (a, b)
        P nv=add(pos[pr],a); if(occ.count(key(nv))) continue;
        occ.erase(key(pos[i])); occ.insert(key(nv)); pos[i]=nv; w[pr]=a; w[i]=b;
      } else if(nm){ // (a, -b) -> (-b, a)
        P nv=add(pos[i],b^1); if(occ.count(key(nv))) continue;
        occ.erase(key(pos[nx])); occ.insert(key(nv)); pos[nx]=nv; w[i]=b^1; w[nx]=a;
      } else { // a -> b a -b
        if((double)(g()%1000000)/1e6 > z) continue;
        if((int)w.size()>=target+40) continue;
        P u=add(pos[i],b), v=add(u,a); if(occ.count(key(u))||occ.count(key(v))) continue;
        occ.insert(key(u)); occ.insert(key(v));
        w[i]=b; w.insert(w.begin()+i+1,{a,b^1}); pos.insert(pos.begin()+i+1,{u,v});
      }
    }
    if(restart>=7) break;
  }
done:
  printf("%s %zu %s\n",name.c_str(),best.size(),best.c_str());
}
