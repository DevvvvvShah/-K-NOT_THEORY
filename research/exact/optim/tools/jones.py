from collections import defaultdict
V={'e':(1,0,0),'w':(-1,0,0),'n':(0,1,0),'s':(0,-1,0),'u':(0,0,1),'d':(0,0,-1)}
def jones(word):
    P=[(0,0,0)]
    for c in word: P.append(tuple(a+b for a,b in zip(P[-1],V[c])))
    assert P[-1]==P[0] and len(set(P))==len(word), "not a polygon"
    a,b=0.013711,0.007337
    Q=[(x-a*z,y-b*z,z) for x,y,z in P]
    n=len(word); hits=defaultdict(list); X=[]
    for i in range(n):
        p,p2=Q[i],Q[i+1]; r=(p2[0]-p[0],p2[1]-p[1])
        for j in range(i+2,n):
            if i==0 and j==n-1: continue
            q,q2=Q[j],Q[j+1]; s=(q2[0]-q[0],q2[1]-q[1])
            den=r[0]*s[1]-r[1]*s[0]
            if abs(den)<1e-12: continue
            t=((q[0]-p[0])*s[1]-(q[1]-p[1])*s[0])/den; u=((q[0]-p[0])*r[1]-(q[1]-p[1])*r[0])/den
            if 0<t<1 and 0<u<1:
                zi=p[2]+t*(p2[2]-p[2]); zj=q[2]+u*(q2[2]-q[2])
                over,under=(i,j) if zi>zj else (j,i)
                sgn=1 if (den>0)==(over==i) else -1   # sign of cross(over,under)
                c=len(X); X.append(sgn)
                hits[i].append((t,c,i==over)); hits[j].append((u,c,j==over))
    seq=[(c,o) for i in range(n) for _,c,o in sorted(hits[i])]
    m=len(seq)
    if not m: return ((0,1),)
    inc={}; 
    for k,(c,o) in enumerate(seq): inc[(c,o)]=(k,(k+1)%m)
    pds=[]; w=0
    for c,sg in enumerate(X):
        ui,uo=inc[(c,False)]; oi,oo=inc[(c,True)]
        # counterclockwise from incoming under strand
        pds.append((ui,oo,uo,oi) if sg>0 else (ui,oi,uo,oo)); w+=sg
    states={frozenset():{0:1}}; left=list(pds); open_=set()
    while left:
        x=max(left,key=lambda x:len(open_&set(x))); left.remove(x)
        for e in x: open_^={e}
        new=defaultdict(lambda:defaultdict(int))
        for match,poly in states.items():
            for pairs,da in ((((x[0],x[1]),(x[2],x[3])),1),(((x[0],x[3]),(x[1],x[2])),-1)):
                M=dict()
                for p,q in match: M[p]=q; M[q]=p
                loops=0
                for p,q in pairs:
                    e1=M.pop(p,None)
                    if e1 is not None: M.pop(e1,None)
                    if p==q: loops+=1; continue
                    if e1==q: loops+=1; continue
                    e2=M.pop(q,None)
                    if e2 is not None: M.pop(e2,None)
                    s=p if e1 is None else e1; t=q if e2 is None else e2
                    M[s]=t; M[t]=s
                key=frozenset((p,q) for p,q in M.items() if p<q)
                cur={k+da:v for k,v in poly.items()}
                for _ in range(loops):
                    nx=defaultdict(int)
                    for k,v in cur.items(): nx[k+2]-=v; nx[k-2]-=v
                    cur=nx
                for k,v in cur.items(): new[key][k]+=v
        states=new
    br=states[frozenset()]
    # divide by d = -A^2-A^-2 once
    br=dict(br); quo={}
    while any(br.values()):
        hi=max(k for k,v in br.items() if v); c=br[hi]
        quo[hi-2]=-c; br[hi]-=c; br[hi-4]=br.get(hi-4,0)-c
    sign=-1 if w%2 else 1
    return tuple(sorted((k-3*w,sign*v) for k,v in quo.items() if v))
