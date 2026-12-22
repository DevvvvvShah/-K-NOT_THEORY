#!/usr/bin/env python3
"""knots.py BASE.words NEW.words: knot types (Jones polynomial, up to mirror) lost or gained by NEW."""
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0])
from jones import jones
M=str.maketrans('ud','du')
def types(f):
    S={}
    for l in open(f):
        w=l.split()[-1]; j=jones(w)
        if j!=((0,1),): j=min(j,jones(w.translate(M))); S[j]=S.get(j,0)+1
    return S
a,b=types(sys.argv[1]),types(sys.argv[2])
print(sys.argv[2],'| base classes',len(a),sum(a.values()),'words | new',len(b),sum(b.values()),'| missing',len(set(a)-set(b)),'extra',len(set(b)-set(a)))
sys.exit(1 if set(a)-set(b) else 0)
