"""Exact arithmetic stress test of the short proof. No hull code.
The generated objects are signed integer measures, not all binary images.
"""
from math import comb, gcd
from collections import Counter
from itertools import combinations
from random import Random
from functools import reduce

def det(a,b):return a[0]*b[1]-a[1]*b[0]
def apply(T,v):return tuple(sum(a*b for a,b in zip(row,v)) for row in T)
def compose(A,B):return tuple(tuple(apply(A,col)[i] for col in zip(*B)) for i in range(2))
def prim(v,p):
    assert v!=(0,0)
    while all(x%p==0 for x in v):v=tuple(x//p for x in v)
    return v

def cl(v,p):
    a,b=v
    return None if not b%p else (a*pow(b,-1,p))%p

def val(n,p):
    assert n
    k=0
    while not n%p:n//=p;k+=1
    return k

def normalize(ds,p):
    T=((1,0),(0,1))
    prev=None
    steps=0
    while True:
        v=[prim(apply(T,d),p) for d in ds]
        pot=sum(val(det(a,b),p) for a,b in combinations(v,2))
        if prev is not None:assert pot==prev
        k,t=Counter(cl(d,p) for d in v).most_common(1)[0]
        if k is not None:T=compose(((0,1),(1,-k)),T)
        if t<=3:
            assert 7<=(p+1)*t
            return T,t,steps
        T=compose(((p,0),(0,1)),T)
        prev=pot+21-6*t
        steps+=1

def witness(ds):
    w={(0,0):1}
    for a,b in ds:
        z=Counter(w)
        for (x,y),n in w.items():z[x+a,y+b]-=n
        w={k:v for k,v in z.items() if v}
    return w

def check(ds):
    q=len(ds)
    p={7:2,8:3,9:5}[q]
    assert all(comb(q,i)%p for i in range(q+1))
    T,t,steps=normalize(ds[:7],p)
    assert det(*T)!=0
    W={apply(T,r):m for r,m in witness(ds).items()}
    def layer(d):return [sum(m*x**i*y**(d-i) for (x,y),m in W.items()) for i in range(d+1)]
    for d in range(q):assert not any(layer(d))
    h=layer(q)
    g=reduce(gcd,h)
    assert g>0
    a=next(i for i,c in enumerate(h) if (c//g)%p)
    e=sum(cl(prim(apply(T,v),p),p) is None for v in ds[7:])
    assert a==t+e and 20<=(a+1)*(q-a+1)<=len(W)
    return a,steps,len(W)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    print('Known witness, pivot / steps / support:',check([(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1),(1,-2)]))
    rng=Random(7325)
    for q,p in [(7,2),(8,3),(9,5)]:
        pivots=Counter()
        rounds=[]
        for trial in range(80):
            ds=[]
            while len(ds)<7:
                d=(rng.randint(-8,8),rng.randint(-8,8))
                if d!=(0,0) and all(det(d,e) for e in ds):ds.append(d)
            ds.extend(rng.choices(ds,k=q-7))
            shear=((1,0),(p**(trial%3),p**(trial%6)))
            a,r,n=check([apply(shear,d) for d in ds])
            pivots[a]+=1
            rounds.append(r)
        print('q',q,'p',p,'pivots',dict(sorted(pivots.items())),'max descent steps',max(rounds))
