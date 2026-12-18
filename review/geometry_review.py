"""Independent necessary-condition checks, using only Python's standard library.
Run from tomography/review with python3 -B geometry_review.py.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'nine'))
import menus

def brute_rows(h,a):
    # Start with completely unrestricted ranks for extras. Do not
    # fill deficits, allocate pairs, or assume any extra-label order.
    for m in range(7,10):
        levels=range(m)
        for left in combinations(levels,a):
            if left[0]!=0 or left[-1]!=m-1:continue
            for right in combinations(levels,h-a):
                if right[0]!=0 or right[-1]!=m-1:continue
                hull=left+right[::-1]
                for extra in product(levels,repeat=18-h):
                    row=hull+extra
                    if all(row.count(j) in (2,4,6) for j in levels):
                        yield row

def audit_patterns():
    for h in range(14,19):
        reps=list(menus.patterns(h))
        expanded=set()
        for rep in reps:
            # Reflection maps the initial vertex of edge i to the
            # terminal vertex of edge -1-i before relabeling.
            for start in range(h):
                for sign in (1,-1):
                    expanded.add(tuple(sorted((start+(j if sign==1 else -1-j))%h for j in rep)))
        expected=set()
        for w in combinations(range(h),14):
            if all(0 < (w[(i+7)%14]-w[i])%h <= 9 for i in range(14)):
                expected.add(w)
        assert expanded==expected
        lengths=sorted({(w[(i+7)%14]-w[i])%h for w in expected for i in range(14)})
        sizes={}
        for a in lengths:
            brute=Counter(brute_rows(h,a))
            assert brute==Counter(menus.template(h,a))
            sizes[a]=sum(brute.values())
        print('h',h,'raw',len(expected),'representatives',len(reps),'rows by length',sizes,flush=True)

def det(a,b): return a[0]*b[1]-a[1]*b[0]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def hull(pts):
    def half(seq):
        out=[]
        for v in seq:
            while len(out)>=2 and det(sub(out[-1],out[-2]),sub(v,out[-1]))<=0:
                out.pop()
            out.append(v)
        return out[:-1]
    return half(sorted(pts))+half(sorted(pts,reverse=True))

def audit_pair(w,dirs,stats):
    # Construct the extreme polygon by cross products. Independently
    # find all selected edges and compare with the support endpoints.
    poly=hull(w)
    h=len(poly)
    ds=[sub(poly[(i+1)%h],poly[i]) for i in range(h)]
    q=[i for i,d in enumerate(ds) if any(det(d,e)==0 for e in dirs)]
    assert len(q)==14 and h>=14
    stats['pairs']+=1
    for k,u in enumerate(q):
        v=q[(k+7)%14]
        d=ds[u]
        assert det(d,ds[v])==0 and dot(d,ds[v])<0
        assert all(det(d,ds[q[(k+j)%14]])>0 for j in range(1,7))
        vals={x:det(d,x) for x in w}
        for step,start,n in [(1,u+1,(v-u)%h),(-1,u,(u-v)%h)]:
            ch=[poly[(start+j*step)%h] for j in range(n)]
            assert vals[ch[0]]==min(vals.values()) and vals[ch[-1]]==max(vals.values())
            assert all(vals[x]<vals[y] for x,y in zip(ch,ch[1:]))
            for y in ch:
                for x in w:
                    if x!=y and vals[x]==vals[y]:
                        assert step*dot(d,sub(y,x))>0
                        assert step*det(ds[q[(k+1)%14]],sub(x,y))>0
                        stats['endpoint tests']+=1
        for value in set(vals.values()):
            pts=[x for x in w if vals[x]==value]
            assert sum(w[x] for x in pts)==0
            if len(pts)>2 and value in (min(vals.values()),max(vals.values())):stats['crowded supports']+=1
            if not any(x in poly for x in pts):stats['extras-only levels']+=1
        for x,y in combinations(w,2):
            vals2=[det(ds[q[(k+j)%14]],sub(x,y)) for j in range(7)]
            sig=[(z>0)-(z<0) for z in vals2]
            assert sig.count(0)<=1
            assert sum(abs(a-b) for a,b in zip(sig,sig[1:]+[-sig[0]]))==2
            stats['pair sweeps']+=1

def positive_controls():
    ds=[(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1),(1,-2)]
    w={(0,0):1}
    for a,b in ds:
        z=Counter(w)
        for (x,y),m in w.items():z[x+a,y+b]-=m
        w={p:m for p,m in z.items() if m}
    stats=Counter()
    for offset in [(0,0),(37,0),(31,23),(23,23)]:
        z=w.copy()
        if offset!=(0,0):
            for (x,y),m in w.items():z[x+offset[0],y+offset[1]]=-m
        assert set(z.values())=={-1,1}
        for a,b,c,d in [(1,0,0,1),(0,1,1,0),(5,-31,3,19),(4123,5119,-197,991)]:
            def tr(p):
                x,y=p
                return a*x+b*y,c*x+d*y
            audit_pair({tr(p):m for p,m in z.items()},list(map(tr,ds)),stats)
    assert stats['crowded supports'] and stats['extras-only levels']
    print(dict(stats))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    audit_patterns()
    positive_controls()
