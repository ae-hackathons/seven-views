"""Generate all possible single views of an 18-point support."""
from itertools import combinations,combinations_with_replacement,permutations
from functools import lru_cache


def patterns(h):
    # Entries are the indices of the 14 prescribed edges, starting at zero.
    for rest in combinations(range(1,h),13):
        q=(0,)+rest
        if any(max(y-x,h-y+x)>9 for x,y in zip(q,q[7:])):
            continue
        if any(tuple(sorted((s*(x-y))%h for x in q))<q for s in (1,-1) for y in q):
            continue
        yield q


@lru_cache(None)
def template(h,a):
    out=[]
    for m in range(max(a,h-a),10):
        for l in combinations(range(1,m-1),a-2):
            for r in combinations(range(1,m-1),h-a-2):
                v=(0,)+l+(m-1,m-1)+r[::-1]+(0,)
                odd=tuple(k for k in range(m) if v.count(k)%2)
                if len(odd)>18-h:continue
                for dup in combinations_with_replacement(range(m),(18-h-len(odd))//2):
                    if any(k not in v+dup for k in range(m)):continue
                    for e in sorted(set(permutations(odd+dup+dup))):
                        out.append(v+e)
    return out


def menu(h,i,j):
    for row in template(h,j-i):
        k=i+1
        yield row[h-k:h]+row[:h-k]+row[h:]


if __name__=='__main__':
    import sys
    h=int(sys.argv[1])
    for q in patterns(h):
        print(' '.join(map(str,q)))
        for i,j in zip(q,q[7:]):
            rows=list(menu(h,i,j))
            print(len(rows))
            for r in rows:print(''.join(map(str,r)))
