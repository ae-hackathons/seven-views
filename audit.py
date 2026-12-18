"""Third enumeration. No ordering or tie-position convention for the extras."""
from itertools import combinations, combinations_with_replacement
from collections import Counter


def menus(h, i):
    # Traverse in boundary order starting just after edge i. One ascending
    # chain of 7, one descending chain of h-7. Append arbitrary extra levels.
    for m in range(7,9):
        for a in combinations(range(m),7):
            for b in combinations(range(m),h-7):
                if min(a) or min(b) or max(a)!=m-1 or max(b)!=m-1:
                    continue
                boundary = a + b[::-1]
                k = (i+1)%h
                boundary = boundary[-k:] + boundary[:-k]
                for extra in combinations_with_replacement(range(m),16-h):
                    row = boundary + extra
                    if all(row.count(j) in (2,4) for j in range(m)):
                        yield row
                        if extra[0] != extra[-1]:
                            yield boundary + extra[::-1]


def state(row):
    # Two bits per comparison in thermometer order: 00, 01, 11.
    key = tied = 0
    for i,j in combinations(range(16),2):
        key = (key << 2) | (0 if row[i]<row[j] else 1 if row[i]==row[j] else 3)
        tied = (tied << 1) | (row[i]==row[j])
    return key,tied


def ordered(h):
    opts = [[(r,*state(r)) for r in menus(h,i)] for i in range(7)]
    assert all(len(o)==(6 if h==15 else 73) for o in opts)
    # Each point pair changes sign exactly once per half-turn. The total
    # variation, including the final step to minus the initial row, is 240.
    def extend(path, prev, ties, cost, end):
        if len(path)==7:
            yield path
            return
        for r,key,t in opts[len(path)]:
            if ties & t:
                continue
            new = cost + (prev^key).bit_count()
            if new + (key^end).bit_count() == 240:
                yield from extend(path+[r],key,ties|t,new,end)
    for r,key,t in opts[0]:
        end,_ = state(tuple(-v for v in r))
        yield from extend([r],key,t,0,end)


def canonical(path,h):
    if h==15:
        return None, path
    # Locate the unique tie or the gap where the extras exchange order.
    gaps = [j for j,r in enumerate(path) if r[14]==r[15]]
    if gaps:
        tie, k = 0,gaps[0]
    else:
        tie = None
        k = next((i for i in range(1,7) if (path[i][14]<path[i][15]) !=
                  (path[i-1][14]<path[i-1][15])),0)
    extended = path+[tuple(max(r)-x for x in r) for r in path]
    a = extended[k:k+7]
    swap = a[1][14]>a[1][15]
    result = [r[k:14]+r[:k]+(r[14:][::-1] if swap else r[14:]) for r in a]
    assert all(r[14]<r[15] for r in result[int(tie==0):])
    return tie,result


def main():
    from hull import tables, encode
    for h in (15,14):
        found = Counter()
        for path in ordered(h):
            tie,rows = canonical(path,h)
            found[tie,' '.join(''.join(map(str,r)) for r in rows)] += 1
        for t in ([None] if h==15 else [0,None]):
            counts = {code:n for (tie,code),n in found.items() if t==tie}
            assert set(counts) == {encode(table) for table in tables(h,t)}
            assert set(counts.values()) == {1 if h==15 else 14}
            print(h,t,sum(counts.values()),len(counts),flush=True)


if __name__ == '__main__':
    main()
