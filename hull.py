"""Enumerate ordered projection tables for 16 points with 15 or 14 vertices."""
from itertools import combinations
from collections import Counter

PAIRS = list(combinations(range(16), 2))
ALL = (1 << len(PAIRS)) - 1


def rows(h, i, together):
    # Edge i goes from vertex i to vertex i+1. The opposing edge is i+7.
    # The single unprescribed edge for h=15 is edge 14.
    a = [(i+j) % h for j in range(1, 8)]
    b = [(i-j) % h for j in range(h-7)]
    if h == 15:
        for j in range(1, 7):
            yield list(zip(a[:j]+[15]+a[j:], b))
    elif together:
        base = list(zip(a,b))
        for j in range(7):
            yield base[:j]+[base[j]+(14,15)]+base[j+1:]
        for j in range(1, 7):
            yield base[:j]+[(14,15)]+base[j:]
    else:
        # Pick one unmatched vertex on each chain. Label 14 has lower
        # projection than 15. If both gaps coincide, either order works.
        for j in range(1, 6):
            for k in range(1, 6):
                if j <= k:
                    yield list(zip(a[:k+1]+[15]+a[k+1:], b[:j]+[14]+b[j:]))
                if k <= j:
                    yield list(zip(a[:k]+[14]+a[k:], b[:j+1]+[15]+b[j+1:]))


def signs(row):
    level = {v: j for j, block in enumerate(row) for v in block}
    assert len(level) == 16 and sum(map(len,row)) == 16
    return tuple(sum(1 << k for k, (a,b) in enumerate(PAIRS)
                     if s*(level[a]-level[b]) > 0) for s in (1,-1))


def tables(h,tie):
    options = [[(r,*signs(r)) for r in rows(h,i,i==tie)] for i in range(7)]
    def extend(path, pos, neg, zero, no_pos, no_neg):
        if len(path) == 7:
            yield path
            return
        for row,p,n in options[len(path)]:
            z = ALL ^ (p | n)
            if p & no_pos or n & no_neg or z & (zero | no_pos | no_neg):
                continue
            # Once a strict sign ends it cannot return. A tie followed
            # by a strict sign forbids its opposite for the rest of the sweep.
            yield from extend(path+[row], pos|p, neg|n, zero|z,
                              no_pos | (pos & ~p) | (zero & n),
                              no_neg | (neg & ~n) | (zero & p))
    yield from extend([],0,0,0,0,0)


def edges(row):
    return [(block[0],q) for block in row for q in block[1:]]


def parity_possible(table):
    """Test for a nonzero alternating solution of the minor equations mod 2."""
    pivots = {}
    for row in table:
        for (a,b),(c,d) in combinations(edges(row),2):
            r = BIT[a][c] ^ BIT[b][c] ^ BIT[a][d] ^ BIT[b][d]
            while r:
                j = r.bit_length()-1
                if j not in pivots:
                    pivots[j] = r
                    break
                r ^= pivots[j]
    basis = []
    for i in range(105):
        if i not in pivots:
            v = 1 << i
            for j in sorted(pivots):
                if (v & pivots[j]).bit_count() % 2:
                    v |= 1 << j
            basis.append(v)
    # For a nonzero entry xy, the Grassmann-Plücker identity determines
    # every other entry from the x and y columns.
    v = 0
    for k in range(1, 1 << len(basis)):
        v ^= basis[(k & -k).bit_length()-1]
        x, y = MINORS[v.bit_length()-1]
        if all(bool(v & BIT[i][j]) ==
               ((bool(v & BIT[i][x]) and bool(v & BIT[y][j])) ^
                (bool(v & BIT[i][y]) and bool(v & BIT[x][j])))
               for i,j in MINORS):
            return True
    return False


MINORS = list(combinations(range(1,16),2))
BIT = [[0]*16 for _ in range(16)]
for i,(a,b) in enumerate(MINORS):
    BIT[a][b] = BIT[b][a] = 1 << i


def encode(table):
    def line(row):
        level = {v:str(j) for j,block in enumerate(row) for v in block}
        return ''.join(level[i] for i in range(16))
    return ' '.join(map(line,table))


def connectivity(table):
    # In a four-point block keep all six edges, not just a chosen pairing.
    graphs = []
    for row in table:
        adj = [0]*16
        for block in row:
            mask = sum(1 << v for v in block)
            for v in block:
                adj[v] = mask
        graphs.append(adj)
    for a,b,c,d,e in combinations(graphs,5):
        seen, todo = 1, 1
        while todo and seen != 65535:
            v = (todo & -todo).bit_length()-1
            new = (a[v]|b[v]|c[v]|d[v]|e[v]) & ~seen
            todo = (todo ^ (1 << v)) | new
            seen |= new
        if seen != 65535:
            return 'five-view cut'
    # Every point has at least seven neighbors, one per direction.
    # A cut deleting <=3 vertices leaves a larger side of size >=7.
    # It lies among the <=8 nonneighbors of any vertex on the other side.
    non = [65535 ^ (graphs[0][v] | graphs[1][v] | graphs[2][v] |
                    graphs[3][v] | graphs[4][v] | graphs[5][v] | graphs[6][v])
           for v in range(16)]
    for mask in set(non):
        side = [i for i in range(16) if (mask >> i) & 1]
        assert len(side) <= 8
        for size in range(7,len(side)+1):
            for group in combinations(side,size):
                opposite = 65535
                for i in group:
                    opposite &= non[i]
                if opposite.bit_count()+size >= 13:
                    return 'vertex cut'
    return None


def forced_zero(table,h):
    """Exact integer row reduction. Return a forced collinear hull triple."""
    from math import gcd

    def reduce_row(r):
        while any(r):
            j = next(i for i,v in enumerate(r) if v)
            if j not in pivots:
                return j, r
            p = pivots[j]
            r = [p[j]*a - r[j]*b for a,b in zip(r,p)]
            g = gcd(*r)
            if g > 1:
                r = [x//g for x in r]
        return None, r

    pivots = {}
    for row in table:
        for (a,b),(c,d) in combinations(edges(row),2):
            r = [0]*105
            # det(Pa-Pb, Pc-Pd), with P0 translated to the origin
            for i,j in ((a,c),(b,d),(c,b),(d,a)):
                if BIT[i][j]:
                    r[BIT[i][j].bit_length()-1] += 1 if i < j else -1
            col, reduced = reduce_row(r)
            if col is not None:
                pivots[col] = reduced
    for k,(i,j) in enumerate(MINORS):
        if j < h:
            unit = [0]*105
            unit[k] = 1
            if reduce_row(unit)[0] is None:
                return (0,i,j)
    return None


CASES = [(15,None),(14,0),(14,None)]


def run(h,tie):
    stats = Counter()
    for table in tables(h,tie):
        stats['ordered'] += 1
        if (cut := connectivity(table)) is not None:
            stats[cut] += 1
        elif not parity_possible(table):
            stats['parity'] += 1
        elif (triple := forced_zero(table,h)) is not None:
            stats[triple] += 1
        else:
            print('Unresolved:', encode(table))
            stats['unresolved'] += 1
    print(h, tie, dict(stats), flush=True)
    return stats


if __name__ == '__main__':
    for case in CASES:
        run(*case)
