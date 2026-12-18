"""Cross-check hull.py with level subsets, local monotonicity and binary colorings."""
from itertools import combinations, product
from collections import Counter
from hull import CASES, tables, encode, parity_possible, forced_zero, connectivity


def possible(h, i, tie):
    # Choose levels occupied by each chain, then fill gaps with nonvertices.
    for m in ([7,8] if i == tie else [8]):
        for left in combinations(range(m), 7):
            for right in combinations(range(m), h-7):
                if left[0] or right[0] or left[-1]!=m-1 or right[-1]!=m-1:
                    continue
                a = [None]*h
                for j,k in enumerate(left):
                    a[(i+1+j)%h] = k
                for j,k in enumerate(right):
                    a[(i-j)%h] = k
                gaps = [k for k in range(m) for _ in range(2-a.count(k))]
                for extra in ([[k,k] for k in range(7)] if m==7 else [gaps]):
                    if h==14 and (extra[0]==extra[1]) != (i==tie):
                        continue
                    yield ''.join(map(str,a+extra))


def sweep(h,tie):
    choices = [list(possible(h,i,tie)) for i in range(7)]
    for first in choices[0]:
        # Relative to the first view, signs go same -> tied -> opposite.
        # A pair tied at the start instead keeps a fixed strict order.
        def state(row):
            same = tied = pos = neg = 0
            for k,(a,b) in enumerate(combinations(range(16),2)):
                if first[a] == first[b]:
                    if row[a]==row[b]:
                        return None
                    if row[a]>row[b]:
                        pos |= 1<<k
                    else:
                        neg |= 1<<k
                elif row[a]==row[b]:
                    tied |= 1<<k
                elif (row[a]>row[b]) == (first[a]>first[b]):
                    same |= 1<<k
            return same,tied,pos,neg
        opts = [[(r,state(r)) for r in choice] for choice in choices]
        def extend(path, last):
            if len(path)==7:
                yield ' '.join(path)
                return
            for row,s in opts[len(path)]:
                if s is None:
                    continue
                if last and ((s[0]|s[1]) & ~last[0] or s[2:] != last[2:]):
                    continue
                yield from extend(path+[row],s)
        yield from extend([first],None)


def components(rows):
    groups = [{i} for i in range(16)]
    for row in rows:
        head = {}
        for i,k in enumerate(row):
            j = head.setdefault(k,i)
            if groups[i] is not groups[j]:
                union = groups[i] | groups[j]
                for v in union:
                    groups[v] = union
    return [g for i,g in enumerate(groups) if min(g)==i]


def compatible(rows,u):
    # u, v, u XOR v must each be nonconstant. For each view, at least
    # one is constant within every block. Only v remains to be chosen.
    constraints = []
    for row in rows:
        pairs = [(i,row.index(k)) for i,k in enumerate(row)]
        if any(u[i]!=u[j] for i,j in pairs):
            constraints.append(pairs)
    for choices in product((0,1),repeat=len(constraints)):
        graph = [[] for _ in u]
        for bit,pairs in zip(choices,constraints):
            for i,j in pairs:
                delta = bit & (u[i]^u[j])
                graph[i].append((j,delta))
                graph[j].append((i,delta))
        v = {}
        consistent = True
        count = 0
        for i in range(16):
            if i in v:
                continue
            count += 1
            v[i] = 0
            todo = [i]
            while todo:
                j = todo.pop()
                for k,d in graph[j]:
                    if k not in v:
                        v[k] = v[j]^d
                        todo.append(k)
                    elif v[k]!=v[j]^d:
                        consistent = False
        if consistent:
            # Fix v[0]=0. Exclude the zero labeling and u if compatible.
            bad = int(not any(choices)) + int(all(choices))
            if (1 << (count-1)) > bad:
                return True
    return False


def colors(rows):
    # One of the three nonzero linear functionals on F2^2 must work
    # on at least three views. Enumerate all its component labelings.
    tested = set()
    for triple in combinations(rows,3):
        parts = components(triple)[1:]  # fix u[0]=0
        for n in range(1,len(parts)+1):
            for sub in combinations(parts,n):
                ones = set.union(*sub)
                u = tuple(int(i in ones) for i in range(16))
                if u not in tested and compatible(rows,u):
                    return True
                tested.add(u)
    return False


def collinear(rows,h):
    # Independent exact rational check using every within-block pair.
    import sympy as sp
    index = {p:k for k,p in enumerate(combinations(range(1,16),2))}
    system = []
    for row in rows:
        pairs = [(i,j) for i,j in combinations(range(16),2) if row[i]==row[j]]
        for (i,j),(k,l) in combinations(pairs,2):
            eq = [0]*105
            for a,x in [(i,1),(j,-1)]:
                for b,y in [(k,1),(l,-1)]:
                    if a and b and a!=b:
                        eq[index[min(a,b),max(a,b)]] += x*y*(1 if a<b else -1)
            system.append(eq)
    basis = sp.polys.matrices.DomainMatrix.from_list(system,sp.ZZ).to_sparse().nullspace().to_Matrix()
    return any(not any(basis[:,k]) for (a,b),k in index.items() if b<h)


if __name__ == '__main__':
    # Regular hexadecagon chord pattern over the reals. The necessary
    # tests should let this through, even though it need not lift to Z².
    regular = [[((i+j+1)%16,(i-j)%16) for j in range(8)] for i in range(7)]
    assert connectivity(regular) is None and parity_possible(regular)
    assert colors(encode(regular).split()) and forced_zero(regular,16) is None
    for h,tie in CASES:
        alt = set(sweep(h,tie))
        primary = {encode(t): parity_possible(t) for t in tables(h,tie)}
        assert alt == set(primary)
        stats = Counter()
        for code in alt:
            rows = code.split()
            accepted = colors(rows)
            assert primary[code] == accepted, code
            if not accepted:
                stats['no colors'] += 1
            elif collinear(rows,h):
                stats['collinear'] += 1
            else:
                raise AssertionError(code)
        print(h,tie,len(alt),stats,flush=True)
