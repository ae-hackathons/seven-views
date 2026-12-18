from itertools import permutations


def cycles(rows):
    match={}
    for i,r in enumerate(rows):
        if len(set(r))!=9:continue
        match[i]=tuple(next(j for j in range(18) if j!=k and r[j]==r[k]) for k in range(18))
    lookup={p:i for i,p in match.items()}
    for i,j in permutations(match,2):
        a=match[i];b=match[j]
        k=lookup.get(tuple(b[a[b[x]]] for x in range(18)))
        if k is None:continue
        c=match[k]
        l=lookup.get(tuple(c[b[c[x]]] for x in range(18)))
        if len({i,j,k,l})!=4 or l is None:continue
        js=[0]
        for _ in range(8):js.append(a[b[js[-1]]])
        if len(set(js))==9 and a[b[js[-1]]]==0:
            return (i,j,k,l),js
