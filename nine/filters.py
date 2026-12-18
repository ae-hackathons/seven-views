from itertools import combinations
P=list(combinations(range(1,18),2))
BIT=[[0]*18 for _ in range(18)]
for i,(x,y) in enumerate(P): BIT[x][y]=BIT[y][x]=1<<i


def chords(r):
    return [(r.index(a),b) for b,a in enumerate(r) if r.index(a)!=b]


def allowed(t):
    piv={}
    for row in t:
        for (a,b),(c,d) in combinations(chords(row),2):
            r=BIT[a][c]^BIT[a][d]^BIT[b][c]^BIT[b][d]
            while r:
                j=r.bit_length()-1
                if j not in piv:
                    piv[j]=r
                    break
                r^=piv[j]
    basis=[]
    for i in range(len(P)):
        if i not in piv:
            v=1<<i
            for j in sorted(piv):
                if (piv[j]&v).bit_count()%2:v|=1<<j
            basis.append(v)
    v=0
    for k in range(1,1<<len(basis)):
        v ^= basis[(k&-k).bit_length()-1]
        x,y=P[v.bit_length()-1]
        if all(bool(v&BIT[i][j]) == ((bool(v&BIT[i][x]) and bool(v&BIT[y][j]))^(bool(v&BIT[i][y]) and bool(v&BIT[x][j]))) for i,j in P):
            return True
    return False
