"""Connect the browser demo to Bounds.lean and check a cyclic certificate."""
from pathlib import Path
import re, json
from ast import literal_eval
from collections import Counter
from nine.ap import cycles
from smoke import difference, SIX, xray

def check():
    root = Path(__file__).resolve().parent
    html = (root/'index.html').read_text()
    lean = (root/'Bounds.lean').read_text()
    def parse(name):
        return json.loads(re.search(r'const '+name+r'=(\[.*\])',html)[1])
    def declared(name):
        return literal_eval(re.search(r'private def '+name+r'[^\n]+\n  (\{.*\})',lean)[1])
    A,B = [set(map(tuple,pts)) for pts in parse('seed')]
    ds = list(map(tuple,parse('dirs')))
    assert A == declared('a10') and B == declared('b10')
    assert set(ds[:7]) == declared('views') and len(ds)==8 and not A&B
    # Reproduce Ghiglione's Table 3.1 product with the axis swap.
    p = {(0,0):1}
    for d in SIX+((2,-1),):
        p = difference(p,d)
    assert {(y+2,x-3):w for (x,y),w in p.items()} == {**dict.fromkeys(A,1),**dict.fromkeys(B,-1)}
    for d in ds:
        equal = xray(A,d) == xray(B,d)
        assert equal == (d in ds[:7])
        print('View',d,'matches' if equal else 'distinguishes the pair')
    # Every one-pixel edit changes exactly one line count in each view.
    for a in range(8):
        for b in range(-3,6):
            for d in ds[:7]:
                assert xray(A^{(a,b)},d) != xray(B,d)
                assert xray(A,d) != xray(B^{(a,b)},d)
    print('All 144 one-cell edits break all seven equalities.')
    views=(root/'nine/views.txt').read_text().splitlines()
    for line in (root/'nine/case17.txt').read_text().splitlines():
        rows=[views[(ord(a)-33)*90+ord(b)-33] for a,b in zip(line[::2],line[1::2])]
        cert=cycles(rows)
        if cert is None: continue
        ids,r=cert
        first=rows[ids[0]]
        s=[next(v for v in range(18) if v!=i and first[v]==first[i]) for i in r]
        assert len(set(r+s))==18
        for k,i in enumerate(ids):
            for j in range(9):
                assert rows[i][r[j]] == rows[i][s[(j+k)%9]]
        assert first[r[6]]!=first[r[3]]
        print('17-vertex example, zero-based labels. Rows in view order:')
        print(*rows,sep='\n')
        print('Four views',ids)
        print('r',r)
        print('s',s)
        print('Verified 36 ties. Ranks at r6 and r3 in first selected view:',first[r[6]],first[r[3]])
        return
    raise AssertionError('Missing certificate')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    check()
