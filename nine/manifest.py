"""Compact interchange format for the ordered tables. Each index is two base-90 digits."""
from pathlib import Path
import sys
HULLS = (17,16,15,14,18)


def pack(folder):
    files = [Path(folder, 'tbl'+str(h)) for h in HULLS]
    alphabet = sorted({r for f in files for line in f.open() for r in line.split()})
    assert len(alphabet) < 90**2
    codes = {row:chr(33+i//90)+chr(33+i%90) for i,row in enumerate(alphabet)}
    base = Path(__file__).resolve().parent
    (base/'views.txt').write_text(''.join(r+'\n' for r in alphabet))
    for h,f in zip(HULLS,files):
        tables = sorted({''.join(codes[r] for r in line.split()) for line in f.open()})
        assert all(len(t)==14 for t in tables)
        (base/f'case{h}.txt').write_text(''.join(t+'\n' for t in tables))
        print(h,len(tables))


if __name__=='__main__':
    pack(sys.argv[1])
