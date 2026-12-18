"""Run the independent enumerators and compare the complete Lean input."""
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
from ap import cycles
from filters import allowed
from menus import patterns

ROOT = Path(__file__).resolve().parent


def read(path):
    return Counter(tuple(line.split()) for line in path.open())


def manifest(h):
    views = (ROOT/'views.txt').read_text().splitlines()
    result = Counter()
    for line in (ROOT/f'case{h}.txt').read_text().splitlines():
        assert len(line) == 14
        entry = tuple(views[90*(ord(a)-33)+ord(b)-33] for a,b in zip(line[::2],line[1::2]))
        assert all(len(r)==18 and set(r)<=set('012345678') for r in entry)
        result[entry] += 1
    return result


def run(work):
    def invoke(cmd, **kw):
        subprocess.run(cmd, check=True, **kw)

    for src in ('scan','audit','triple'):
        invoke(['c++','-std=c++17','-O3',ROOT/(src+'.cpp'),'-o',work/src])
    for h in (17,16,15,14,18):
        def produce(name, args, inp=None):
            path = work/name
            with path.open('w') as out:
                if inp:
                    with inp.open() as data:
                        invoke(args, stdout=out,stdin=data)
                else:
                    invoke(args, stdout=out)
            return path
        menus = produce('menus',[sys.executable,'-B',ROOT/'menus.py',str(h)])
        tables = produce('primary',[work/'scan',str(h)],menus)
        other = produce('independent',[work/'audit',str(h)])
        canonical = manifest(h)
        assert canonical == read(tables) == read(other)
        # A disconnected triple is necessary by the three nonzero binary
        # functionals. This speeds up the auxiliary Python arithmetic check.
        # Lean does not rely on this optimization.
        first = read(produce('triple.out',[work/'triple'],tables))
        survivors = [t for t in first if allowed(t)]
        assert all(cycles(t) is not None for t in survivors)
        print(f'h={h} shapes={len(list(patterns(h)))} tables={len(canonical)} '
              f'binary exclusions={len(canonical)-len(survivors)} '
              f'cyclic exclusions={len(survivors)}',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without Python optimization to enable comparisons.')
    with TemporaryDirectory() as tmp:
        run(Path(tmp))
