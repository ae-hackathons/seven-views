"""Exhaust all seven-view choices with primitive components bounded by three."""
from collections import Counter
from itertools import chain, combinations, product
from math import gcd

from smoke import check
from solve import DIRECTIONS, mask_basis, parity_masks

GRID = tuple(product(range(12), repeat=2))


def lines(d):
    a, b = d
    groups = {}
    for i, (x, y) in enumerate(GRID):
        key = a*y - b*x
        groups[key] = groups.get(key, 0) | (1 << i)
    return tuple(groups.values())


def assign(mask, rows):
    """Find a balanced signing. Fix the first sign up to exchanging images."""
    cells = [1 << i for i in range(len(GRID)) if mask & (1 << i)]
    targets = [(line & mask, (line & mask).bit_count() // 2)
               for line in rows if line & mask]
    for extra in combinations(cells[1:], len(cells)//2 - 1):
        plus = cells[0] + sum(extra)
        if all((plus & line).bit_count() == half for line, half in targets):
            return {p: 1 if plus & (1 << i) else -1
                    for i, p in enumerate(GRID) if mask & (1 << i)}
    return None


def main():
    views = {(a, b): lines((a, b)) for a in range(4) for b in range(-3, 4)
             if (a or b > 0) and gcd(a, b) == 1}
    minima, candidates, hits = Counter(), Counter(), Counter()
    total = 0
    tens = set()
    for ds in combinations(views, 7):
        rows = tuple(chain.from_iterable(views[d] for d in ds))
        basis = mask_basis(rows, len(GRID))
        total += (1 << len(basis)) - 1
        best = None
        for mask in parity_masks(basis):
            size = mask.bit_count()
            if best is None or size < best:
                best = size
            if size <= 18:
                candidates[size] += 1
                weights = assign(mask, rows)
                if weights:
                    k = check(weights, ds)
                    hits[k] += 1
                    if hits[k] == 1:
                        print('Witness:', k, ds, weights)
            elif size == 20 and ds not in tens:
                weights = assign(mask, rows)
                if weights and check(weights, ds) == 10:
                    tens.add(ds)
        minima[best] += 1
    assert tuple(sorted(DIRECTIONS)) in tens
    print(len(tens), "sets admit a ten-pixel pair.")
    print('Ten-pixel positive control passed.')
    print(len(views), 'directions;', sum(minima.values()), 'sets;', total, 'nonzero masks')
    print('Sets by minimum support (None = trivial kernel):', dict(minima))
    print('Masks of size <= 18 by size:', dict(candidates))
    print('Signable masks by pixels per image:', dict(hits))


if __name__ == '__main__':
    main()
