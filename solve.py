"""Exact line-sum constraint solver for seven fixed views."""
from fractions import Fraction
from itertools import product

from smoke import SIX, check, difference

DIRECTIONS = SIX + ((1, -2),)
# Keep the coordinates of the known pair so we can compare it directly.
SIZES = ((8, 9), (9, 9), (10, 10), (12, 12))


def constraints(grid):
    """Walk each line from its first grid point, independently of smoke.xray."""
    index = {p: i for i, p in enumerate(grid)}
    for dx, dy in DIRECTIONS:
        for x, y in grid:
            if (x - dx, y - dy) in index:
                continue
            row = [Fraction(0)] * len(grid)
            while (x, y) in index:
                row[index[x, y]] = Fraction(1)
                x, y = x + dx, y + dy
            yield row


def reduce_rows(rows):
    """Gauss-Jordan elimination over the rationals. Return pivot column -> row."""
    pivots = {}
    for row in rows:
        for i, base in pivots.items():
            if row[i]:
                row = [a - row[i]*b for a, b in zip(row, base)]
        i = next((j for j, a in enumerate(row) if a), None)
        if i is None:
            continue
        row = [a / row[i] for a in row]
        for j, base in pivots.items():
            if base[i]:
                pivots[j] = [a - base[i]*b for a, b in zip(base, row)]
        pivots[i] = row
    return pivots


def parity_basis(rows, width):
    """Solve the homogeneous system modulo two, one bit per grid cell."""
    masks = (sum(1 << i for i, a in enumerate(row) if a) for row in rows)
    return mask_basis(masks, width)


def mask_basis(masks, width):
    """Each integer encodes the cells on one line."""
    pivots = {}
    for mask in masks:
        while mask:
            i = mask.bit_length() - 1
            if i not in pivots:
                pivots[i] = mask
                break
            mask ^= pivots[i]

    # Each pivot depends only on lower bits. Set one free bit at a time.
    basis = []
    for j in range(width):
        if j not in pivots:
            v = 1 << j
            for i in sorted(pivots):
                if (v & pivots[i]).bit_count() % 2:
                    v |= 1 << i
            basis.append(v)
    return basis


def parity_masks(basis):
    """Visit every nonzero parity solution once in Gray code order."""
    mask = 0
    for i in range(1, 1 << len(basis)):
        mask ^= basis[(i & -i).bit_length() - 1]
        yield mask


def minimum_support(basis, width):
    best, count = width + 1, 0
    for mask in parity_masks(basis):
        size = mask.bit_count()
        if size < best:
            best, count = size, 1
        elif size == best:
            count += 1
    return best, count


def search(w, h):
    grid = tuple(product(range(w), range(-3, h - 3)))
    rows = list(constraints(grid))
    rank = len(reduce_rows(rows))
    basis = parity_basis(rows, len(grid))
    print(f'{w}x{h}: {len(rows)} lines, {len(grid)} variables, rank {rank}, '
          f'{len(grid) - rank} free over Q, {len(basis)} free mod 2')

    known = {(0, 0): 1}
    for d in DIRECTIONS:
        known = difference(known, d)
    assert known.keys() <= set(grid) and check(known, DIRECTIONS) == 10
    assert all(sum(a * known.get(p, 0) for a, p in zip(row, grid)) == 0
               for row in rows)
    print('  10 pixels: known pair verified')

    # Modulo two, +1 and -1 both become 1. The support is exactly the
    # symmetric difference, even if the images have shared pixels.
    best, count = minimum_support(basis, len(grid))
    print(f'  {(1 << len(basis)) - 1:,} nonzero parity masks, '
          f'minimum support {best} ({count} masks)')
    # All translations have distinct supports, so equality of counts
    # certifies that they account for every minimum mask.
    translations = {(dx, dy) for dx in range(w - 7) for dy in range(h - 8)}
    supports = {frozenset((x + dx, y + dy) for x, y in known)
                for dx, dy in translations}
    assert all(s <= set(grid) for s in supports)
    if best == len(known) and count == len(supports):
        print('  All minimum masks are translates of the known support.')
    for n in (9, 8):
        if best <= 2 * n:
            raise RuntimeError(f'{n} pixels: need to check possible sign assignments')
        print(f'  {n} pixels: impossible ({2*n} < {best})')


if __name__ == '__main__':
    for size in SIZES:
        search(*size)
