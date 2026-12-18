"""Search one XOR-of-translates construction per seven-direction set."""
from math import gcd, comb

BOUND = 5
# Every subset sum has y between -7B and 7B. This stride encodes (x,y)
# by stride*x+y without collisions, including when y is negative.
STRIDE = 14 * BOUND + 1
VIEWS = [(a, b) for a in range(BOUND + 1) for b in range(-BOUND, BOUND + 1)
         if (a or b > 0) and gcd(a, b) == 1]


def scan(start, remaining, mask):
    if not remaining:
        yield mask.bit_count()
        return
    for j in range(start, len(VIEWS) - remaining + 1):
        a, b = VIEWS[j]
        # Symmetric difference with a translate makes all lines in the
        # new direction even and preserves the previous prescriptions.
        yield from scan(j + 1, remaining - 1, mask ^ (mask << (STRIDE*a + b)))


if __name__ == '__main__':
    print(len(VIEWS), 'views,', comb(len(VIEWS), 7), 'products')
    print('Minimum support:', min(scan(0, 7, 1)))
