"""Small, exact checks using only Python's standard library."""
from collections import Counter
from itertools import combinations, product

SIX = ((1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (2, 1))


def xray(points, d):
    a, b = d
    return Counter(a*y - b*x for x, y in points)


def difference(weights, d):
    """Subtract a translate, preserving all earlier zero line sums."""
    a, b = d
    result = Counter(weights)
    for (x, y), w in weights.items():
        result[x+a, y+b] -= w
    return {p: w for p, w in result.items() if w}


def check(weights, directions):
    assert set(weights.values()) == {-1, 1}
    left = {p for p, w in weights.items() if w == 1}
    right = set(weights) - left
    assert len(left) == len(right)
    for d in directions:
        assert xray(left, d) == xray(right, d)
    return len(left)


def main():
    # All images of size at most two on a 3 by 3 grid.
    grid = list(product(range(3), repeat=2))
    images = [s for n in range(3) for s in combinations(grid, n)]
    def signatures(k):
        return {tuple(tuple(sorted(xray(s, d).items())) for d in SIX[:k])
                for s in images}
    assert len(signatures(2)) < len(images) == len(signatures(3))
    print(f'{len(images)} images, {len(signatures(2))} two-view signatures, '
          f'{len(signatures(3))} three-view signatures')

    seed = {(0, 0): 1}
    for d in SIX:
        seed = difference(seed, d)
    assert check(seed, SIX) == 6
    # Every shift that overlaps this seed lies in [-6,6]^2.
    # Negating a shift just translates and negates the result.
    sizes = Counter()
    for a, b in product(range(1, 7), range(-6, 7)):
        if any(a*y == b*x for x, y in SIX):
            continue
        weights = difference(seed, (a, b))
        if set(weights.values()) == {-1, 1}:
            sizes[check(weights, SIX + ((a, b),))] += 1
    print('Binary shifts by points per image:', dict(sorted(sizes.items())))
    assert min(sizes) == 10
    shift = (1, -2)
    example = difference(seed, shift)
    assert check(example, SIX + (shift,)) == 10
    for sign in (1, -1):
        print(sign, sorted(p for p, w in example.items() if w == sign))


if __name__ == '__main__':
    main()
