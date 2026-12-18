# Discrete tomography pilot

An image is a finite subset of the integer plane. For direction (a,b), count
points (x,y) separately for each value of ay − bx. These are ordinary line
sums, with no wrapping. Parallel and antiparallel vectors count as one view.

## Current status

**The computer-assisted argument gives ψ(7) = 10.** The
[nine-pixel proof](nine.md) excludes all 217,935 signed projection tables
on 18 points. The [earlier audit](audit.md) excludes smaller supports.
Lean checks the finite exclusions, cancellation and a ten-pixel witness.
The geometric reduction to the enumerated cases is a written proof.
The unsigned parity question for 18 points remains open here.

## Initial research question and baseline

Can two different eight-point lattice images have the same line sums in
seven pairwise nonparallel directions? The directions may be chosen freely.
A single example would settle the minimum at eight. A proof of impossibility
would leave nine and ten. Checking one box or one direction set cannot
establish impossibility in general.

Write ψ(m) for the minimum number of points **per image** in such a pair
for some m directions. Here is the evidence for this target.

| m | ψ(m) | Reason |
|---|---|---|
| 1, 2, 3, 4, 6 | m | Rényi lower bound and matching examples |
| 5 | 6 | Improved lattice bound and any five views of the six-view example |
| 7 | 8 to 10 | Improved lattice bound and the explicit construction below |

[Alpers and Larman, §2, Theorems 2.1 and 2.2](https://arxiv.org/pdf/1406.0781)
give the small-case lower bounds and discuss the matching examples.
[Alpers, December 2026 preprint](https://arxiv.org/html/2612.15212v1)
improves the asymptotic lower bound to m²/9 − O(m log m) and recalls the
planar upper bound O(m^(3+ε)) for each fixed ε > 0. These asymptotics do
not determine ψ(7). The [prior-art review](priority.md) identifies an explicit
historical gap of 8 to 10 and an earlier equivalent ten-point construction.
The candidate contribution is the lower bound of ten.

## Smoke tests

[Renyi.lean](Renyi.lean) proves that any two images of at most n points
with identical X-rays in at least n+1 directions coincide. A point missing
from the second image requires a distinct witness there for every direction.
The determinant argument proves that two lines through it cannot share a
different point. This proof covers the unbounded integer plane.

[Smoke.lean](Smoke.lean) checks selected line counts and prints the theorem's
axioms. [smoke.py](smoke.py) checks all 46 images of size 0 to 2 on a 3×3
grid. Two axis views give 37 signatures and adding a diagonal gives 46.

The Python test also starts with a unit mass at the origin. For each of
(1,0), (0,1), (1,1), (1,−1), (1,2), (2,1), subtract a translated copy
of the current signed image. Translation along a line preserves its sum,
so subtraction zeros that view. Earlier zero sums stay zero because
translation just permutes parallel lines. The result has six positive and
six negative unit weights. One more difference with shift (1,−2) gives ten
of each. The script prints both sets and independently compares all seven
histograms. [Bounds.lean](Bounds.lean) verifies this example for every offset.

The six-view seed spans six coordinate units on each axis. Any shift
outside that range has disjoint support and gives twelve points per image.
Among shifts in range with positive first coordinate and a new direction,
54 produce binary pairs. Twelve give ten points, six give eleven and 36
give twelve. Opposite shifts are equivalent up to translation and sign.
This exhausts only single differences of this seed.

## Exact grid search

[solve.py](solve.py) keeps the six directions above plus (1,−2). The grid
starts at (0,−3). Each row of the matrix sums pixels along a single line.
The script computes rank over the rationals and independently solves the
system modulo two. The degrees of freedom agree in both calculations.

| Grid | Lines | Rank | Free variables | Nonzero parity masks checked | Minimum differing pixels | Masks at minimum |
|---|---:|---:|---:|---:|---:|---:|
| 8×9 | 119 | 71 | 1 | 1 | 20 | 1 |
| 9×9 | 127 | 79 | 2 | 3 | 20 | 2 |
| 10×10 | 142 | 94 | 6 | 63 | 20 | 6 |
| 12×12 | 172 | 124 | 20 | 1,048,575 | 20 | 20 |

For two images with identical line sums, subtract their indicators. Reducing
modulo two sends both signs to one and leaves zero unchanged. The resulting
mask marks exactly the differing pixels and has even parity on every line.
Distinct images give a nonzero mask. Some even masks might have no valid
sign assignment, but enumerating them all gives a rigorous lower bound.

Every nonzero mask has at least 20 pixels. Two nine-point images can differ
in at most 18 positions, and two eight-point images in at most 16, even
allowing shared pixels. The ten-point pair passes both line checks on every
grid. Thus ten is optimal on each grid for these views. Translating its
support within each grid accounts for every minimum mask. This statement
concerns positions only, without classifying possible sign assignments.

These are exact computational checks. The grid bounds have not been
formalized in Lean. The later [audit](audit.md) excludes eight pixels
for all sets of directions. Nine remains open in this investigation.

## Varying the seven views on 12×12

[directions.py](directions.py) uses all primitive integer vectors (a,b) with
|a|, |b| ≤ 3, keeping a > 0 or (0,1) to avoid opposite duplicates. This
gives 16 directions and 11,440 unordered choices of seven. The scan visited
5,460,788 nonzero parity masks across those choices, counting a mask again
if it appeared for different views.

| Direction sets | Result |
|---:|---|
| 9,188 | Only the zero mask, so all binary images are distinguishable |
| 2,224 | Minimum nonzero mask has at least 24 positions |
| 28 | Minimum mask has 20 positions and a ten-point pair was verified |

No mask had 18 or fewer positions. This excludes eight and nine points per
image throughout this search. For each of the 28 sets the solver found a
balanced assignment of signs and checked the two images' line counts.
The result applies to this box and direction range only. These checks ran
in Python, and the Lean theorem is unchanged.

## Parity conjecture and proof strategy

For a nonempty finite lattice set with even counts on all lines in seven
nonparallel directions, must there be at least 20 points? This would
imply the ten-point lower bound for images by taking symmetric differences.
The converse need not follow from that argument, since masks require signs.

1. **Count supporting edges.** For each orientation of each direction,
   minimize the offset and then the dot product along that line. Evenness
   gives another point further along it. If two starts coincide, each
   outgoing vector is on the left of the other, so their determinant
   vanishes. Opposite orientations cannot start at the same point either.
   [Parity.lean](Parity.lean) proves this injection, giving 2m points for
   m directions. Summing line counts also gives even cardinality. Lean's
   remaining_cases restricts a counterexample to 14, 16 or 18 points.
2. **Exclude equality using a published result (outside Lean).** The hull
   has positive area since a collinear nonempty set would have singleton
   lines in any transverse direction. Each direction gives two supporting
   edges. With 14 points the hull must have 14 vertices, using every point.
   Evenness then makes it a lattice U-polygon: every vertex has a second
   vertex along each prescribed direction. Such polygons cannot exist
   for more than six directions. See the proof of
   [Alpers and Larman, Theorem 2.2](https://arxiv.org/pdf/1406.0781).
   This argument needs no assignment of signs.
3. **Split the remaining cases.** Lean's color_bound proves that if k of
   the directions preserve a coloring on occupied lines, and c colors
   occur, the set has at least 2kc points. In particular, five directions
   with odd horizontal and even vertical components preserve row parity.
   When both row parities occur, twenty_of_two_rows gives 20 points.
   This does not cover all sets of directions. For a putative 16- or
   18-point example, any five directions must connect the entire set
   by steps along those directions, since otherwise component colors give
   at least 20. The cut argument below strengthens this observation.

[products.py](products.py) checks one construction for each of 18,643,560
seven-direction sets from 40 primitive vectors of component size at most
five. Start with one point and successively take symmetric differences
with translates by the seven vectors. Minimum observed size was 20.
This only explores the specified constructions, not all even masks.

## Connectivity and supporting lines

[Connectivity.lean](Connectivity.lean) joins distinct points when they lie on
a common line in one of the prescribed directions. A cut deletes R and
partitions the remainder into nonempty A and B with no edge between them.
Write n for the number of points, m for the number of directions, and r
for the size of R.

### Verified in Lean

For each oriented direction take the lowest-offset line meeting A. If
it contains two or more A-points, charge it to its first A-point along
the direction. This is a supporting-edge start of A. If it contains a
single A-point, evenness supplies a partner in R because B cannot supply
one. Charge the line to that partner with a flag indicating which way
along the line leads to A.

The determinant argument in [Parity.lean](Parity.lean) proves the charges
are injective. Two supporting lines leaving a point with the same flag
would have to point to the same side of each other, forcing parallelism.
The opposite orientations of one direction cannot share the same charge
because the first point becomes the last under reversal.

Thus 2m ≤ number of starts of A + 2r ≤ |A| + 2r. Apply the same result
to B and add to obtain **4m ≤ n + 3r**. In seven directions this excludes
any cut of size at most three for either target. The same argument works
for a subset of directions by restricting the evenness hypotheses.

| Points | Smallest possible cut allowed by the bound | If four points separate the graph |
|---|---:|---|
| 16 | 4 | 6 + 6, every point on each side starts a prescribed supporting edge of that side |
| 18 | 4 | 6 + 8 or 7 + 7, at least six starts per side and at most two exceptions total |

These statements do not assert that a four-point cut exists. For a
constraint that holds without any cut, take H to be the supporting-edge
starts of the original set. More generally, for any H contained in S and
p outside H in S, at most |S minus H| − 1 directions through p can meet
another point outside H. This is because two distinct directions through p
cannot contain the same second point. In every remaining direction the line
contains an odd number of H-points. See forced_count and forced_odd.
For H equal to the starts, outside_starts gives at least 22 − n such
directions per outside point.

### Geometric consequences and remaining gap

The following interpretations use ordinary polygon geometry outside Lean.
Each selected start is a hull vertex. A line meets at most two vertices
of a convex polygon, so the odd count above is exactly one. This forces at
least six distinct vertex partners per nonvertex for n = 16 and four for
n = 18. In a six-point side of a four-point cut, all six points are vertices
of that side's convex hexagon, with all edges in prescribed directions.

In the 16-point case removing all nonvertices and any one more point
deletes at most three points. The induced hull graph therefore remains
connected even after one more deletion. For 18 points, the hull graph
is connected if there are at least 15 vertices by the same cut bound.
With exactly 14 vertices all 14 hull edges are prescribed, giving a cycle.

The cut inequality alone does not eliminate either case.
The subsequent finite search for 16 points enumerates the placements of
one or two nonvertices' partners in cyclic hull order. For 14 hull vertices
the two nonvertices must each pair with a distinct vertex in at least six
common directions, since only one direction can join them. The remaining
vertex pairs in each of these directions must respect the order of the
two hull chains between the supporting edges. Realizability with lattice
coordinates is a separate requirement.

## Sixteen-point enumeration

[Detailed reduction and checks](sixteen.md) cover both 15 and 14 hull
vertices without a grid bound. All 20,258 ordered tables passed the
connectivity checks. Arithmetic modulo two eliminated 20,213, and exact
linear equations forced collinear hull vertices in the remaining 45.
The [Lean decision](Decision.lean) checks the finite search. See the
[audit](audit.md) for the exact scope and geometric reduction.
The [signed 18-point argument](nine.md) completes the image problem.

## Run

From this directory with Lean 4.19.0 and Python 3.10+, run

```sh
lake build
lake env lean Smoke.lean
python3 smoke.py
python3 solve.py
python3 directions.py
python3 products.py
python3 -B hull.py
python3 -B crosscheck.py  # requires SymPy
python3 -B audit.py
python3 -B nine/reproduce.py  # requires C++17
```

Lake fetches Mathlib v4.19.0 on first setup. With the prebuilt Mathlib
and dependencies on LEAN_PATH, run `sh verify.sh` for the tested offline
build in a new temporary directory.
