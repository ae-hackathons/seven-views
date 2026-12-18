# Seven even directions and sixteen lattice points

**Original enumeration and Python algorithms.** See the subsequent
[audit and Lean proofs](audit.md) for the final decision, including
the case of 16 hull vertices. The finite exclusions below have since
been verified in Lean. The geometric reduction is a written proof.

| Hull vertices | Extra points in one common level | Ordered tables | Fail connectivity | Fail binary test | Forced collinearity | Left |
|---|---|---:|---:|---:|---:|---:|
| 15 | Only one extra point | 94 | 0 | 88 | 6 | 0 |
| 14 | In one of the seven views | 13,122 | 0 | 13,103 | 19 | 0 |
| 14 | In none of the views | 7,042 | 0 | 7,022 | 20 | 0 |
| Total | | 20,258 | 0 | 20,213 | 45 | 0 |

These counts refer to tables after the choices of labels below. No
assumption that different tables give inequivalent shapes is needed.

## 1. Reduction to two chains

Let S consist of 16 distinct lattice points with even line counts in
seven nonparallel directions. S cannot be collinear, since a transverse
view would have singleton levels. Each prescribed direction gives two
parallel supporting edges. Their starts are distinct, so the hull has
at least 14 vertices. With 16 vertices every prescribed line through
a vertex would contain another vertex. This would be a lattice U-polygon
in seven directions, excluded by the theorem cited in the
[proof of Alpers and Larman, Theorem 2.2](https://arxiv.org/pdf/1406.0781).
That external result is separate from this computation.

Label the h vertices counterclockwise, starting at 0. Label the other
points h through 15. They can be in the interior or on open hull edges.
Edge i joins vertices i and i+1 modulo h. For h=15 put the unprescribed
edge last. For h=14 all edges are prescribed. The directed prescribed
edges occur in angular order and the second seven are the negatives
of the first seven up to positive scale. Indeed, each direction occurs
once in a half-open half-turn and once in its opposite. Thus edge i
opposes edge i+7 for 0 ≤ i < 7.

Use det(edge i, point) as the projection coordinate. It increases strictly
along each of the two vertex chains from the low support to the high
support, omitting the horizontal traversal of the supports themselves.
This follows from the sign of the determinant with each intervening
edge. In order of increasing level the chains are

- i+1, i+2, …, i+7
- i, i−1, …, i−(h−8)

with indices modulo h. The two first vertices share the minimum and the
two last vertices share the maximum. There is at most one vertex per
chain per level. A level is an entire set of equal projections.

### Fifteen vertices

The chains have lengths seven and eight. The extra point must share a
level with exactly one vertex. Thus there are eight levels and the
seven-vertex chain skips one of the six internal levels. This gives six
choices per row. Evenness forbids a third point alone on a support.

### Fourteen vertices

If the two extras have different projections, they each pair with a
vertex. Each seven-vertex chain skips one internal level out of eight
levels, and the skipped levels differ. This gives 6 × 5 = 30 rows for
a specified order of the extras. If their projections coincide, the
chains match throughout. The extras can join any of seven vertex pairs
or occupy any of six gaps. The resulting 13 choices include four points
on one support and do not require the extras to be strictly interior.

The line through the extras has one direction modulo a half-turn. If
prescribed, rotate the indexing so it is direction 0. Otherwise start
with the first prescribed directed edge after that direction. The
remaining strict comparisons of the extras then all have the same sign.
Swap their labels so 14 projects below 15 in the strict comparisons.
This uses the freedom to choose edge 0 available for h=14.

## 2. Sweep and connectivity

For each pair of points, the projection difference is a determinant.
It has at most one zero over the half-turn, and changes sign there.
A valid strict order cannot disappear and return. A tie between weakly
ordered endpoints is impossible for distinct points. See sweep_strict
in [Minors.lean](Minors.lean) and intersect in [Renyi.lean](Renyi.lean).

[hull.py](hull.py) records forbidden signs as bit sets. It then checks
all 21 five-view subgraphs for connectivity and the seven-view graph for
cuts of size at most three, as required by [Connectivity.lean](Connectivity.lean).
Each level contributes a clique. For the latter test one side would have
at least seven vertices after deletion. These lie among the at most eight
nonneighbors of any vertex on the other side, so enumerating these subsets
suffices. All ordered tables passed both graph tests.

## 3. A lattice obstruction

Translate vertex 0 to the origin. Let w(i,j) = det(P_i,P_j). There are
105 independent slots before equations, from pairs of indices 1 through
15. Diagonal entries and row 0 vanish and the matrix is skew-symmetric.
If a,b are tied in one view and c,d are also tied in that view, the
two differences are parallel. Expanding their determinant gives

    w(a,c) + w(b,d) = w(a,d) + w(b,c).

For each level it suffices to take differences from its first point,
since all pair differences are generated by these. The minors also obey

    w(i,j) w(x,y) = w(i,x) w(j,y) − w(i,y) w(j,x).

Some minor is nonzero. Divide **all** minors by two repeatedly while
they are all even. Both identities are homogeneous and survive division.
This step is essential because raw coordinates might all be even.
Now reduce modulo two. At a nonzero pivot xy, the second identity
reconstructs the entire binary matrix from columns x and y.

The program eliminates the linear equations over the two-element field,
enumerates every nonzero kernel vector and tests reconstruction at one
nonzero entry. [Minors.lean](Minors.lean) proves binary_obstruction,
including descent, the linear equations, and reconstruction for any pivot.
The subsequent Lean checker uses the alternative coloring method below.

For the 45 remaining tables the program returns to the integer equations.
Fraction-free row reduction tests if a unit vector for a hull minor lies
in the rational row span. This forces that minor to vanish over the
integers, making three distinct hull vertices collinear. The forced
triples found were (0,1,2) for 43 tables, (0,6,7) for one, and (0,1,7)
for one. No floating-point tolerances are used.

## 4. Cross-check and limits

Run from the tomography directory with Python 3.10+.

    python3 -B hull.py
    python3 -B crosscheck.py

The first uses the standard library. The second was tested with SymPy
1.13.1. It generates rows from increasing subsets of levels and checks
monotonicity relative to the first projection. It compares the entire
set of table encodings and each binary verdict to the primary search.

For a separate binary test, the two pivot columns assign a two-bit
label to each point. Labels span the plane and label 0 is zero.
Differences in a view span at most one dimension by the parallel
equations. Thus at least one of the three nonzero linear functionals
on the binary plane is constant within every level of that view.
One functional works on at least three views. Enumerate its possible
values on the connected components of those views. For each remaining
view try either the second functional or the sum of both. Propagate
the resulting bit differences and require independent label columns.
Finally, SymPy checks the exceptional tables using every within-level
pair and an exact rational nullspace. The methods share the geometric
reduction, so agreement cannot detect a missing geometric case.

As a control the regular real 16-gon with seven edge directions passes
the necessary arithmetic screens. Passing these tests does not certify
a lattice realization.

See the [audit](audit.md) for the updated conclusions, limitations
and Lean verification commands.
