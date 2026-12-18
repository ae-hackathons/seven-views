# Seven directions require ten pixels per image

**Result of the computer-assisted argument**
For finite subsets of the integer plane and ordinary line sums, ψ(7) = 10.
Here ψ(7) minimizes the number of pixels per image over all distinct
pairs with equal line sums in some seven pairwise nonparallel directions.
There is no box or direction bound. The geometric passage to the finite
search below is a written argument. The Lean statements and their scope
are given at the end.

## Reduction to a signed support

Cancel common pixels. The remaining union has even counts on every
line in the seven views. If the images were different and each had at
most nine pixels, [nine_cases](NineReduction.lean) leaves a support of
size 14 or 16, or disjoint images of size nine each. The [earlier
proof](audit.md) excludes the first two sizes. Color the two disjoint
images red and blue. Every occupied line has as many red as blue points.
This is essential. The argument leaves the unsigned 18-point parity
problem open.

## From a hypothetical pair to a table

1. The 18 points span the plane, since a transverse view of a collinear
   support has singleton lines. Each direction is parallel to a lattice
   difference. Its two extreme lines contain at least two points each,
   hence each supports a hull edge. We get fourteen distinct edges.
   Let h be the number of extreme vertices, between 14 and 18. All other
   points are called extras, including any in the relative interior of
   an edge.
2. Number the extreme vertices counterclockwise starting at zero.
   Edge t goes from t to t+1 modulo h. Write q in increasing order for
   the fourteen selected edge indices. Up to cyclic relabeling and
   reflection take the lexicographically smallest index list. Reflection
   is legitimate by reflecting the entire lattice configuration in a
   coordinate axis and renumbering counterclockwise. The resulting
   changes of edge indices have the form t ↦ ±t + c modulo h.
   In particular q₀ = 0. Edge directions turn strictly once around the
   circle. The open half-turn from a selected edge to its antipode
   contains one of each other pair, so qᵢ pairs with qᵢ₊₇.
3. For i from 0 to 6 use the directed edge vector d of u = qᵢ and put
   v = qᵢ₊₇. Rank the occupied values of det(d,p) from 0 to m−1.
   These ranks form one row, with columns indexed by point labels.
   The chains u+1 through v and u backwards through v+1 modulo h
   both strictly increase from rank 0 to rank m−1. Indeed the
   determinant of d with each intervening edge is positive on the first
   arc and negative on the second. Thus max(v−u,h−v+u) ≤ m ≤ 9,
   since every level has at least two points.
4. Enumerate both increasing subsequences with these endpoints. At
   each level fill its deficit to two using extras, then distribute
   9−m more pairs among levels with repetition. This is exhaustive
   since at most two vertices occupy any level. Permute extra labels
   freely, fixing their ranks to be nondecreasing in the first row by
   one common relabeling. Ties in that row impose no later order.
   These choices include levels consisting entirely of extras.
5. Interchange the images to make vertex 0 red. Enumerate all nine red
   labels. Each selected edge whose two endpoints have the same color
   requires two extras of the other color on its line. Two distinct
   supporting lines cannot share a pair of extras. Thus with e extras
   of a color there can be at most e(e−1)/2 selected edges having both
   endpoints of the opposite color. Retain rows with exact red-blue
   equality on every level. [edge_budget](EdgeBudget.lean) verifies the
   counting inequality from the two-point requirement and uniqueness of
   a line through a pair. The connection to the generator is written.
6. For each pair of distinct points the sign of det(d,x−y) changes at
   most once during the ordered sweep through less than half a turn.
   If initially positive, once nonpositive it must be strictly negative
   in every subsequent row. The reversed rule holds if initially
   negative. An initial tie is followed by a constant strict sign.
   These are exactly the comparisons needed by the first search.
   Lean additionally uses the side of a tied hull vertex. With d
   pointing right, the first chain is the right endpoint of each
   horizontal hull section and the other chain is the left endpoint,
   including the supporting sections. If y is on the first chain and x
   ties it, x−y is a negative multiple of d. The next direction makes
   a positive determinant with x−y. On the other chain it is negative.
   This also works for nonvertex x.

Translate vertex 0 to the origin. Vertices 0, 1, 2 are noncollinear.
Two rows cannot have identical codes since they would share a tied
pair and hence a direction. Thus a direction can be indexed by its row
code, and the above construction would give a realization in the sense
of [NineCheck.lean](NineCheck.lean).

## Exhaustion

| Extreme vertices | Edge patterns after length bounds | Tables | Binary exclusions | Cyclic exclusions | Left |
|---:|---:|---:|---:|---:|---:|
| 17 | 8 | 3 | 1 | 2 | 0 |
| 16 | 8 | 383 | 376 | 7 | 0 |
| 15 | 1 | 43 | 37 | 6 | 0 |
| 14 | 1 | 217,502 | 217,190 | 312 | 0 |
| 18 | 4 | 4 | 0 | 4 | 0 |
| **Total** | **22** | **217,935** | **217,604** | **331** | **0** |

Counts refer to ordered tables after the stated normalizations. No
assumption of distinct geometric equivalence classes is needed. The
all-vertex case is included since it too would give a nine-pixel pair.

[The first program](nine/scan.cpp) takes rows from [menus.py](nine/menus.py).
[The second](nine/audit.cpp) generates boundary words, fills one level
at a time from the two chains and subsets of extras, and assigns colors
block by block. It checks for repeated ties and measures total variation
of each comparison sign, including the return to the negative of the
initial sign. For each prefix of at least two rows, closing it this way
costs exactly two per pair under the sweep rule, including an initial
tie. The sum must be 306. The programs produced identical multisets,
including multiplicity, for every hull size.

### Checking the Lean generator by inspection

In [NineGenerate.lean](NineGenerate.lean), a row for a chain of length a
starts at u+1 before rotation. The list of vertices is the increasing
chain followed by the reversed other chain. Rotating right by u+1
therefore restores the original labels. For each menu, bit k represents
its kth row. The bitmap recursion concatenates intervals of power-of-two
length with zero padding. Each incidence mask marks the rows where a
given point has a given rank. Adding these masks with XOR for the sum
and AND for the carry counts points separately at each bit position.
Four bits suffice because each color has nine points. Comparing the
color counts at each rank leaves exactly the balanced rows.

[NineWalk.lean](NineWalk.lean) records signs only for the 153 pairs
x > y. For a positive first sign and a negative or zero previous sign,
the next sign must be negative, and conversely after reversing signs.
For a zero first sign, the first transition rules out zero and later
transitions preserve the previous strict sign. The endpoint rule in
step 6 applies when the smaller label y is a vertex. Intersecting row
masks for these requirements retains every geometric continuation.
Each loop removes the highest set bit until empty. The pair loop has
153 iterations available and the row loop has the size of its menu,
so neither bound can truncate a nonempty remainder. Each recursive
step consumes one menu. A complete path has seven rows, returned in
their original order.

## Why the tables are impossible

### Binary obstruction

For translated lattice points put Wᵢⱼ = det(pᵢ,pⱼ). This alternating
matrix is nonzero. Divide all entries by their largest common power of
two before reducing modulo two. The linear equations for parallel
chords and the homogeneous quadratic Plücker identities survive this
division. Choose a surviving unit entry Wₓᵧ. The identities express
Wᵢⱼ as the determinant of the binary labels (Wᵢₓ,Wᵢᵧ) and (Wⱼₓ,Wⱼᵧ).
The two coordinate columns are independent and vanish at vertex 0.

Within a view, any two differences of labels along tied pairs have
determinant zero. Thus all such differences span at most one dimension
over the two-element field. At least one of the two columns or their
XOR is constant on each block of the view, using the same column for all
blocks. One of the three columns must work in at least three views.
[NineScreen.lean](NineScreen.lean) checks the possible columns as bit
sets, with [Minors.lean](Minors.lean) and [NineMasks.lean](NineMasks.lean)
justifying the test. Exhausting a fuel limit fails to certify a rejection.

### Four shifted matchings

The remaining tables each contain four views a,b,c,d with sequences
rⱼ,sⱼ indexed modulo nine. In those views rⱼ ties respectively with
sⱼ, sⱼ₊₁, sⱼ₊₂ and sⱼ₊₃. The table also requires different a-levels
for r₆ and r₃. Lean checks all 36 ties and this inequality for each
certificate. Finding a certificate is only a search heuristic.

Write [u,v] for the determinant, Xⱼ = [a,rⱼ], Yⱼ = [b,rⱼ], and
α = [c,b], β = [a,c], γ = [d,b], δ = [a,d]. Expressing the last
two views in the first two coordinates gives

    α(Xⱼ₊₂ − Xⱼ) + β(Yⱼ₊₁ − Yⱼ) = 0
    γ(Xⱼ₊₃ − Xⱼ) + δ(Yⱼ₊₂ − Yⱼ) = 0.

Eliminate Y using two consecutive copies of the first equation.
For uⱼ = Xⱼ₊₁ − Xⱼ we get

    M(uⱼ + uⱼ₊₂) = N uⱼ₊₁
    M = βγ − αδ = −[a,b][c,d] ≠ 0
    N = 2αδ − βγ.

The sequence zⱼ = Xⱼ₊₃ − Xⱼ obeys the same recurrence by addition.
Iterating three times gives N³z₃ = M³(z₀ + z₆) + 3NM²z₃.
Since z₀ + z₃ + z₆ = 0, we have

    (N³ − 3NM² + M³) z₃ = 0.

The cubic factor cannot vanish. Modulo two it is one on each of the
three nonzero pairs. A zero would require both integers even, giving
another zero after division by two and contradicting descent on |M|.
Hence X₆ = X₃, a contradiction. [Cycle.lean](Cycle.lean) proves this
as the general theorem four_shifts, independently of the enumeration.

No signed support remains. Together with the earlier exclusion and
[ten_exists](Bounds.lean), which checks the explicit ten-pixel pair at
every offset, this yields the claimed minimum.

## Verification boundary and reproduction

[NineGenerate.lean](NineGenerate.lean) and [NineWalk.lean](NineWalk.lean)
implement the finite generator with bit masks for rows and point pairs.
[NineDecision.lean](NineDecision.lean) rejects all entries of the stored
manifest. [NineCoverage.lean](NineCoverage.lean) compares the sorted
lists of full seven-row codes, retaining multiplicity. Each code packs
18 four-bit ranks. [NineResult.lean](NineResult.lean) states the
exclusion for seven indexed projections in arbitrary translated
coordinates. [NineGeometry.lean](NineGeometry.lean) proves normalization
and two sweep lemmas. Its chain_bound theorem proves that a chain with
positive determinant steps has at most as many points as occupied levels,
and that the number of levels is at most the size of either image.

The membership premise in no_projection_table matters. The passage from
an arbitrary convex hull to membership in the generated list, including
completeness of the pruning implementation, is justified above by hand.
The same kind of geometric step occurs in the smaller cases. Consequently
this is a computer-assisted proof with Lean-checked finite exclusions.
A single end-to-end Lean proof about arbitrary finite images remains to
be formalized. The large native_decide checks trust Lean's compiler and
runtime via Lean.ofReduceBool. The independent programs are cross-checks
by the same author. No external review or research priority is claimed.

From this directory use Lean 4.19.0 and Mathlib v4.19.0. Run
`lake build` followed by `lake env lean Smoke.lean`, or use
`sh verify.sh` with prebuilt dependencies on LEAN_PATH. Allow several
minutes for the large computations. To rerun both external enumerators
and compare the checked-in manifest use `python3 -B nine/reproduce.py`
with Python 3.10+ and a C++17 compiler. No external solver is required.
