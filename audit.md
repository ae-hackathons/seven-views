# Seven even directions exclude sixteen lattice points

## Decision and scope

**No nonempty finite subset of the integer plane of size at most 16 has
even line counts in seven pairwise nonparallel directions.** Here a view
counts points on every ordinary line parallel to its direction. There is
no bound on coordinates or on the primitive direction vectors.

The argument below combines a handwritten convex-polygon reduction with
Lean proofs of the finite cases. The reduction is the precise boundary of
the formalization. The Lean conclusions concern projection plans and
chord identities, rather than a single theorem quantified over arbitrary
finite sets and their convex hulls. No claim of research priority is made.

A consequence is **9 ≤ ψ(7) ≤ 10**. For distinct images with equal line
counts, their symmetric difference is nonempty and has even counts on
every such line. Images with at most eight points each would give a
support of size at most 16, including when the images overlap. The upper
bound comes from the [ten-point pair](smoke.py). The [subsequent proof](nine.md) handles
the signed 18-point case. [Bounds.lean](Bounds.lean) proves both
ambiguity_support (the symmetric-difference reduction to sizes 14 and 16)
and ten_exists (the concrete pair, with equality for every integer offset).

## Geometric audit

Write S for the support. It spans the plane since a collinear set has
singleton levels in a transverse view. A direction can be represented by
a nonzero integer vector because an occupied line contains two distinct
lattice points. Translate the eventual vertex 0 to the origin.

Every view has two distinct outermost occupied lines. Each has at least
two points, hence cuts out an edge of the convex hull. Use only extreme
vertices, ignoring intermediate collinear points when listing vertices.
This gives fourteen distinct edges. The size is even by summing the counts
in one direction. Thus only sizes 14 and 16 require examination. The
counting part is also formalized in [Parity.lean](Parity.lean).

Number hull vertices counterclockwise. As one traverses the boundary the
directed edges turn strictly through one revolution. The fourteen
prescribed edges form seven antipodal pairs of directions. In their
cyclic subsequence, each edge is paired with the one seven positions
later. To see this, consider the open half-turn between a directed edge
and its opposite. It contains exactly one representative of each of the
other six pairs. With 15 vertices, put the one unused edge last. With 14
vertices there are no unused edges. In both cases the paired edges are
i and i+7 for 0 ≤ i < 7. Their first seven vectors have strictly positive
pairwise determinants in increasing index order.

For direction d along edge i, the scalar coordinate of p is det(d,p).
Its difference on a boundary step e is det(d,e), positive strictly
between that edge and its opposite, negative on the other open half.
Thus there are **two strictly increasing chains** of vertices from the
minimum level to the maximum. Each endpoint level has two vertices, one
per chain. In the 14- and 15-vertex cases the first chain goes from i+1
to i+7 inclusive. The second runs backward from i to i+8 modulo the
hull size. Their lengths are seven and h−7. This argument also covers
vertical directions and does not require any general-position assumption
on the other points.

### All points are extreme vertices

Here every level has exactly two vertices because a line contains at
most two extreme vertices and counts must be even. Hence the chains
have equal length. On 14 vertices the opposite edge is seven steps away.
On 16 it is eight steps away. In the latter case the prescribed edges
are invariant under shifting the index by eight, so the two unused edges
are also opposite in the index cycle. Choose them to be 7 and 15.
For each i from 0 to 6 the vertices

    i + 1 + j   and   i − j   (indices modulo the vertex count)

have equal projection, for j from 0 through half the vertex count minus
one. This is precisely the chord hypothesis of the two Lean results
[no_fourteen](Fourteen.lean) and [no_sixteen_polygon](Chains.lean).

The 14-point test pads the label set with two copies of vertex 0 and
uses the binary obstruction. For 16 vertices there is a separate short
arithmetic contradiction in [Polygon.lean](Polygon.lean). Write E_i for
the outgoing edge and D_ij for det(E_i,E_j). The checked linear
combinations in [PolygonData.lean](PolygonData.lean) give

    A = D02 = D24 = D46 = D68
    B = D04 = D26
    C = D06 = D28
    D08 = 0.

Here B is nonzero since edges 0 and 4 have distinct prescribed directions.
The four-vector determinant identity on indices 0,2,6,8 gives A² = C².
On indices 0,2,4,6 it gives A² = B² − AC. If C = −A then B = 0.
If C = A then B² = 2A², impossible for nonzero integers by descent.
This removes the need to assume a published polygon classification.

### Sixteen points with 15 or 14 vertices

Number the occupied levels consecutively starting from zero. There are
at least seven levels by strict increase on the first chain and at most
eight by evenness. Each chain is an increasing subsequence of those
levels containing the first and last. A nonvertex can be on an open hull
edge or in the interior. There is no requirement that its projection
lie strictly between the extremes.

* With 15 vertices the longer chain uses eight levels. The other chain
  misses exactly one of the six internal levels. The remaining point
  must be on that level.
* With 14 vertices the two extra points tie in at most one direction.
  In a tie view they either join one of the seven paired vertex levels
  or occupy a separate gap. There are 13 possibilities, including
  four points on an outer supporting line. In a strict view each chain
  misses a different internal level, giving 30 possibilities after
  ordering the extras.

In the 14-vertex case, start the enumeration of directions at the tie if
there is one. Otherwise start immediately after the direction of the line
joining the extras, considered modulo a half-turn. This is allowed because
every edge is prescribed. The strict comparisons then have one sign.
Swap the extra labels if necessary so that 14 comes before 15. No such
rotation assumption is used in the 15-vertex case.

These arguments supply the hypotheses of [no_chains](Chains.lean). The
first fourteen vertices are distinct and no three are collinear. The
plans use all increasing subsequences of seven or eight levels, append
the allowed extra levels, then check positive even multiplicities.
The Lean theorem plan_counts verifies the 6, 13 and 30 counts. The
theorem all_plans proves coverage by the optimized menus. The theorem
[no_sweep](Bridge.lean) derives acceptance by the sweep filter from the
actual projection order and positive determinants, so no assumption
that a search retained a candidate is needed.

## Results and independent checks

| Geometry | Ordered tables | Binary exclusions | Linear exclusions | Left |
|---|---:|---:|---:|---:|
| 15 vertices | 94 | 88 | 6 | 0 |
| 14 vertices, one tie | 13,122 | 13,103 | 19 | 0 |
| 14 vertices, no tie | 7,042 | 7,022 | 20 | 0 |
| Total | 20,258 | 20,213 | 45 | 0 |

The earlier Python enumeration and the coloring cross-check used the same
rotation convention. [audit.py](audit.py) removes that convention. For 14
vertices each view has 73 options, comprising the 13 ties and both label
orders for each of the 30 strict choices. For each vertex pair, track the
sign of its projection difference as −1, 0 or 1. Within a half-turn that
sign can cross zero once. The sum of absolute changes, including the final
step to the negative of the first sign, is exactly two per pair. A repeated
tie is forbidden. This gives a variation budget of 240 over 120 pairs.
The audit prunes only when reaching the opposite signs within that budget
is impossible or a tie repeats. It normalizes **after** enumeration.

It produced 94 tables for 15 vertices and 282,296 labeled tables for 14.
Of those, 183,708 had a tie and 98,588 did not. Every normalized table
had exactly 14 preimages in the latter two cases. The audit compares
the sets of encodings, not just their sizes. This is an independent
algorithmic cross-check by the same author, not outside peer review.

[Decision.lean](Decision.lean) independently generates and checks every
normalized table in Lean. It does not import a Python table list or rely
on the connectivity tests. [Minors.lean](Minors.lean) justifies reduction
modulo two after removing common powers of two. [Masks.lean](Masks.lean)
and [Screen.lean](Screen.lean) prove the binary coloring test sound.
Two independent binary labels and their XOR must cover the seven views,
so one works in at least three. The checker tries all such labels and
checks the second label against an uncovered view, allowing interchange
with its XOR. If a search runs out of fuel it fails to certify the table.

For each exception Python proposes a linear combination of equalities
from parallel chords. [Linear.lean](Linear.lean) verifies every referenced
pair and coefficient using a basis for alternating matrices with zero
origin row. A nonzero multiple of a hull triangle's area would vanish.
The generator [certificates.py](certificates.py) is outside the trusted
base. Its two generated files can be regenerated byte for byte.

## Reproduction and trust

Use Lean 4.19.0 with Mathlib v4.19.0. From this directory run
`lake build` and `lake env lean Smoke.lean`. For an existing offline
Mathlib installation with library directories on LEAN_PATH, run
`sh verify.sh`. The offline script builds into a fresh temporary directory.

Independent reruns use `python3 -B audit.py`, `python3 -B hull.py` and
`python3 -B crosscheck.py`. The last requires SymPy. To regenerate the
certificate files run `python3 -B certificates.py`.

The compiled proofs use Lean's native_decide for large finite checks.
The reported dependencies are propext, Classical.choice, Quot.sound, and
Lean.ofReduceBool. The latter trusts Lean's compiler and runtime. There
are no admitted cases. The geometry in the first sections is a written
mathematical argument, not a kernel-checked convex hull development.
