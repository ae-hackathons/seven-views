# Seven views, two images

Five-minute talk by Tiago de Gaspari. Allow about 25 seconds per slide and 50 seconds for the demo.

## 1. Seven views, two images

Tiago de Gaspari

AIAF Hackathons

Imagine having seven perfect scans of a picture and still getting every pixel wrong. I used Codex and Lean to investigate the smallest picture where that can happen.

https://ae-hackathons.github.io/seven-views/

https://github.com/ae-hackathons/seven-views/blob/main/Bounds.lean

## 2. How few pixels can fool seven X-rays?

8 ≤ ψ(7) ≤ 10

Alpers bounded the minimum number of pixels per image.

“It is an interesting open question to determine the precise values of ψℤᵈ(m), even for small m.”

In Table 4, Alpers lists eight and ten as the lower and upper bounds. The question allows us to choose any seven nonparallel directions. The real plane has a different answer. Our pixels have integer coordinates.

https://mediatum.ub.tum.de/doc/1441933/1441933.pdf#page=18

Andreas Alpers, On the Tomography of Discrete Structures, Table 4 and preceding paragraph. The quotation uses inline notation for the subscript.

## 3. Ten pixels already hide a different image

Open the live demo

Follow the white line. Each image has one pixel on it, in a different spot.

Change direction, try an eighth view, then flip one pixel.

Select the diagonal at offset −2. Choose a second direction. The equality persists on every line. Now try (3, 1) and show the mismatch. Reset and switch off one pixel. The known example gives an upper bound. Our question is whether a smaller pair exists.

https://ae-hackathons.github.io/seven-views/

https://github.com/ae-hackathons/seven-views/blob/main/evidence/example.txt

Viviana Ghiglione, Table 3.1. https://mediatum.ub.tum.de/doc/1453778/882647.pdf#page=67

## 4. Our argument puts the minimum at ten

ψ(7) = 10

For any seven nonparallel directions, our argument rules out two different lattice images with at most nine pixels each.

Lean checks the finite cases. A written geometric argument connects arbitrary images to those cases.

Here an image with up to nine occupied sites is uniquely determined among such images. Each view already fixes total size. We make no claim to have the first proof. The gap between the generator and arbitrary geometry deserves independent scrutiny.

https://github.com/ae-hackathons/seven-views/blob/main/nine.md

https://github.com/ae-hackathons/seven-views/blob/main/priority.md

## 5. Seven views force at least fourteen edges

7 directions × 2 outer lines = 14 edges

Cancel shared pixels. Every occupied line still needs one point from each image, so each outer line contains a hull edge.

At most nine pixels per image leave 14, 16 or 18 points. The smaller cases fall to parity and area equations.

Show the gold outline in the demo. The ten-pixel witness has exactly fourteen vertices among twenty points. The convex hull is the tightest convex polygon around the remaining points. Each direction has a different pair of parallel supporting lines. Total size is even. For sixteen points, the proof checks 20,258 order tables plus a separate all-vertex argument.

https://github.com/ae-hackathons/seven-views/blob/main/NineReduction.lean

https://github.com/ae-hackathons/seven-views/blob/main/audit.md

## 6. The search uses line order instead of a grid

217,935 possible tables at 18 points

Each row ranks the points by their line offsets in one view. Along each side of the hull the ranks increase strictly.

As the direction turns through half a circle, a pair can switch order only once. This rules out incompatible rows.

Codex helped turn the geometry into enumeration code. We try 14 through 18 extreme vertices, allow points on the edges, and balance both colors at every rank. Two external algorithms and Lean agree on the full lists including multiplicities. The argument has no coordinate cutoff.

https://github.com/ae-hackathons/seven-views/blob/main/nine.md

https://github.com/ae-hackathons/seven-views/blob/main/evidence/independent.txt

https://github.com/ae-hackathons/seven-views/blob/main/NineCoverage.lean

## 7. Parity rules out most of the tables

217,604 fail the binary test

Translate a vertex to zero. Divide all doubled signed areas by their largest common power of two, then keep their parity.

Parallel chords force one of three binary labels to be constant along every line in a view. One label must work in at least three views.

Use doubled signed areas so everything is integral. A nonzero minor modulo two gives two independent binary coordinate columns. Tied differences span at most one dimension in each view. The columns and their XOR supply the three possible tests. We search for compatible labels. Failure proves impossibility.

https://github.com/ae-hackathons/seven-views/blob/main/Minors.lean

https://github.com/ae-hackathons/seven-views/blob/main/NineScreen.lean

https://github.com/ae-hackathons/seven-views/blob/main/NineMasks.lean

## 8. Four views expose the last 331 contradictions

Rank 5 and rank 6 must coincide.

Number two groups of nine points cyclically. In four views, point j in the first group pairs with points j, j + 1, j + 2 and j + 3 in the second.

In one actual table, the first view puts points r₆ and r₃ at ranks 5 and 6. The matching equations force them onto the same line.

The sample uses 17 hull vertices. In the certificate r₆ is point 6 and r₃ is point 11. The code checks all 36 equalities, as well as the unequal ranks. These are ordered labels in an impossible table, not coordinates of a real configuration.

https://github.com/ae-hackathons/seven-views/blob/main/evidence/example.txt

https://github.com/ae-hackathons/seven-views/blob/main/NineCheck.lean

## 9. Why those two ranks must coincide

(N³ − 3NM² + M³)(X₆ − X₃) = 0

The four matching equations give this identity for integer offsets X and integers M, N with M ≠ 0.

The cubic is odd unless M and N are both even. Dividing both by two repeatedly is impossible for nonzero M. So X₆ = X₃.

Eliminating the second coordinate gives M times the sum of two neighboring differences equals N times the middle difference. The same holds for zⱼ = Xⱼ₊₃ − Xⱼ. Iterate three times and use z₀ + z₃ + z₆ = 0. This yields the displayed identity. The full argument is in the proof note.

https://github.com/ae-hackathons/seven-views/blob/main/Cycle.lean

https://github.com/ae-hackathons/seven-views/blob/main/nine.md

## 10. What Lean actually verified

no_projection_table

Lean rejects any realization of a generated table. It also checks the ten-pixel pair on every line and proves the cyclic contradiction.

The finite checks use native_decide and trust Lean’s compiler. The general convex-hull reduction remains a written proof.

Lean output follows.

    'Tomography.Nine.no_projection_table' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]

Show the exact axiom report. The algebraic four_shifts theorem needs no native decision. The large enumeration does. Open NineResult and point to the membership hypothesis. That is the boundary of the formal claim.

https://github.com/ae-hackathons/seven-views/blob/main/evidence/lean.txt

https://github.com/ae-hackathons/seven-views/blob/main/NineResult.lean

https://github.com/ae-hackathons/seven-views/blob/main/Smoke.lean

## 11. Where the proof needs review

Can any lattice pair escape the list?

Our proposed answer is ten. The decisive step is showing that every smaller pair would appear among the cases Lean rejects.

Review the geometric reduction or run the checks yourself.

The upper bound predates our work. The candidate contribution is ruling out eight and nine without a grid bound. We welcome a counterexample to the pruning argument or help formalizing it. This does not settle unsigned parity on eighteen points.

https://github.com/ae-hackathons/seven-views

https://github.com/ae-hackathons/seven-views/blob/main/nine.md

https://github.com/ae-hackathons/seven-views/blob/main/audit.md

https://github.com/ae-hackathons/seven-views/blob/main/priority.md
