# Audit of the seven-view claim

Review date 18 December 2026. Target [ed7d234](https://github.com/ae-hackathons/seven-views/tree/ed7d234518720c20c22c9313e2683d8f5f1d5d92).

**Mathematical verdict.** I found no missing geometric case. More importantly, the [second proof](../moments.md) derives the same ten-pixel minimum without using the geometric reduction or search results at all. Both arguments concern ordinary line sums on the integer lattice. Neither settles the unsigned parity question on 18 points. This is a second derivation and an adversarial self-audit by the same assistant. No outside mathematician has reviewed the work as part of this check.

**Priority verdict.** There is primary evidence of a historical open question, and I located no earlier exact answer. The strongest defensible claim is that we give an argument closing the gap recorded by Alpers. Priority remains unconfirmed. In particular, the short proof is a close application of recent prior work, and authors of related work could have obtained it independently. The earlier repository records the computational proof. Its timestamp cannot be used to backdate the new proof.

## Priority checks

- [Alpers, habilitation thesis, Table 4 and immediately preceding text](https://mediatum.ub.tum.de/doc/1441933/1441933.pdf#page=18) states the small-value problem and reports 8 and 10 for seven. Table 4 is a historical snapshot. It is insufficient evidence for a claim about the status today.
- [Alpers and Larman, Theorem 2.2](https://arxiv.org/pdf/1406.0781) gives the strict improvement over seven. [Bianchi and Longinetti, Proposition 3](https://link.springer.com/content/pdf/10.1007/BF02187787.pdf) requires 7 > 15 for the eight-point application or 7 > 38 for nine. Both fail.
- [Ghiglione, Table 3.1](https://mediatum.ub.tum.de/doc/1453778/882647.pdf#page=67) reports the seven-factor construction with 20 total points and credits Kiermaier's 2004 master's thesis. The latter attribution remains secondary. I did not obtain the original thesis. [The project test](https://github.com/ae-hackathons/seven-views/blob/main/check_demo.py) verifies the coordinate match after swapping axes and translating. No priority claim attaches to the witness.
- [Alpers, arXiv:2612.15212v1](https://arxiv.org/html/2612.15212v1), submitted 9 December 2026, is the closest work. Section 3 gives the first-moment degree window and a rank bound. Lemma 4.1 gives the balancing descent at 2. Lemma 4.2 as stated sets k = max(0, ceil(m/3) − 2 floor(log₂ q)). At m = 7 and q = 7, 8, 9 this is zero. Equation (4) then gives only 2N ≥ q+1. Its **method** yields much more here. We choose a prime according to q so that every binomial coefficient is a unit, use the descent at that prime, then count a rectangle of monomials. I found no statement of this exact seven-direction result in that version.
- I searched web-indexed sources and arXiv full text for the smallest sets not determined by X-rays, seven lattice directions, switching components, ghosts, GP2 and geometric Prouhet–Tarry–Escott, catalecticants, binomial coefficients, and title/author combinations including Alpers, Larman, Ghiglione and Kiermaier. I checked the [arXiv version history](https://arxiv.org/abs/2612.15212) and followed references on the lower and upper bounds. An ideal solution at seven, a result for convex images, and an optimum restricted to pure products have different quantifiers. Unindexed manuscripts, private communications, other terminology and work in progress remain blind spots.

## Adversarial audit of the geometric reduction

Read [the smaller cases](https://github.com/ae-hackathons/seven-views/blob/main/audit.md) and [the signed case](https://github.com/ae-hackathons/seven-views/blob/main/nine.md) together. The potentially dangerous exclusions are as follows.

1. **Degenerate supports and extra boundary points.** A collinear nonempty support has a transverse view with singletons. In two dimensions every extreme occupied line with at least two points cuts a segment of positive length from the hull. Listing only extreme vertices gives distinct adjacent edges with turns strictly between zero and π. Intermediate collinear pixels remain extras and can occupy the extreme ranks. The argument also permits four or six pixels on one line when cardinality allows.
2. **Pairing the edges.** Between a selected directed edge and its negative there is exactly one direction from each of the other six antipodal pairs. Ignoring unselected edges therefore pairs the selected indices seven apart. In the all-vertex case every occupied line has exactly two vertices by parity and extremality. The two chains have equal lengths, hence the unused two edges at size 16 are eight steps apart. This justifies the separate polygon indexing.
3. **Labels and symmetries.** Cyclic renumbering acts by translation on edge indices. Reflection reverses endpoints too, so the edge map has the form i ↦ c−1−i. This is in the enumerated dihedral group. Sorting the extras by their first projection uses a single global permutation. Subsequent rows enumerate the labels separately even when the first ranks tie. At size 16 with two extras, their joining direction crosses at most one selected direction modulo π. Beginning at that direction if selected, or immediately after it otherwise, gives a constant strict sign on all remaining comparisons. Every edge is selected in this subcase. No extra rotation of an asymmetric boundary is necessary.
4. **Rank ranges.** In coordinates making the selected edge horizontal and rightward, heights increase strictly on both chains from bottom to top. Each level has at most two extreme vertices and at least two total points. Filling each deficit to two and then distributing arbitrary additional pairs exhausts positive even multiplicities, including levels with no hull vertices. Evenness is only a necessary condition. In the signed case both colors must balance exactly.
5. **Endpoint and sweep pruning.** For a tied vertex on the right chain, every other tied point lies strictly to its left. This holds on the horizontal supporting segments as well. The displacement is a negative multiple of the current direction, so its determinant against every later direction in the open half-turn is positive. The left-chain case reverses sign. For any two distinct points there is at most one zero in that half-turn, with a strict sign change at an interior zero. The first-tie rule and the once-crossed rule follow. The independent enumerator does not need the endpoint rule.
6. **Color pruning.** Each monochromatic selected edge demands two extras of the opposite color. No two supporting lines can share that pair. This gives the binomial bound even when several lines meet at one point. The separate enumerator builds colors per level without that pruning.
7. **Machine boundary.** The Lean theorem no_projection_table takes membership in the generated list as a hypothesis. Agreement of all three implementations rules out many implementation errors but cannot by itself prove this hypothesis. The smaller cases also require a handwritten passage to the ordered chains. The new proof removes both dependencies from the mathematical decision.

## Checks newly run

[geometry_review.py](geometry_review.py) expands every representative, compares against all 14-edge subsets that meet both chain-length bounds, and checks all single-view menus against direct Cartesian-product assignments of extra ranks. The comparison uses full multisets. The row oracle shares no pair-allocation rule with the generator. It compares to the Python menus, not directly to each internal Lean list.

| Vertices | Labeled patterns | Representatives | Single-view sizes by first chain length |
|---:|---:|---:|---|
| 14 | 1 | 1 | 7 gives 10,477 |
| 15 | 15 | 1 | 7 and 8 give 888 each |
| 16 | 120 | 8 | 7, 8, 9 give 42, 99, 42 |
| 17 | 204 | 8 | 8 and 9 give 7 each |
| 18 | 36 | 4 | 9 gives 1 |

The positive controls use a real 20-point witness, translated copies with reversed colors, reflections and non-unimodular integer transformations. The 16 pairs cover 141,680 pair sweeps, 4,400 tied-endpoint checks, 32 crowded supporting lines and 1,232 extras-only levels, counting repeated orientations. These test the geometric rules on realizable inputs beyond the forbidden size. They do not constitute exhaustive verification of arbitrary hulls.

[moments_test.py](moments_test.py) performs exact arithmetic on the known witness and 240 deterministic signed products across degrees 7, 8, 9, including repeated factors and forced collisions modulo the prime. These are signed integer measures, not necessarily binary pictures. The known witness attains equality with a 4 by 5 rectangle. The tests exercised every predicted pivot index, with up to six descent steps. See [geometry output](geometry.txt) and [moment output](moments.txt).

## Formal verification and reproduction

The [completed theorem](../SevenProof.lean) now derives all the moment hypotheses from the X-rays. The [clean build](../evidence/moments.txt) includes both bounds. Run `sh verify-moments.sh` at the repository root with Lean 4.19.0 and prebuilt Mathlib on LEAN_PATH. To rerun the experiments, run `python3 -B geometry_review.py` and `python3 -B moments_test.py` from this directory.
