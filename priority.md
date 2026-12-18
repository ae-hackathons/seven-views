# Prior art for the seven-direction minimum

Literature check dated 18 December 2026

**Finding.** The exact value was explicitly listed as open in the literature.
I found no prior proof of the lower bound ten in the sources searched. The
upper bound and the particular product construction are old. The candidate
contribution is the exclusion of eight and nine points per image for every
choice of seven pairwise nonparallel lattice directions. The [formal proof](SevenProof.lean) establishes the mathematical claim. It cannot establish priority. See the [follow-up review](review/REVIEW.md) for the relation to the recent Alpers preprint.

## Evidence

- [Bianchi and Longinetti, 1990, Proposition 3](https://link.springer.com/content/pdf/10.1007/BF02187787.pdf)
  gives a structural conclusion for m+h points under m > 4h² + 11h.
  For m = 7 the required inequalities would be 7 > 15 or 7 > 38 for
  h = 1 or 2. Neither applies.
- [Alpers and Larman, Theorem 2.2](https://arxiv.org/pdf/1406.0781)
  excludes equality with m in the integer plane for m > 6. This gives
  at least eight at m = 7. The real-plane minimum is a different problem.
- [Alpers, habilitation thesis, Table 4 and preceding paragraph](https://mediatum.ub.tum.de/doc/1441933/1441933.pdf#page=18)
  identifies the exact small values as open and records 8 and 10 as
  lower and upper bounds for seven directions. The table entries are
  bounds, so both endpoints are included. The [author's bibliography](https://pcwww.liv.ac.uk/~aalpers/)
  lists the thesis under 2018.
- [Ghiglione, doctoral thesis, Table 3.1 and surrounding text](https://mediatum.ub.tum.de/doc/1453778/882647.pdf#page=67)
  gives 2n = 20 for seven directions. The table reports constructions.
  The text attributes the entries through ten directions to Michael
  Kiermaier's 2004 master's thesis, reference 113. I did not obtain that
  original thesis. The attribution is secondary.
- [Alpers, 9 December 2026, §1, Theorem 1.1](https://arxiv.org/html/2612.15212v1)
  uses the same minimum over direction choices. Its lower bound
  m²/9 − C m log m has leading term only 49/9 at seven. The theorem
  therefore cannot supply ten. Its asymptotic improvement is compatible
  with the historical finite gap.

## Exact identification of the witness

The seven vectors in Ghiglione's table are the six in [smoke.py](smoke.py)
plus (2,−1). Starting with one unit at the origin, subtract a translate
for each of these seven vectors. The map (x,y) ↦ (y+2,x−3) takes the
positive and negative supports respectively onto a10 and b10 in
[Bounds.lean](Bounds.lean). All 20 coordinates were checked. Swapping
the axes reverses two of the chosen vector orientations, so the product
changes by a translation with no net change of sign.

## Scope and limits

The search covered web-indexed papers and theses, arXiv full text,
and references from the works above. Search terms included smallest
sets not determined by X-rays, minimal switching components, ghosts,
seven directions, ψ(7), lattice sets, excess points, Prouhet–Tarry–Escott,
and the authors' names. The target is ordinary line counts of finite
subsets of the integer plane. Different quantifiers over directions,
convex images alone, modular lines, and pure-product constructions alone
do not give the required universal exclusion. No claim is made about
priority for the individual proof techniques or the unsigned parity problem.

This search cannot rule out unindexed work, concurrent manuscripts or an
equivalent theorem in another vocabulary. A dated public manuscript would
document disclosure. The local checksums identify the original research files and
cannot establish a public timestamp. This review predates the hackathon release.

## Suggested manuscript wording

Alpers recorded 8 ≤ ψ_ℤ²(7) ≤ 10 in Table 4 of his habilitation thesis.
We prove the matching lower bound of ten in Lean by adapting the moment and balancing arguments of [Alpers, Sections 3 and 4](https://arxiv.org/html/2612.15212v1) and choosing a prime for each possible first nonzero degree.
