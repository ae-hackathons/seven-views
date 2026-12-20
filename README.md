# Seven Views, Two Images

> **Indago · Local Lean check**
>
> Indago’s local Lean checker passed 80 theorem declarations in the nine modules of the moment proof. The hosted paper review has not run.
>
> [Local verification record](INDAGO.md) · [Indago checker](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean)

**Formal proof in Lean 4**

[Slides 14–16](talk.pdf#page=14) explain the proof and show the Lean code for the main steps. The appendix speaker notes contain the full source. The [Lean project](lean-proof.zip) includes the source files, build instructions and verification log. The same ZIP is attached to the PDF.

[Full paper](https://ae-hackathons.github.io/seven-views/paper.pdf) · [LaTeX source](paper.tex) · [Public slides](https://ae-hackathons.github.io/seven-views/talk.pdf) · [Five-minute talk](TALK.md) · [Submission](SUBMISSION.md) · [Fresh Lean build](proof-check.txt)

[Try the interactive demo](https://ae-hackathons.github.io/seven-views/) · [Read the proof](moments.md) · [Short proof note](SevenViews-SecondProof.pdf) · [Lean theorem](SevenProof.lean) · [Clean build](evidence/moments.txt)

![Two disjoint ten-pixel images with the same count on the highlighted diagonal](cover.png)

How few pixels can two different pictures have if seven exact X-rays agree? Count every pixel on each line parallel to a chosen direction. A single difference on one line distinguishes the pictures.

**Ten pixels per image.** Lean 4 proves [Tomography.seven_minimum](SevenProof.lean) end to end. For every choice of seven pairwise nonparallel lattice directions, two finite images with at most nine pixels each and identical line counts must coincide. For one choice of seven directions, two distinct ten-pixel images agree. There is no grid or slope bound.

## Try it in 30 seconds

Open the demo or launch [index.html](index.html) locally. Select a direction and a line offset. Follow the white line across both images. The highlighted pixels occur in different positions but the counts agree. Choose **Show hull** to see the 14 extreme vertices. Try the eighth direction, then reset and click one pixel. All seven original measurements now detect a change.

## What was open?

[Andreas Alpers, Table 4](https://mediatum.ub.tum.de/doc/1441933/1441933.pdf#page=18) recorded the bounds 8 ≤ ψ(7) ≤ 10. The example at ten is known. We reproduced the seven-vector product in [Viviana Ghiglione, Table 3.1](https://mediatum.ub.tum.de/doc/1453778/882647.pdf#page=67) up to reflection and translation. The contribution we propose is the lower bound. See the [literature review](priority.md) for the search limits. We make no claim of priority or independent peer review.

## How the proof works

Suppose two different images of at most nine pixels agree in seven views. Their union has at most 18 points. The proof forces it to contain at least 20.

1. [Power sums](PowerSums.lean) distinguish the images by degree nine, using Newton’s identities. The first nonzero difference is a homogeneous polynomial. Each matching view forces a [linear factor](BinaryForms.lean), so its degree is 7, 8 or 9.
2. Use the prime 2, 3 or 5 respectively. This choice keeps every binomial coefficient in that degree nonzero modulo the prime. [Balance.lean](Balance.lean) minimizes a product of 21 determinants to control how many factors can coincide modulo the prime. This step adapts [Alpers, Sections 3 and 4](https://arxiv.org/html/2612.15212v1).
3. [Factors.lean](Factors.lean) locates the first nonzero coefficient after normalization. [MomentAudit.lean](MomentAudit.lean) turns its position into a rectangle of independent monomials. Their number is at least 20, 21 or 24 respectively. On at most 18 points that is impossible.
4. [SevenProof.lean](SevenProof.lean) derives these conditions from the X-rays and combines uniqueness with the [ten-pixel example](Bounds.lean). The final theorem is `IsLeast sevenSizes 10`. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

This solves the signed image problem. Whether 18 points can have unsigned even counts in all seven directions remains a separate question.

## Verify the theorem

Use Lean and Mathlib v4.19.0. With the pinned Lake configuration, run

```sh
lake update
lake exe cache get
lake build SevenProof
lake env lean SevenProof.lean
```

The [recorded run](evidence/moments.txt) used `sh verify-moments.sh` with Lean on PATH and prebuilt Mathlib and its dependencies on LEAN_PATH. This compiles the nine files in an empty temporary directory. The proof needs no enumeration, Python, native decision procedure or external certificate.

## Earlier geometric approach and demo tests

The first approach uses [convex hulls](audit.md) and [217,935 projection tables](nine.md). Its reduction to the generated list is handwritten. See the [audit and numerical stress tests](review/REVIEW.md). The theorem above is independent of this reduction.

The quick test needs Python 3.10+ only. It compares the browser data with Lean, reconstructs the earlier example, tries all 144 single-cell flips and checks 36 ties in a surviving cyclic pattern.

```sh
python3 -B check_demo.py
python3 -B smoke.py
python3 -B audit.py
python3 -B nine/reproduce.py
```

The last command needs a C++17 compiler with GCC or Clang builtins. It generates both lists afresh, compares full tables including multiplicity, and checks the binary and cyclic counts. See the [rerun](evidence/independent.txt) and [smaller-case counts](evidence/small.txt).

For the earlier geometry modules, see [verify.sh](verify.sh) and [the original Lean output](evidence/lean.txt). These finite checks use native evaluation. The [research log](RESEARCH.md) includes exploratory box searches.

Run pdflatex paper.tex twice to rebuild the paper.

## Project

Tiago de Gaspari, AIAF Hackathons. Codex assisted with literature search, conjectures, algorithm design, proof development, Lean implementation, testing and presentation. The independent algorithms are checks within the same project. See [the five-minute talk](TALK.md) for the walkthrough.
