# Seven Views, Two Images

[Try the interactive demo](https://ae-hackathons.github.io/seven-views/) · [Read the proof](nine.md) · [Check the evidence](evidence/)

![Two disjoint ten-pixel images with the same count on the highlighted diagonal](cover.png)

How few pixels can two different pictures have if seven exact X-rays agree? Count every pixel on each line parallel to a chosen direction. A single difference on one line distinguishes the pictures.

**Our computer-assisted argument gives ten pixels per image.** This is the minimum over choices of seven distinct directions on the integer lattice. The argument allows arbitrary finite coordinates. Lean checks the finite exclusions and a ten-pixel construction. The reduction from arbitrary convex hulls to the enumerated cases is a written argument, and we welcome scrutiny of that step.

## Try it in 30 seconds

Open the demo or launch [index.html](index.html) locally. Select a direction and a line offset. Follow the white line across both images. The highlighted pixels occur in different positions but the counts agree. Choose **Show hull** to see the 14 extreme vertices. Try the eighth direction, then reset and click one pixel. All seven original measurements now detect a change.

## What was open?

[Andreas Alpers, Table 4](https://mediatum.ub.tum.de/doc/1441933/1441933.pdf#page=18) recorded the bounds 8 ≤ ψ(7) ≤ 10. The example at ten is known. We reproduced the seven-vector product in [Viviana Ghiglione, Table 3.1](https://mediatum.ub.tum.de/doc/1453778/882647.pdf#page=67) up to reflection and translation. The contribution we propose is the lower bound. See the [literature review](priority.md) for the search limits. We make no claim of priority or independent peer review.

## How the proof works

1. [Cancel common pixels](NineReduction.lean). Every occupied line must contain equal numbers of points from each image. The only possible support sizes below ten per image are 14, 16 and 18.
2. [Exclude 14 and 16](audit.md). Two boundary lines per view force fourteen hull edges. The possible orders along the convex boundary lead to finite cases, including 20,258 tables with one or two extra points at size 16.
3. [Exclude 18](nine.md). Two independent programs and Lean produce the same 217,935 ordered projection tables. A test using determinants modulo two rejects 217,604. The remaining 331 contain a cyclic pattern that forces two different levels to coincide. The [worked example](evidence/example.txt) gives all labels and ranks. [Cycle.lean](Cycle.lean) proves the underlying algebra.
4. [Exhibit ten](Bounds.lean). The theorem ten_exists verifies every integer offset, including empty lines.

The 18-point argument uses two colors. It leaves the separate unsigned even-count question open. The demo illustrates the upper bound only.

## Reproduce

The quick test needs Python 3.10+ only. It compares the browser data with Lean, reconstructs the earlier example, tries all 144 single-cell flips and checks 36 ties in a surviving cyclic pattern.

```sh
python3 -B check_demo.py
python3 -B smoke.py
python3 -B audit.py
python3 -B nine/reproduce.py
```

The last command needs a C++17 compiler with GCC or Clang builtins. It generates both lists afresh, compares full tables including multiplicity, and checks the binary and cyclic counts. See the [rerun](evidence/independent.txt) and [smaller-case counts](evidence/small.txt).

For Lean 4.19.0 with matching Mathlib, use the pinned Lake configuration with network access for the first setup.

```sh
lake update
lake exe cache get
lake build
lake env lean Smoke.lean
lake env lean EdgeBudget.lean
```

The tested offline route is `sh verify.sh` followed by `lean EdgeBudget.lean` with the temporary build directory prepended to LEAN_PATH, with Lean on PATH and prebuilt Mathlib and its dependencies on LEAN_PATH. It compiles into an empty temporary directory. Allow several minutes. Inspect the [Lean output](evidence/lean.txt) and [support-edge counting lemma](evidence/edge.txt). Large finite checks use native_decide, which trusts the Lean compiler and runtime through Lean.ofReduceBool.

[no_projection_table](NineResult.lean) assumes membership in the generated list. [NineCoverage.lean](NineCoverage.lean) checks exact agreement with the manifest. The passage from geometry to generator membership is the main remaining formalization task. The smaller cases have a similar boundary. The [research log](RESEARCH.md) includes exploratory box searches that are unnecessary for the proof.

## Project

Tiago de Gaspari, AIAF Hackathons. Codex assisted with literature search, conjectures, algorithm design, proof development, Lean implementation, testing and presentation. The independent algorithms are checks within the same project. See [the five-minute talk](TALK.md) for the walkthrough.
