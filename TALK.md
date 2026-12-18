# Seven Views, Two Images

Five-minute talk by Tiago de Gaspari. Allow about 25 seconds per slide and 50 seconds for the demo.

## 1. Seven views, two images

Tiago de Gaspari

AIAF Hackathons

Imagine having seven perfect scans of a picture and still getting every pixel wrong. I used Codex and Lean to investigate the smallest picture where that can happen.

Sources

https://ae-hackathons.github.io/seven-views/
https://github.com/ae-hackathons/seven-views/blob/main/Bounds.lean

## 2. How few pixels can fool seven X-rays?

8 ≤ ψ(7) ≤ 10

Alpers bounded the minimum number of pixels per image.

“It is an interesting open question to determine the precise values of ψℤᵈ(m), even for small m.”

Andreas Alpers, On the Tomography of Discrete Structures, Table 4

In Table 4, Alpers lists eight and ten as the lower and upper bounds. The question allows us to choose any seven nonparallel directions. The real plane has a different answer. Our pixels have integer coordinates.

Sources

https://mediatum.ub.tum.de/doc/1441933/1441933.pdf#page=18
Andreas Alpers, On the Tomography of Discrete Structures, Table 4 and preceding paragraph. The quotation uses inline notation for the subscript.

## 3. Ten pixels already hide a different image

Follow the white line. Each image has one pixel on it, in a different spot.

Change direction, try an eighth view, then flip one pixel.

Open the live demo

Select the diagonal at offset −2. Choose a second direction. The equality persists on every line. Now try (3, 1) and show the mismatch. Reset and switch off one pixel. The known example gives an upper bound. Our question is whether a smaller pair exists.

Sources

https://ae-hackathons.github.io/seven-views/
https://github.com/ae-hackathons/seven-views/blob/main/evidence/example.txt
Viviana Ghiglione, Table 3.1. https://mediatum.ub.tum.de/doc/1453778/882647.pdf#page=67

## 4. The smallest pair has ten pixels each

ψ(7) = 10

For any seven nonparallel lattice directions, the line counts determine every image of at most nine pixels among images of that size or smaller.

Lean 4 verifies both bounds on the entire integer lattice. The proof places no limit on coordinates or slopes.

The minimum runs over all choices of seven directions. The lower bound applies to every choice. One example suffices for the upper bound. We tried two ways to prove the lower bound.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/SevenProof.lean
https://github.com/ae-hackathons/seven-views/blob/main/Bounds.lean

## 5. Our first approach traced the boundary

Each outer line needs a pixel of each color after we cancel shared pixels.

7 views × 2 edges = 14

This led us to enumerate 217,935 tables for 18 points. Lean rejected every table, but we still had to justify the list by hand.

The gold outline joins the 14 extreme vertices in the ten-pixel example.

The outline shows fourteen extreme vertices. Each matching view forces two supporting edges once shared pixels are removed. We used these edges to constrain the order of lines. Could we avoid the entire enumeration?

Sources

https://github.com/ae-hackathons/seven-views/blob/main/audit.md
https://github.com/ae-hackathons/seven-views/blob/main/nine.md
https://github.com/ae-hackathons/seven-views/blob/main/review/REVIEW.md

## 6. A second proof starts with powers

What can nine powers tell us?

Project each pixel onto a number line. Sum the positions, then their squares, then their cubes. Compare the two images at each step.

For different images with at most nine pixels each, some projection must give different sums by the ninth power.

Following Andreas Alpers, consider the difference of the two sums of (sx + ty) raised to power q. Choose a projection separating the points. Newton’s identities recover the polynomial whose roots are the projected positions from the first nine power sums and the count. Different images must therefore disagree.

Sources

https://arxiv.org/html/2612.15212v1
https://github.com/ae-hackathons/seven-views/blob/main/PowerSums.lean

## 7. Seven matching views force seven factors

Only degrees 7, 8 and 9 remain

At the first power that distinguishes the images, the difference is a polynomial in the two projection weights.

Each matching view makes that polynomial vanish along a different line. Seven line factors require degree at least seven.

For direction (u,v), use weights (−v,u) to recover the measured offsets. Equal counts force zero difference there and at every multiple of those weights. The linear form us + vt divides the homogeneous polynomial. Lean clears denominators as it removes each factor.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/BinaryForms.lean
https://github.com/ae-hackathons/seven-views/blob/main/SevenProof.lean

## 8. Each degree has a useful prime

We want every binomial coefficient to survive when we take remainders. A different prime works for each degree.

Degree 7 works modulo 2. Every entry is odd.

1     7     21     35     35     21     7     1

For degree 8, use 3. For degree 9, use 5. We change coordinates to keep at most three directions in any one class modulo that prime.

See the balancing proof

This adapts Alpers’ balancing argument. Minimize the product of the 21 absolute pairwise determinants. If four directions coincide modulo the prime, stretch one coordinate and divide those vectors by the prime. The product gains 21 powers but loses at least 24. That contradicts minimality.

Sources

https://arxiv.org/html/2612.15212v1
https://github.com/ae-hackathons/seven-views/blob/main/Balance.lean
https://github.com/ae-hackathons/seven-views/blob/main/MomentAudit.lean

## 9. Nine pixels each leave too little room

4 × 5 = 20 sites required

In degree 7, the proof finds 20 independent functions on the occupied sites. Two nine-pixel images have at most 18 sites between them.

The same count gives at least 21 sites in degree 8 and 24 in degree 9. All three cases are impossible.

Read the calculation

Normalize the polynomial and find the first coefficient that survives modulo the chosen prime. In degree seven its index is three. The functions are xⁱyʲ for i from zero to three and j from zero to four. In a proposed dependence, lower moments vanish and the first surviving coefficient isolates one nonzero term. Twenty independent functions need at least twenty sites.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/moments.md
https://github.com/ae-hackathons/seven-views/blob/main/Factors.lean
https://github.com/ae-hackathons/seven-views/blob/main/MomentAudit.lean

## 10. Lean verifies the full theorem

'Tomography.seven_minimum' depends on axioms:

[propext, Classical.choice, Quot.sound]

Lean derives the lower bound from the line counts and checks the ten-pixel example at every integer offset.

The proof uses only Lean’s standard axioms. It needs no list of possible images or projection tables.

Read the Lean output

This is the actual axiom report from a clean build with Lean 4.19.0. The final statement says that ten is the least member of the set of attainable sizes. The construction uses kernel evaluation. Codex helped develop the arguments and write and test the Lean files.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/SevenProof.lean
https://github.com/ae-hackathons/seven-views/blob/main/evidence/moments.txt

## 11. Seven views, two images

Ten pixels are enough. Nine cannot work.

The ten-pixel example was known. Our proof closes the gap in Alpers’ table by ruling out every smaller pair.

Explore the example or check the theorem yourself.

Read the proof

Try the demo

The new proof builds on Andreas Alpers’ moment method. We welcome review of the theorem statement and prior work. A machine proof establishes the result under the stated definitions. It cannot settle who proved it first. The unsigned parity problem is separate.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/priority.md
https://arxiv.org/html/2612.15212v1
https://github.com/ae-hackathons/seven-views/blob/main/SevenProof.lean
