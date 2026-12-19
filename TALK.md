# Seven Views, Two Images

Five-minute talk by Tiago de Gaspari. Allow 45 seconds for the demonstration on slide 4.

## 1. Seven views, two images

Tiago de Gaspari

AIAF Hackathons

Imagine a scanner looking for tiny specks inside a sealed box. It tells you how many specks each ray crosses. Can you work backwards to find exactly where they are? I used Codex and Lean to study the simplest version of that question.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/Renyi.lean

## 2. Can you tell these two pictures apart?

1  0       0  1
0  1       1  0

A 1 means a dark pixel. A 0 means an empty spot. Our scanner counts dark pixels along each line.

Every row has one. Every column has one. The two scans agree even though every pixel moved.

Read across the first picture, then down. Both times you hear one, one. Now repeat for the other picture. A diagonal scan would tell these pictures apart. One view means measuring every parallel line in a single direction.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/Renyi.lean

## 3. Would seven angles settle it?

How small can a hidden pair be?

Imagine reconstructing a picture from seven scans. If two pictures give the same counts, even perfect software has to guess between them.

Andreas Alpers reported that the smallest such pair had between eight and ten dark pixels per picture. Which was it?

The earlier bounds in Alpers’ Table 4

Our pictures are dots on a square grid that can extend forever. One view gives every line count in one direction. Opposite directions count as the same view. We ask how small two different pictures can be if some seven views agree.

Sources

https://mediatum.ub.tum.de/doc/1441933/1441933.pdf#page=18

## 4. Ten dots can fool all seven scans

Follow the white line. It hits one dot in each picture, in a different place.

Try all seven angles. Then try an eighth or click a dot to remove it.

Open the live demo

Show the diagonal at offset −2. Compare a second view. Every line count agrees. Try (3,1), then reset. Switch one pixel off to see all seven comparisons fail. This known pair proves that ten dots are enough. Can anyone do it with nine?

Sources

https://ae-hackathons.github.io/seven-views/
https://github.com/ae-hackathons/seven-views/blob/main/Bounds.lean
https://mediatum.ub.tum.de/doc/1453778/882647.pdf#page=67

## 5. Nine dots are safe. Ten can fool us.

The minimum is ten dots per picture.

With nine dots or fewer, any seven different viewing angles on the grid pin down the picture exactly.

At ten, the wrong choice of angles can hide a completely different picture. The demo shows one such choice.

This is a guarantee about perfect line counts on a grid. It says only one picture fits the measurements. It gives no guarantee about speed, noisy data or real medical scans. Here is why nine is impossible.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/SevenProof.lean

## 6. How many places can two pictures use?

The pair on the left uses 20 places. Now imagine two pictures with only nine dots each.

9 + 9 = 18 at most

If we can show that a matching pair needs at least 20 places, we can rule out nine dots or fewer.

Imagine laying the grids on top of each other. Count a place only once if both pictures use it.

The two panels use the same grid. Imagine laying them on top of one another. The example has no overlap, so it uses twenty places. Any pair with at most nine dots each uses at most eighteen. Our first approach traced the gold outline. The finished proof only needs the positions.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/SevenProof.lean

## 7. Adding squares can reveal a difference

0 + 2 = 1 + 1

Number the diagonals of our tiny pictures 0, 1 and 2. The dots land on lines 0 and 2 in one picture and both on line 1 in the other.

Square each number first and we get 4 versus 2. We can also try cubes, fourth powers and so on until we find a difference.

Start with the top left corner as zero. Moving right or down adds one. The numbers on the four cells are zero and one, then one and two. The two pictures have the same sum but different sums of squares. We can keep going with cubes and higher powers.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/PowerSums.lean

## 8. Why only three powers matter

Only powers 7, 8 and 9 remain.

For two different nine-dot pictures, some angle reveals a difference by the ninth power. Nine power sums are enough to recover nine line numbers.

But seven angles give a tie. A power below seven cannot tie at seven angles unless it ties everywhere.

Pick an angle that puts every dot on its own line. Newton’s identities show that nine sums recover the nine positions, including repeats. Now vary the angle. The score difference for power k is a polynomial of degree at most k in the slope, using coordinates that keep all seven slopes finite. Like a straight line that can cross zero only once, a nonzero polynomial of degree k has at most k roots. That leaves seven, eight or nine.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/PowerSums.lean
https://github.com/ae-hackathons/seven-views/blob/main/BinaryForms.lean
https://arxiv.org/html/2612.15212v1

## 9. A shortcut with remainders

Squaring (x + y) gives x² + 2xy + y². The numbers in front are 1, 2 and 1. We can do the same for higher powers.

At power 7, every number in the list is odd.

1     7     21     35     35     21     7     1

Divide by 2 and every number leaves 1. So none disappears when we keep just the remainders. For powers 8 and 9, we divide by 3 and 5 instead.

How we choose coordinates

These are the coefficients when expanding (x + y) to the seventh power. Keeping remainders simplifies the arithmetic without losing any coefficient in the list. Following Alpers, we also change grid coordinates so that at most three of the seven directions look alike after taking remainders. Lean proves this by minimizing a product of areas.

Sources

https://arxiv.org/html/2612.15212v1
https://github.com/ae-hackathons/seven-views/blob/main/Balance.lean
https://github.com/ae-hackathons/seven-views/blob/main/MomentAudit.lean

## 10. Where do the 20 places come from?

1    x    x²    x³
y    xy   x²y   x³y
y²   xy²  x²y²  x³y²
y³   xy³  x²y³  x³y³
y⁴   xy⁴  x²y⁴  x³y⁴

Each formula scores a dot using its column x and row y. At power 7, the first term to survive our test is x³y⁴. That gives four choices of x power and five of y.

Each formula gives a list of scores, one per place. Lean checks that no list can be built by scaling and adding the others.

Imagine writing one list per formula, with one entry per occupied place. Why this rectangle? After balancing, the first surviving term is x cubed times y to the fourth power. Its divisors form four columns and five rows. Suppose a combination of their lists vanished. Multiply by a complementary formula so a chosen term reaches that first survivor. Lower powers tie between the images, and the other top terms vanish in the remainder calculation. The chosen term survives, a contradiction.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/moments.md
https://github.com/ae-hackathons/seven-views/blob/main/MomentAudit.lean

## 11. Why 20 lists can’t fit into 18 places

20 needed. Only 18 available.

With 18 places, each list has 18 entries. Any list can be built from 18 basic lists, each with a single 1 and zeros everywhere else.

Power 7 needs 20 lists that are independent of each other. Powers 8 and 9 need at least 21 and 24. None fits.

Read the proof step by step

Think of two places. The lists (1,0) and (0,1) let us build any pair of scores by scaling and adding. A third independent list cannot fit. The same principle works for eighteen places. The three lower bounds all exceed eighteen.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/moments.md
https://github.com/ae-hackathons/seven-views/blob/main/MomentAudit.lean

## 12. How did we check the proof?

Codex helped write the argument.

Lean checked every step.

Lean is a program that checks mathematical reasoning. We gave it the rules for a picture, a scan and a match.

It verified that nine dots cannot fool seven scans anywhere on the grid. It also checked every line of the ten-dot example.

Read the verification log

A search of even a huge grid could miss a picture farther out. Our first search checked 217,935 possible orderings but left the link to geometry on paper. The second proof works on an unlimited grid. The Lean kernel checks both bounds with only its standard axioms. People still need to check that the definitions match the intended problem and assess prior work.

Sources

https://github.com/ae-hackathons/seven-views/blob/main/SevenProof.lean
https://github.com/ae-hackathons/seven-views/blob/main/evidence/moments.txt
https://github.com/ae-hackathons/seven-views/blob/main/review/REVIEW.md

## 13. When can we trust a reconstruction?

Up to nine dots, seven scans settle it.

At ten dots, even a perfect match to seven scans can leave two answers. No algorithm can tell which picture was there from those counts alone.

For the pair we saw, one extra angle reveals the difference.

Read the proof

Try the demo

For this ideal grid model, the result tells us when information is missing even with perfect software. You might need another view or knowledge about the object. We are not promising that an eighth view always works. The example predates us. We used Alpers’ method to close the recorded gap, and we welcome references to any earlier proof.

Sources

https://mediatum.ub.tum.de/doc/1441933/1441933.pdf#page=18
https://arxiv.org/html/2612.15212v1
https://github.com/ae-hackathons/seven-views/blob/main/priority.md

## Formal proof in Lean 4

[Slides 14–16](talk.pdf#page=14) explain the proof and show the Lean code for the main steps. The appendix speaker notes contain the full source. The [Lean project](lean-proof.zip) includes the source files, build instructions and verification log. The same ZIP is attached to the PDF.

### 14. Seven scans force seven factors

For each power, subtract the two sums of projected coordinates raised to that power. Every matching direction forces a linear factor. Seven distinct factors require degree at least seven. Nine power sums already determine nine projected values.

The first lines below begin the contradiction proof. The differing lemma uses a projection separating the points and Newton’s identities.

### 15. Why the lower bound reaches 20

For degrees 7, 8 and 9 use primes 2, 3 and 5. Balancing the directions limits the first surviving exponent a. The monomials dividing the surviving term give (a + 1)(q − a + 1) independent functions.

Here a is t + e. The proof below checks the final finite inequality. The rectangle lemma proves independence by isolating a surviving term in any proposed relation.

### 16. Ten pixels per image are necessary

Two images with at most nine pixels each occupy at most 18 sites. Those sites can support at most 18 independent functions. The proof needs at least 20. The known ten-pixel pair then attains the minimum.

The first branch supplies the known example. The second uses uniqueness to contradict a smaller pair. The result concerns equal integer line sums in seven pairwise nonparallel lattice directions.
