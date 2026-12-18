# Seven X-rays require ten pixels
A second proof for the integer plane

**Claim.** The least n for which two distinct n-point lattice sets can have equal line counts in seven pairwise nonparallel directions is ten. The minimum runs over all choices of the seven directions.

The proof adapts the moment method and balancing argument of [Alpers, Sections 3 and 4](https://arxiv.org/html/2612.15212v1). The key choice here is to use a different prime for each possible moment degree. The proof uses no convex hulls, table enumeration or coordinate bounds.

## 1. From X-rays to seven factors

Suppose n ≤ 9. Cancel common points, retaining two disjoint sets A and B of the same positive size N ≤ 9. Put S = A ∪ B, with weight +1 on A and −1 on B. Let D(f) be the sum of f over A minus its sum over B. Define the homogeneous polynomial

    M_r(s,t) = D((s x + t y)^r).

Every measured direction is parallel to a nonzero integer vector (u,v). Indeed a line through a point of A must also hit B. Equal counts give M_r(−v,u) = 0. Thus every nonzero M_r has all seven distinct linear factors u s + v t over the rationals.

Choose an integer linear functional injective on S by avoiding the finitely many forbidden slopes. If all M_r through degree N vanish, the two projected N-element sets have identical first N power sums. Newton’s identities give identical monic root polynomials, contradicting injectivity and disjointness. Since M_0 = 0, the first nonzero degree q satisfies 7 ≤ q ≤ N ≤ 9. Expanding M_r shows that all signed monomial moments of lower degree vanish.

## 2. Balance the directions at a suitable prime

For q = 7, 8, 9 take respectively p = 2, 3, 5. Each binomial coefficient C(q,i) is a unit modulo p. This follows immediately by checking the three rows of Pascal’s triangle.

Scale each of the seven factor vectors to integer coordinates not both divisible by p. Their reductions lie in p+1 projective classes. We can arrange that the largest class has size m ≤ 3. To see this, minimize the sum of the p-adic valuations of the 21 pairwise determinants over invertible rational substitutions and primitive representatives. This is a nonempty set of nonnegative integers.

If a class has size m ≥ 4, send it to the class of s by an integral unimodular substitution. Explicitly, for a vector (a,b) with b nonzero modulo p, take (a,b) to (b,a−kb), where k represents a/b modulo p. If b vanishes modulo p, do nothing. Now replace s by p s and divide the m affected forms by p. These and only these m forms needed division. Every pair determinant gains a factor p and each affected vector removes one p from its six incident determinants. The sum changes by 21−6m < 0, impossible.

Send a largest class to s. Thus 7 ≤ (p+1)m and 2m ≤ 7. A substitution on the variables corresponds to the transpose substitution on the points. Clearing denominators by a common dilation keeps them integral and distinct. It preserves the nonzero degree q and the vanishing below it. We use these coordinates henceforth.

## 3. Locate the first unit

Write H_i = D(x^i y^(q−i)) and divide all H_i by their positive common gcd d, giving h_i. Then M_q/d has coefficients C(q,i) h_i in ascending powers of s. At least one is a unit modulo p by the choice of p.

Factor the transformed polynomial over the rationals into the seven selected linear forms and a residual homogeneous factor of degree q−7. Scale the residual to integral coefficients with at least one unit modulo p. Their product G is nonzero modulo p since the polynomial ring over the field has no zero divisors. Both G and M_q/d are integral, nonzero modulo p and proportional over the rationals. Writing the ratio in lowest terms and clearing denominators shows that its numerator and denominator are both units modulo p.

Exactly m selected factors reduce to multiples of s. All others have nonzero t coefficient. The residual has first nonzero s exponent e between 0 and q−7. Therefore the first index a with h_a nonzero modulo p is m+e. Put b = q−a.

## 4. A rectangle of independent monomials

The (a+1)(b+1) monomials x^i y^j with 0 ≤ i ≤ a and 0 ≤ j ≤ b are linearly independent on S over the rationals.

Suppose a nontrivial rational combination vanishes on S. Clear denominators. Let r be its highest occupied total degree. For each column index k with (k,r−k) in the rectangle, multiply the relation by x^(a−k) y^(b−r+k) and apply D. Terms of degree below r disappear. After division by d the remaining equations are

    sum over i of c_i h_(a+i−k) = 0,

where c_i is the coefficient at (i,r−i) and i runs over the same index set as k. All exponents are nonnegative. Divide just these top coefficients by their common gcd so at least one is a unit modulo p. Take k largest with c_k a unit. Every term with i > k vanishes modulo p by that choice. Every term with i < k vanishes by the definition of a. The remaining term c_k h_a is nonzero modulo p, a contradiction.

Thus the number of points is at least (a+1)(q−a+1). The complete arithmetic is

    q   p   possible m   possible a   least rectangle size
    7   2       3             3                20
    8   3      2–3           2–4               21
    9   5      2–3           2–5               24

This contradicts |S| = 2N ≤ 18 in every case.

## 5. Attainment and scope

For the matching upper bound, start with a unit mass at the origin. For each of (1,0), (0,1), (1,1), (1,−1), (1,2), (2,1), (1,−2), subtract a translate of the current signed measure by that vector. Each difference creates zero line sums in its direction and preserves previous zeros. The resulting positive and negative supports are

    A   (0,0) (1,3) (2,−3) (2,−1) (3,2) (4,5) (5,−2) (5,1) (6,4) (7,1)
    B   (0,1) (1,−2) (2,1) (2,4) (3,−3) (4,0) (5,3) (5,5) (6,−1) (7,2)

Every nonzero weight is +1 or −1. This known construction gives ten, completing the argument. See [Ghiglione, Table 3.1](https://mediatum.ub.tum.de/doc/1453778/882647.pdf#page=67) up to a coordinate swap and translation, and the checked witness in [Bounds.lean](https://github.com/ae-hackathons/seven-views/blob/main/Bounds.lean).

The argument needs signed equality. An unsigned even-line-sum bound of twenty does not follow. No claim of research priority or outside peer review is made.
