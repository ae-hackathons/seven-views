import Parity

namespace Tomography

/-- If direction b is between a and c in a half-turn, two offsets
ordered at the endpoints remain ordered in the middle. -/
theorem sweep_order {a b c p q : Point}
    (ab : 0 < offset a b) (bc : 0 < offset b c) (ac : 0 < offset a c)
    (lo : offset a p ≤ offset a q) (hi : offset c p ≤ offset c q) :
    offset b p ≤ offset b q := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ ac
  calc
    _ = offset b c * (offset a q - offset a p) +
        offset a b * (offset c q - offset c p) := by unfold offset; ring
    _ ≥ 0 := add_nonneg (mul_nonneg bc.le (sub_nonneg.mpr lo))
      (mul_nonneg ab.le (sub_nonneg.mpr hi))

variable {I : Type}

/-- R a b c d means a,b share a projection level and c,d share a
possibly different level of the same projection. -/
structure MinorSystem (R : I → I → I → I → Prop) (w : I → I → ℤ) : Prop where
  diag : ∀ i, w i i = 0
  skew : ∀ i j, w i j = -w j i
  parallel : ∀ a b c d, R a b c d → w a c + w b d = w a d + w b c
  plucker : ∀ i j x y, w i j * w x y = w i x * w j y - w i y * w j x

private theorem parallel_zero {u v d : Point} (hd : d ≠ (0,0))
    (hu : offset d u = 0) (hv : offset d v = 0) : offset u v = 0 := by
  have zero (t : ℤ) (h : t ≠ 0)
      (eq : t * offset u v = 0) : offset u v = 0 :=
    (mul_eq_zero.mp eq).resolve_left h
  by_cases h : d.1 = 0
  · apply zero d.2 (fun z => hd (Prod.ext h z))
    calc
      _ = u.2 * offset d v - v.2 * offset d u := by unfold offset; ring
      _ = 0 := by rw [hu,hv]; ring
  · apply zero d.1 h
    calc
      _ = u.1 * offset d v - v.1 * offset d u := by unfold offset; ring
      _ = 0 := by rw [hu,hv]; ring

theorem minor_system {R : I → I → I → I → Prop} (p : I → Point)
    (lines : ∀ a b c d, R a b c d → ∃ u : Point, u ≠ (0,0) ∧
      offset u (p a) = offset u (p b) ∧ offset u (p c) = offset u (p d)) :
    MinorSystem R (fun i j => offset (p i) (p j)) := by
  constructor
  · intro i; unfold offset; ring
  · intro i j; unfold offset; ring
  · intro a b c d h
    obtain ⟨u,hu,hab,hcd⟩ := lines a b c d h
    have diff (i j : I) : offset u (p i - p j) = offset u (p i) - offset u (p j) := by
      simp only [offset, Prod.fst_sub, Prod.snd_sub]; ring
    have z := parallel_zero (u := p a - p b) (v := p c - p d) hu
      (by rw [diff, hab, sub_self]) (by rw [diff, hcd, sub_self])
    simp only [offset, Prod.fst_sub, Prod.snd_sub] at z ⊢
    linarith
  · intro i j x y; unfold offset; ring

variable {R : I → I → I → I → Prop} {w : I → I → ℤ}

-- All equations are homogeneous. Divide every minor by two together,
-- without assuming the original lattice points span the full lattice.
theorem MinorSystem.primitive {w : I → I → ℤ} (h : MinorSystem R w) (o a b : I)
    (origin : ∀ i, w o i = 0) (nz : w a b ≠ 0) :
    ∃ v : I → I → ℤ, MinorSystem R v ∧ (∀ i, v o i = 0) ∧
      ∃ x y, v x y % 2 = 1 := by
  by_cases odd : ∃ x y, w x y % 2 = 1
  · exact ⟨w,h,origin,odd⟩
  push_neg at odd
  let v := fun i j => w i j / 2
  have e (i j) : w i j = 2 * v i j := by
    have := odd i j
    unfold v
    omega
  have hv : MinorSystem R v := by
    constructor
    · intro i; have := e i i; have := h.diag i; omega
    · intro i j; have := e i j; have := e j i; have := h.skew i j; omega
    · intro i j k l hr
      have p := h.parallel i j k l hr
      simp only [e] at p
      omega
    · intro i j x y
      have p := h.plucker i j x y
      simp only [e] at p
      linarith
  have h0 (i) : v o i = 0 := by have := origin i; have := e o i; omega
  have ne : v a b ≠ 0 := by have := e a b; omega
  exact hv.primitive o a b h0 ne
termination_by (w a b).natAbs
decreasing_by have := e a b; omega


/-- The binary matrix checked by hull.py. Equations are expressed with
integer remainders, so the reduction needs no assumptions on denominators. -/
structure BinaryMinors (R : I → I → I → I → Prop) (o : I) (u : I → I → ℤ) : Prop where
  bit : ∀ i j, u i j = 0 ∨ u i j = 1
  origin : ∀ i, u o i = 0
  diag : ∀ i, u i i = 0
  sym : ∀ i j, u i j = u j i
  nonzero : ∃ x y, u x y = 1
  parallel : ∀ a b c d, R a b c d →
    (u a c + u b d) % 2 = (u a d + u b c) % 2
  reconstruct : ∀ x y, u x y = 1 → ∀ i j,
    u i j = (u i x * u j y + u i y * u j x) % 2

theorem binary_obstruction (p : I → Point) (o a b : I) (origin : p o = (0,0))
    (area : offset (p a) (p b) ≠ 0)
    (lines : ∀ i j k l, R i j k l → ∃ d : Point, d ≠ (0,0) ∧
      offset d (p i) = offset d (p j) ∧ offset d (p k) = offset d (p l)) :
    ∃ u, BinaryMinors R o u := by
  obtain ⟨v,h,h0,odd⟩ := (minor_system p lines).primitive o a b
    (fun i => by simp [origin, offset]) area
  refine ⟨fun i j => v i j % 2, ?_, ?_, ?_, ?_, odd, ?_, ?_⟩
  · intro i j; omega
  · intro i; rw [h0]; rfl
  · intro i; rw [h.diag]; rfl
  · intro i j; have := h.skew i j; omega
  · intro i j k l hij
    have := h.parallel i j k l hij
    omega
  · intro x y pivot i j
    have eq := congrArg (fun z => z % 2) (h.plucker i j x y)
    dsimp at eq
    rw [Int.mul_emod, pivot, mul_one, Int.sub_emod, Int.mul_emod (v i x),
      Int.mul_emod (v i y)] at eq
    omega

/-- A strict comparison cannot become a tie between two projections
that agree on the weak order. -/
theorem sweep_strict {a b c p q : Point}
    (ab : 0 < offset a b) (bc : 0 < offset b c) (ac : 0 < offset a c)
    (lo : offset a p ≤ offset a q) (hi : offset c p ≤ offset c q)
    (ne : p ≠ q) : offset b p < offset b q := by
  have pos : 0 < offset a q - offset a p ∨ 0 < offset c q - offset c p := by
    by_contra! z
    exact ne (intersect ac.ne' (by omega) (by omega))
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ ac.le
  calc
    _ = offset b c * (offset a q - offset a p) +
        offset a b * (offset c q - offset c p) := by unfold offset; ring
    _ > 0 := by
      rcases pos with l | r
      · exact add_pos_of_pos_of_nonneg (mul_pos bc l) (mul_nonneg ab.le (sub_nonneg.mpr hi))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg bc.le (sub_nonneg.mpr lo)) (mul_pos ab r)

end Tomography
