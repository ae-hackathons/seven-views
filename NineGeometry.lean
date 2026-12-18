import NineCheck

namespace Tomography.Nine

/-- If x lies on the left of y along a tied chord in direction a,
its projection is strictly larger in the next direction b. -/
theorem later_order {a b x y : Point} (ab : 0 < offset a b)
    (tie : offset a x = offset a y) (side : dot a x < dot a y) :
    offset b y < offset b x := by
  have e : (a.1^2+a.2^2) * (offset b x - offset b y) =
      offset a b * (dot a y - dot a x) + dot a b * (offset a x - offset a y) := by
    unfold offset dot
    ring
  rw [tie, sub_self, mul_zero, add_zero] at e
  exact sub_pos.mp (pos_of_mul_pos_right (e.symm ▸ mul_pos ab (sub_pos.mpr side))
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- The two non-strict endpoints cannot straddle a reversed order.
This is the sign change pruning rule for any three ordered views. -/
theorem after_crossing {a b c x y : Point} (ab : 0 < offset a b)
    (bc : 0 < offset b c) (ac : 0 < offset a c) (ne : x ≠ y)
    (first : offset a x ≤ offset a y) (prev : offset b y ≤ offset b x) :
    offset c y < offset c x := by
  by_contra! h
  exact not_le_of_gt (sweep_strict ab bc ac first h ne) prev

/-- A realization with coordinates in an arbitrary frame and directions
indexed by view number yields the normalized input to the checker. -/
theorem normalize {r : Fin 7 → ℕ} {p : V → Point} {d : Fin 7 → Point}
    (valid : ∀ i, d i ≠ (0,0))
    (sep : ∀ i j, i ≠ j → offset (d i) (d j) ≠ 0)
    (proj : ∀ i x y, level (r i) x = level (r i) y ↔ offset (d i) (p x) = offset (d i) (p y)) :
    ∃ f, Realizes (fun x => p x - p 0) f ((List.finRange 7).map r) := by
  classical
  let g := fun a => if h : ∃ i, r i = a then Classical.choose h else (0 : Fin 7)
  have rg (a) (ha : a ∈ (List.finRange 7).map r) : r (g a) = a := by
    obtain ⟨i,_,e⟩ := List.mem_map.mp ha
    have h : ∃ j, r j = a := ⟨i,e⟩
    simp only [g,dif_pos h]
    exact Classical.choose_spec h
  refine ⟨fun a => d (g a),fun _ _ => valid _,?_,?_⟩
  · intro a ha b hb ne
    exact sep _ _ (fun e => ne ((rg a ha).symm.trans ((congrArg r e).trans (rg b hb))))
  · intro a ha x y
    have h := proj (g a) x y
    rw [rg a ha] at h
    rw [h]
    have shift (t z w : Point) : offset t (z-w) = offset t z - offset t w := by
      simp [offset]
      ring
    simp only [shift,sub_left_inj]

/-- Every occupied level occurs in A, even for a chain that mixes colors. -/
theorem chain_bound {A B : Finset Point} {d : Point} (same : xray A d = xray B d)
    {n : ℕ} (p : ℕ → Point) (inside : ∀ i < n, p i ∈ A ∪ B)
    (turn : ∀ i, i+1 < n → 0 < offset d (p (i+1) - p i)) :
    n ≤ ((A ∪ B).image (offset d)).card ∧ ((A ∪ B).image (offset d)).card ≤ A.card := by
  have inc {i j : ℕ} (lt : i < j) (hj : j < n) : offset d (p i) < offset d (p j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have step := turn j hj
      have e : offset d (p (j+1) - p j) = offset d (p (j+1)) - offset d (p j) := by
        simp [offset]
        ring
      rw [e] at step
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|less
      · subst i; exact sub_pos.mp step
      · exact lt_trans (ih less (by omega)) (sub_pos.mp step)
  constructor
  · have bound : (Finset.range n).card ≤ ((A ∪ B).image (offset d)).card := by
      apply Finset.card_le_card_of_injOn (fun i => offset d (p i))
      · exact fun i hi => Finset.mem_image.mpr ⟨p i,inside i (Finset.mem_range.mp hi),rfl⟩
      · intro i hi j hj eq
        rcases lt_trichotomy i j with a|a|a
        · exact False.elim ((inc a (Finset.mem_range.mp hj)).ne eq)
        · exact a
        · exact False.elim ((inc a (Finset.mem_range.mp hi)).ne eq.symm)
    simpa using bound
  · apply le_trans _ (Finset.card_image_le (s := A) (f := offset d))
    apply Finset.card_le_card
    intro k hk
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
    rcases Finset.mem_union.mp hx with ha|hb
    · exact Finset.mem_image.mpr ⟨x,ha,rfl⟩
    have pos : 0 < xray B d (offset d x) :=
      Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
    rw [← same] at pos
    obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
    exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mp hy⟩

end Tomography.Nine
