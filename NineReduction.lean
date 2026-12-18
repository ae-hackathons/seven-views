import Bounds

namespace Tomography

/-- Cancel every common pixel before applying the support bounds. -/
theorem nine_cases {A B D : Finset Point} (dirs : Directions D)
    (seven : D.card = 7) (ha : A.card ≤ 9) (hb : B.card ≤ 9)
    (ne : A ≠ B) (same : ∀ d ∈ D, xray A d = xray B d) :
    (∃ S : Finset Point, EvenLines S D ∧ (S.card = 14 ∨ S.card = 16)) ∨
    (Disjoint A B ∧ A.card = 9 ∧ B.card = 9 ∧ (A ∪ B).card = 18 ∧ EvenLines (A ∪ B) D) := by
  let S := (A \ B) ∪ (B \ A)
  have hs : S.Nonempty := by
    by_contra empty
    apply ne
    ext p
    by_cases a : p ∈ A <;> by_cases b : p ∈ B <;> simp [a,b]
    · exact empty ⟨p,by simp [S,a,b]⟩
    · exact empty ⟨p,by simp [S,a,b]⟩
  have even : EvenLines S D := by
    intro d hd k
    let f := fun p => offset d p = k
    let X := A.filter f
    let Y := B.filter f
    have eq : X.card = Y.card := congrFun (same d hd) k
    have split : S.filter f = (X \ (X ∩ Y)) ∪ (Y \ (X ∩ Y)) := by
      ext p
      simp [X,Y,S]
      tauto
    have disj : Disjoint (X \ (X ∩ Y)) (Y \ (X ∩ Y)) := by
      apply Finset.disjoint_left.mpr
      intro p px py
      exact (Finset.mem_sdiff.mp px).2 (Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp px).1,(Finset.mem_sdiff.mp py).1⟩)
    change (S.filter f).card % 2 = 0
    rw [split, Finset.card_union_of_disjoint disj, Finset.card_sdiff Finset.inter_subset_left,
      Finset.card_sdiff Finset.inter_subset_right,eq]
    omega
  have sub : S ⊆ A ∪ B := by
    intro p hp
    simp [S] at hp
    simp
    tauto
  have le := Finset.card_le_card sub
  have sum := Finset.card_union_add_card_inter A B
  rcases remaining_cases hs dirs seven even (by omega) with e|e|e
  · exact Or.inl ⟨S,even,Or.inl e⟩
  · exact Or.inl ⟨S,even,Or.inr e⟩
  · have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    have empty : A ∩ B = ∅ := Finset.card_eq_zero.mp (by omega)
    exact Or.inr ⟨Finset.disjoint_iff_inter_eq_empty.mpr empty,by omega,by omega,
      by omega,eq ▸ even⟩

end Tomography
