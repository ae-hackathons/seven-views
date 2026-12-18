import Parity

namespace Tomography

private def a10 : Finset Point :=
  {(0,0),(1,3),(2,-3),(2,-1),(3,2),(4,5),(5,-2),(5,1),(6,4),(7,1)}
private def b10 : Finset Point :=
  {(0,1),(1,-2),(2,1),(2,4),(3,-3),(4,0),(5,3),(5,5),(6,-1),(7,2)}
private def views : Finset Point :=
  {(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1),(1,-2)}

private theorem all_offsets {A B D : Finset Point}
    (test : ∀ d ∈ D, ∀ p ∈ A ∪ B, xray A d (offset d p) = xray B d (offset d p)) :
    ∀ d ∈ D, xray A d = xray B d := by
  intro d hd
  funext k
  by_cases h : ∃ p ∈ A ∪ B, offset d p = k
  · obtain ⟨p,hp,rfl⟩ := h
    exact test d hd p hp
  · have zero (C : Finset Point) (sub : C ⊆ A ∪ B) : xray C d k = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨p,hp⟩
      obtain ⟨hc,eq⟩ := Finset.mem_filter.mp hp
      exact h ⟨p,sub hc,eq⟩
    rw [zero A Finset.subset_union_left, zero B Finset.subset_union_right]

set_option maxHeartbeats 4000000 in
theorem ten_exists : ∃ A B D : Finset Point, A ≠ B ∧ A.card = 10 ∧ B.card = 10 ∧
    D.card = 7 ∧ Directions D ∧ ∀ d ∈ D, xray A d = xray B d := by
  refine ⟨a10,b10,views,by decide,by decide,by decide,by decide,
          ⟨by decide,by decide⟩,all_offsets ?_⟩
  decide +kernel

/-- The only support sizes to exclude in the eight-point problem. -/
theorem ambiguity_support {A B D : Finset Point} (dirs : Directions D)
    (seven : D.card = 7) (ha : A.card ≤ 8) (hb : B.card ≤ 8)
    (ne : A ≠ B) (same : ∀ d ∈ D, xray A d = xray B d) :
    ∃ S : Finset Point, EvenLines S D ∧ (S.card = 14 ∨ S.card = 16) := by
  let S := (A \ B) ∪ (B \ A)
  have hs : S.Nonempty := by
    by_contra empty
    apply ne
    ext p
    by_cases a : p ∈ A <;> by_cases b : p ∈ B <;> simp [a,b]
    · exact empty ⟨p,by simp [S,a,b]⟩
    · exact empty ⟨p,by simp [S,a,b]⟩
  have size : S.card ≤ 16 := by
    have h := Finset.card_union_le (A \ B) (B \ A)
    have := Finset.card_le_card (Finset.sdiff_subset : A \ B ⊆ A)
    have := Finset.card_le_card (Finset.sdiff_subset : B \ A ⊆ B)
    unfold S
    omega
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
  have := remaining_cases hs dirs seven even (by omega)
  exact ⟨S,even,by omega⟩

end Tomography
