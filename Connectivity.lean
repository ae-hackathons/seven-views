import Parity

namespace Tomography

/-- A vertex cut in the graph joining points on common lines in D.
After deleting R, the nonempty sides A and B have no edge between them. -/
structure Cut (S D A B R : Finset Point) : Prop where
  cover : S = A ∪ B ∪ R
  ab : Disjoint A B
  rest : Disjoint (A ∪ B) R
  ha : A.Nonempty
  hb : B.Nonempty
  apart : ∀ d ∈ D, ∀ p ∈ A, ∀ q ∈ B, offset d p ≠ offset d q

variable {S D A B R : Finset Point}

theorem Cut.size (cut : Cut S D A B R) :
    S.card = A.card + B.card + R.card := by
  rw [cut.cover, Finset.card_union_of_disjoint cut.rest,
    Finset.card_union_of_disjoint cut.ab]

/-- Partners cannot cross a cut. Count oriented supports separately on each side. -/
theorem Cut.edge_starts (cut : Cut S D A B R) (dirs : Directions D) (even : EvenLines S D) :
    2 * D.card ≤ (starts A D).card + 2 * R.card ∧
    2 * D.card ≤ (starts B D).card + 2 * R.card := by
  have partner := even_partners even
  simp only [Partners, Finset.union_empty, cut.cover, Finset.mem_union] at partner
  constructor
  · apply starts_bound cut.ha dirs
    intro d hd p hp
    obtain ⟨q,hq,ne,eq⟩ := partner d hd p (.inl (.inl hp))
    refine ⟨q, Finset.mem_union.mpr ?_, ne, eq⟩
    rcases hq with (h | h) | h
    · exact .inl h
    · exact (cut.apart d hd p hp q h eq).elim
    · exact .inr h
  · apply starts_bound cut.hb dirs
    intro d hd p hp
    obtain ⟨q,hq,ne,eq⟩ := partner d hd p (.inl (.inr hp))
    refine ⟨q, Finset.mem_union.mpr ?_, ne, eq⟩
    rcases hq with (h | h) | h
    · exact (cut.apart d hd q h p hp eq.symm).elim
    · exact .inl h
    · exact .inr h

theorem Cut.sides (cut : Cut S D A B R) (dirs : Directions D) (even : EvenLines S D) :
    2 * D.card ≤ A.card + 2 * R.card ∧ 2 * D.card ≤ B.card + 2 * R.card := by
  obtain ⟨l,r⟩ := cut.edge_starts dirs even
  have := Finset.card_le_card (starts_subset A D)
  have := Finset.card_le_card (starts_subset B D)
  omega

theorem Cut.bound (cut : Cut S D A B R) (dirs : Directions D) (even : EvenLines S D) :
    4 * D.card ≤ S.card + 3 * R.card := by
  obtain ⟨l, r⟩ := cut.sides dirs even
  rw [cut.size]
  omega

/-- Two disjoint nonempty sides cannot be separated by three or fewer
vertices when there are seven directions and at most eighteen points. -/
theorem four_connected (dirs : Directions D) (even : EvenLines S D)
    (seven : D.card = 7) (small : S.card ≤ 18) (cut : Cut S D A B R) :
    4 ≤ R.card := by
  have := cut.bound dirs even
  omega

theorem sixteen_split (dirs : Directions D) (even : EvenLines S D)
    (seven : D.card = 7) (size : S.card = 16) (cut : Cut S D A B R)
    (four : R.card = 4) : A.card = 6 ∧ B.card = 6 := by
  obtain ⟨l,r⟩ := cut.sides dirs even
  have := cut.size
  omega

theorem eighteen_split (dirs : Directions D) (even : EvenLines S D)
    (seven : D.card = 7) (size : S.card = 18) (cut : Cut S D A B R)
    (four : R.card = 4) (order : A.card ≤ B.card) :
    (A.card = 6 ∧ B.card = 8) ∨ (A.card = 7 ∧ B.card = 7) := by
  obtain ⟨l,r⟩ := cut.sides dirs even
  have := cut.size
  omega

/-- With sixteen points, a four-vertex cut forces both sides to consist
entirely of supporting-edge starts for their own convex hulls. -/
theorem sixteen_hulls (dirs : Directions D) (even : EvenLines S D)
    (seven : D.card = 7) (size : S.card = 16) (cut : Cut S D A B R)
    (four : R.card = 4) : starts A D = A ∧ starts B D = B := by
  obtain ⟨l,r⟩ := cut.edge_starts dirs even
  obtain ⟨a,b⟩ := sixteen_split dirs even seven size cut four
  exact ⟨Finset.eq_of_subset_of_card_le (starts_subset A D) (by omega),
         Finset.eq_of_subset_of_card_le (starts_subset B D) (by omega)⟩

/-- In the eighteen-point case each side supplies six starts, leaving at
most two exceptions in total. -/
theorem eighteen_hulls (dirs : Directions D) (even : EvenLines S D)
    (seven : D.card = 7) (size : S.card = 18) (cut : Cut S D A B R)
    (four : R.card = 4) :
    6 ≤ (starts A D).card ∧ 6 ≤ (starts B D).card ∧
    (A \ starts A D).card + (B \ starts B D).card ≤ 2 := by
  obtain ⟨l,r⟩ := cut.edge_starts dirs even
  have := cut.size
  rw [Finset.card_sdiff (starts_subset A D),
      Finset.card_sdiff (starts_subset B D)]
  have := Finset.card_le_card (starts_subset A D)
  have := Finset.card_le_card (starts_subset B D)
  omega

/-- Directions where p is the only point on its line outside the selected
supporting-edge starts. In these directions every partner must be a start. -/
def forced (S D H : Finset Point) (p : Point) :=
  D.filter fun d => ∀ q ∈ S \ H, offset d q = offset d p → q = p

theorem forced_count {H : Finset Point} {p : Point} (dirs : Directions D)
    (hp : p ∈ S \ H) :
    D.card + 1 ≤ (forced S D H p).card + (S \ H).card := by
  let F := forced S D H p
  have witness : ∀ d ∈ D \ F, ∃ q ∈ (S \ H).erase p, offset d q = offset d p := by
    intro d hd
    obtain ⟨h, bad⟩ := Finset.mem_sdiff.mp hd
    have ex : ¬ ∀ q ∈ S \ H, offset d q = offset d p → q = p :=
      fun a => bad (Finset.mem_filter.mpr ⟨h, a⟩)
    push_neg at ex
    obtain ⟨q, hq, eq, ne⟩ := ex
    exact ⟨q, Finset.mem_erase.mpr ⟨ne,hq⟩, eq⟩
  choose! f mem line using witness
  have bound : (D \ F).card ≤ ((S \ H).erase p).card := by
    apply Finset.card_le_card_of_injOn f mem
    intro d hd e he eq
    by_contra ne
    have l := line e he
    rw [← eq] at l
    exact (Finset.mem_erase.mp (mem d hd)).1
      (intersect (dirs.separate d (Finset.mem_sdiff.mp hd).1
        e (Finset.mem_sdiff.mp he).1 ne) (line d hd) l)
  have h1 := Finset.card_sdiff_add_card_eq_card (show F ⊆ D from Finset.filter_subset _ _)
  have h2 := Finset.card_erase_add_one hp
  change D.card + 1 ≤ F.card + _
  omega

theorem forced_odd {H : Finset Point} {p d : Point} (even : EvenLines S D)
    (sub : H ⊆ S) (hp : p ∈ S \ H) (hd : d ∈ forced S D H p) :
    xray H d (offset d p) % 2 = 1 := by
  obtain ⟨dd, unique⟩ := Finset.mem_filter.mp hd
  obtain ⟨ps, ph⟩ := Finset.mem_sdiff.mp hp
  have eq : S.filter (fun q => offset d q = offset d p) =
      insert p (H.filter fun q => offset d q = offset d p) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨qs, e⟩
      by_cases h : q ∈ H
      · exact .inr ⟨h, e⟩
      · exact .inl (unique q (Finset.mem_sdiff.mpr ⟨qs,h⟩) e)
    · rintro (rfl | ⟨qh,e⟩)
      · exact ⟨ps,rfl⟩
      · exact ⟨sub qh,e⟩
  have h := even d dd (offset d p)
  unfold xray at h ⊢
  rw [eq, Finset.card_insert_of_not_mem (by simp [ph])] at h
  omega

theorem outside_starts {p : Point} (dirs : Directions D) (even : EvenLines S D)
    (seven : D.card = 7) (hp : p ∈ S \ starts S D) :
    22 ≤ S.card + (forced S D (starts S D) p).card := by
  have h := forced_count dirs hp
  have pos : S.Nonempty := ⟨p, (Finset.mem_sdiff.mp hp).1⟩
  have b := starts_bound pos dirs (even_partners even)
  have e := Finset.card_sdiff_add_card_eq_card (starts_subset S D)
  simp only [Finset.card_empty] at b
  omega

end Tomography
