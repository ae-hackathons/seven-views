import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Renyi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace Tomography

def EvenLines (S D : Finset Point) : Prop :=
  ∀ d ∈ D, ∀ k, xray S d k % 2 = 0

def dot (d p : Point) := d.1 * p.1 + d.2 * p.2

def orient (d : Point) (b : Bool) : Point := if b then d else -d

private theorem negOffset (d p : Point) : offset (-d) p = -offset d p := by
  simp [offset]
  ring

private theorem along_ne {d p q : Point} (hd : d ≠ (0, 0)) (ne : p ≠ q)
    (eq : offset d p = offset d q) : dot d p ≠ dot d q := by
  intro same
  have hnorm : d.1^2 + d.2^2 ≠ 0 := by
    intro zero
    apply hd
    apply Prod.ext <;> change _ = (0 : ℤ) <;> nlinarith
  apply ne
  unfold dot at same
  unfold offset at eq
  apply Prod.ext
  · apply mul_left_cancel₀ hnorm
    have h := congrArg (fun z => d.1 * z) same
    have g := congrArg (fun z => d.2 * z) eq
    ring_nf at h g ⊢
    linarith only [h,g]
  · apply mul_left_cancel₀ hnorm
    have h := congrArg (fun z => d.2 * z) same
    have g := congrArg (fun z => d.1 * z) eq
    ring_nf at h g ⊢
    linarith only [h,g]


/-- Every point of A has a partner in A or R in each prescribed direction. -/
def Partners (A R D : Finset Point) : Prop :=
  ∀ d ∈ D, ∀ p ∈ A, ∃ q ∈ A ∪ R, p ≠ q ∧ offset d p = offset d q

theorem even_partners {S D : Finset Point} (even : EvenLines S D) :
    Partners S ∅ D := by
  intro d hd p hp
  let L := S.filter fun r => offset d r = offset d p
  have pl : p ∈ L := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have pos := Finset.card_pos.mpr (show L.Nonempty from ⟨p, pl⟩)
  have parity : L.card % 2 = 0 := even d hd _
  have other : ∃ q ∈ L, p ≠ q := by
    by_contra! bad
    have small : L.card ≤ 1 := Finset.card_le_one.mpr
      (fun x hx y hy => (bad x hx).symm.trans (bad y hy))
    omega
  obtain ⟨q, hq, ne⟩ := other
  obtain ⟨qs, qe⟩ := Finset.mem_filter.mp hq
  exact ⟨q, Finset.mem_union_left _ qs, ne, qe.symm⟩

-- First coordinate of a slot is the starting point. The flag indicates
-- which way along the supporting line we travel from it to a point of A.
def sign (b : Bool) : ℤ := if b then 1 else -1

structure Contact (A : Finset Point) (d x : Point) (b : Bool) : Prop where
  low : ∀ r ∈ A, offset d x ≤ offset d r
  first : ∀ r ∈ A, offset d r = offset d x → sign b * dot d x ≤ sign b * dot d r
  nextPoint : ∃ q ∈ A, offset d q = offset d x ∧ sign b * dot d x < sign b * dot d q

/-- The first endpoint of a nontrivial supporting segment in one of the
prescribed orientations. Low offset and then low dot product select it. -/
def EdgeStart (A D : Finset Point) (p : Point) : Prop :=
  ∃ d ∈ D, ∃ b : Bool, Contact A (orient d b) p true

noncomputable def starts (A D : Finset Point) : Finset Point := by
  classical
  exact A.filter (EdgeStart A D)

theorem starts_subset (A D : Finset Point) : starts A D ⊆ A := by
  classical
  exact Finset.filter_subset _ _

theorem mem_starts {A D : Finset Point} {p : Point} :
    p ∈ starts A D ↔ p ∈ A ∧ EdgeStart A D p := by
  classical
  exact Finset.mem_filter

private def slots (A R : Finset Point) :=
  (A ×ˢ ({true} : Finset Bool)) ∪ (R ×ˢ ({false,true} : Finset Bool))

private theorem contact_exists {A R : Finset Point} (ha : A.Nonempty) {d : Point}
    (hd : d ≠ (0, 0))
    (near : ∀ p ∈ A, ∃ q ∈ A ∪ R, p ≠ q ∧ offset d p = offset d q) :
    ∃ z ∈ slots A R, Contact A d z.1 z.2 := by
  obtain ⟨a, ha, low⟩ := A.exists_min_image (offset d) ha
  let L := A.filter fun r => offset d r = offset d a
  have pos : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨p, hp, first⟩ := L.exists_min_image (dot d) pos
  obtain ⟨ps, pe⟩ := Finset.mem_filter.mp hp
  by_cases h : ∃ q ∈ L, p ≠ q
  · obtain ⟨q, hq, ne⟩ := h
    obtain ⟨qs, qe⟩ := Finset.mem_filter.mp hq
    refine ⟨(p,true), by simp [slots,ps], ?_, ?_, ?_⟩
    · exact fun r hr => pe.symm ▸ low r hr
    · intro r hr eq
      simpa [sign] using first r (Finset.mem_filter.mpr ⟨hr, eq.trans pe⟩)
    · refine ⟨q, qs, qe.trans pe.symm, ?_⟩
      simpa [sign] using lt_of_le_of_ne (first q hq) (along_ne hd ne (pe.trans qe.symm))
  -- Only one A-point on the support. Its partner in R is a tangent origin.
  obtain ⟨x, hx, ne, ex⟩ := near p ps
  have xr : x ∈ R := (Finset.mem_union.mp hx).resolve_left fun xa =>
    h ⟨x, Finset.mem_filter.mpr ⟨xa, ex.symm.trans pe⟩, ne⟩
  obtain ⟨b, lt⟩ : ∃ b, sign b * dot d x < sign b * dot d p := by
    rcases lt_or_gt_of_ne (along_ne hd ne ex) with lt | gt
    · exact ⟨false, by simpa [sign]⟩
    · exact ⟨true, by simpa [sign]⟩
  refine ⟨(x,b), by cases b <;> simp [slots,xr], ?_, ?_, ⟨p,ps,ex,lt⟩⟩
  · intro r hr
    rw [← ex, pe]
    exact low r hr
  · intro r hr eq
    have pr : p = r := by
      by_contra n
      exact h ⟨r, Finset.mem_filter.mpr ⟨hr, eq.trans (ex.symm.trans pe)⟩, n⟩
    rw [← pr]
    exact lt.le

-- If two contacts share a slot, the signed determinant must be nonnegative
-- in both orders, so the directions are parallel.
private theorem left {A : Finset Point} {d e x : Point} {b : Bool}
    (a : Contact A d x b) (c : Contact A e x b) : 0 ≤ sign b * offset d e := by
  obtain ⟨q, hq, eq, lt⟩ := c.nextPoint
  have lo := a.low q hq
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr lt)
  have sq : sign b * sign b = 1 := by cases b <;> decide
  calc
    _ = sign b * sign b * ((e.1^2 + e.2^2) * (offset d q - offset d x) +
        (-dot d e) * (offset e q - offset e x)) := by
          unfold offset dot
          ring
    _ ≥ 0 := by
      rw [sq, one_mul, eq, sub_self, mul_zero, add_zero]
      exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr lo)

private theorem opposite {A : Finset Point} {d x : Point} {b : Bool}
    (a : Contact A d x b) (c : Contact A (-d) x b) : False := by
  obtain ⟨q, hq, eq, lt⟩ := a.nextPoint
  have le := c.first q hq (by rw [negOffset, negOffset, eq])
  simp [dot] at le lt
  linarith

/-- Each point can start one supporting edge of A. Each extra partner
outside A can account for at most two singleton supports, one per sign. -/
theorem starts_bound {A R D : Finset Point} (ha : A.Nonempty) (dirs : Directions D)
    (near : Partners A R D) : 2 * D.card ≤ (starts A D).card + 2 * R.card := by
  let I := D ×ˢ ({false,true} : Finset Bool)
  have pick : ∀ i ∈ I, ∃ z ∈ slots A R, Contact A (orient i.1 i.2) z.1 z.2 := by
    rintro ⟨d,b⟩ hi
    have hd : d ∈ D := (Finset.mem_product.mp hi).1
    cases b
    · apply contact_exists ha
      · exact neg_ne_zero.mpr (dirs.valid d hd)
      · intro p hp
        obtain ⟨q, hq, ne, eq⟩ := near d hd p hp
        exact ⟨q, hq, ne, by change offset (-d) p = offset (-d) q
                             rw [negOffset, negOffset, eq]⟩
    · exact contact_exists ha (dirs.valid d hd) (near d hd)
  choose! f mem edge using pick
  have count : I.card = 2 * D.card := by
    simp [I, Finset.card_product, Nat.mul_comm]
  rw [← count]
  have size : (slots (starts A D) R).card ≤ (starts A D).card + 2 * R.card := by
    unfold slots
    apply le_trans (Finset.card_union_le _ _)
    simp [Nat.mul_comm]
  apply le_trans _ size
  have inside : ∀ i ∈ I, f i ∈ slots (starts A D) R := by
    intro i hi
    rcases Finset.mem_union.mp (mem i hi) with ha | hr
    · obtain ⟨hp, hb⟩ := Finset.mem_product.mp ha
      have eq := Finset.mem_singleton.mp hb
      have h := edge i hi
      rw [eq] at h
      exact Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨mem_starts.mpr ⟨hp, i.1, (Finset.mem_product.mp hi).1, i.2, h⟩, hb⟩)
    · exact Finset.mem_union_right _ hr
  apply Finset.card_le_card_of_injOn f inside
  rintro ⟨d,b⟩ hi ⟨e,c⟩ hj eq
  have a := edge (d,b) hi
  have z := edge (e,c) hj
  rw [← eq] at z
  have parallel : offset (orient d b) (orient e c) = 0 := by
    have l := left a z
    have r := left z a
    change 0 ≤ sign (f (d,b)).2 * offset (orient d b) (orient e c) at l
    change 0 ≤ sign (f (d,b)).2 * offset (orient e c) (orient d b) at r
    cases h : (f (d,b)).2 <;> simp [h,sign,offset] at l r ⊢ <;> linarith
  have de : d = e := by
    by_contra ne
    apply dirs.separate d (Finset.mem_product.mp hi).1 e (Finset.mem_product.mp hj).1 ne
    cases b <;> cases c <;> simp [orient, offset] at parallel ⊢ <;> linarith
  subst e
  cases b <;> cases c
  · rfl
  · exact (opposite (d := d) z a).elim
  · exact (opposite (d := d) a z).elim
  · rfl

theorem support_bound {A R D : Finset Point} (ha : A.Nonempty) (dirs : Directions D)
    (near : Partners A R D) : 2 * D.card ≤ A.card + 2 * R.card :=
  (starts_bound ha dirs near).trans
    (Nat.add_le_add_right (Finset.card_le_card (starts_subset A D)) _)

theorem parity_bound {S D : Finset Point} (hs : S.Nonempty) (dirs : Directions D)
    (even : EvenLines S D) : 2 * D.card ≤ S.card := by
  simpa using support_bound hs dirs (even_partners even)

theorem seven_fourteen {S D : Finset Point} (hs : S.Nonempty) (dirs : Directions D)
    (seven : D.card = 7) (even : EvenLines S D) : 14 ≤ S.card := by
  simpa [seven] using parity_bound hs dirs even

/-- A color constant on the occupied lines in E lets us count each color
separately. The colors may, for example, be residue classes. -/
theorem color_bound {S D E : Finset Point} (dirs : Directions D)
    (even : EvenLines S D) (sub : E ⊆ D) (color : Point → ℤ)
    (stable : ∀ d ∈ E, ∀ p ∈ S, ∀ q ∈ S,
      offset d p = offset d q → color p = color q) :
    (S.image color).card * (2 * E.card) ≤ S.card := by
  let F := fun c => S.filter fun p => color p = c
  have small : Directions E :=
    ⟨fun d hd => dirs.valid d (sub hd),
     fun d hd e he => dirs.separate d (sub hd) e (sub he)⟩
  have bound : ∀ c ∈ S.image color, 2 * E.card ≤ (F c).card := by
    intro c hc
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hc
    apply parity_bound ⟨x, Finset.mem_filter.mpr ⟨hx, hxc⟩⟩ small
    intro d hd k
    let L := (F c).filter fun p => offset d p = k
    change L.card % 2 = 0
    by_cases h : L.Nonempty
    · obtain ⟨p, hp⟩ := h
      obtain ⟨hpc, hpk⟩ := Finset.mem_filter.mp hp
      obtain ⟨ps, pc⟩ := Finset.mem_filter.mp hpc
      have eq : L = S.filter fun q => offset d q = k := by
        ext q
        simp only [L, F, Finset.mem_filter]
        exact ⟨fun a => ⟨a.1.1, a.2⟩, fun a =>
          ⟨⟨a.1, (stable d hd q a.1 p ps (a.2.trans hpk.symm)).trans pc⟩, a.2⟩⟩
      rw [eq]
      exact even d (sub hd) k
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      rfl
  have disj : (↑(S.image color) : Set ℤ).PairwiseDisjoint F := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      ne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  calc
    _ = ∑ _c ∈ S.image color, 2 * E.card := by simp
    _ ≤ ∑ c ∈ S.image color, (F c).card := Finset.sum_le_sum bound
    _ = ((S.image color).biUnion F).card := (Finset.card_biUnion disj).symm
    _ ≤ S.card := Finset.card_le_card fun _ hp => by
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hc).1

/-- Five directions with odd horizontal and even vertical coordinates
preserve row parity. If both row parities occur, each needs ten points. -/
theorem twenty_of_two_rows {S D E : Finset Point} (dirs : Directions D)
    (even : EvenLines S D) (sub : E ⊆ D) (five : 5 ≤ E.card)
    (slopes : ∀ d ∈ E, d.1 % 2 = 1 ∧ d.2 % 2 = 0)
    (rows : 2 ≤ (S.image fun p => p.2 % 2).card) : 20 ≤ S.card := by
  have stable : ∀ d ∈ E, ∀ p ∈ S, ∀ q ∈ S,
      offset d p = offset d q → p.2 % 2 = q.2 % 2 := by
    intro d hd p _ q _ eq
    have reduce : ∀ r, offset d r % 2 = r.2 % 2 := by
      intro r
      obtain ⟨hx, hy⟩ := slopes d hd
      unfold offset
      rw [Int.sub_emod, Int.mul_emod, Int.mul_emod d.2, hx, hy]
      simp
    rw [← reduce p, ← reduce q, eq]
  exact le_trans (Nat.mul_le_mul rows (Nat.mul_le_mul_left 2 five))
    (color_bound dirs even sub (fun p => p.2 % 2) stable)

/-- Exhaustive list of the remaining cardinalities below twenty. -/
theorem remaining_cases {S D : Finset Point} (hs : S.Nonempty) (dirs : Directions D)
    (seven : D.card = 7) (even : EvenLines S D) (small : S.card < 20) :
    S.card = 14 ∨ S.card = 16 ∨ S.card = 18 := by
  have lo := seven_fourteen hs dirs seven even
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have sum_even : ∀ T : Finset ℤ, (∑ k ∈ T, xray S d k) % 2 = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih =>
      rw [Finset.sum_insert hk, Nat.add_mod, even d hd k, ih]
  have h : S.card % 2 = 0 := by
    have maps : Set.MapsTo (offset d) (↑S) (↑(S.image (offset d))) :=
      fun _ hp => Finset.mem_image_of_mem _ hp
    rw [Finset.card_eq_sum_card_fiberwise maps]
    exact sum_even _
  omega

end Tomography
